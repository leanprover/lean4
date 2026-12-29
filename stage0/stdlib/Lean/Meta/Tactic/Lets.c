// Lean compiler output
// Module: Lean.Meta.Tactic.Lets
// Imports: public import Lean.Meta.Tactic.Replace public import Lean.Meta.LetToHave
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
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
uint8_t l_Lean_LocalContext_contains(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAtomic(lean_object*);
lean_object* l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_isLet___boxed(lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForallWithParamInfos(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instInhabitedExprParamInfo_default;
uint8_t l_Lean_BinderInfo_isExplicit(uint8_t);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_value(lean_object*, uint8_t);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint32_t l_Lean_Expr_approxDepth(lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_find_ext_expr(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ExprStructEq_beq___boxed(lean_object*, lean_object*);
lean_object* l_instBEqProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instHashableBool___lam__0___boxed(lean_object*);
lean_object* l_Lean_ExprStructEq_hash___boxed(lean_object*);
lean_object* l_instHashableProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MonadCacheT_instMonad___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLet(lean_object*);
uint8_t l_Lean_Expr_isMData(lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_left(size_t, size_t);
uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Meta_withExistingLocalDecls___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_replaceTargetDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_withReverted___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_replaceLocalDeclDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0_value;
static lean_once_cell_t l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__1;
static lean_once_cell_t l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__2;
static lean_once_cell_t l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_instInhabitedState_default;
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_instInhabitedState;
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__1_value)}};
static const lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_extractable___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractable___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_extractable(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractable___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_ExtractLets_flushDecls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0_value),((lean_object*)&l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0_value)}};
static const lean_object* l_Lean_Meta_ExtractLets_flushDecls___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_flushDecls___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__0_value;
static const lean_closure_object l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__1_value;
static const lean_closure_object l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__2_value;
static const lean_closure_object l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__3 = (const lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__3_value;
static const lean_closure_object l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__4 = (const lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__4_value;
static const lean_closure_object l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__5 = (const lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__5_value;
static const lean_closure_object l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__6 = (const lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__6_value;
static const lean_ctor_object l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__0_value),((lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__1_value)}};
static const lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__7 = (const lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__7_value;
static const lean_ctor_object l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__7_value),((lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__2_value),((lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__3_value),((lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__4_value),((lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__5_value)}};
static const lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__8 = (const lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__8_value;
static const lean_ctor_object l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__8_value),((lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__6_value)}};
static const lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__9 = (const lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_mkLetDecls(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_mkLetDecls___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_initializeValueMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_initializeValueMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_ExtractLets_containsLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_isLet___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ExtractLets_containsLet___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_containsLet___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_containsLet(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_containsLet___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0;
static const lean_closure_object l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__1 = (const lean_object*)&l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__2 = (const lean_object*)&l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__3 = (const lean_object*)&l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instHashableBool___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__4 = (const lean_object*)&l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__4_value;
static const lean_closure_object l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__5 = (const lean_object*)&l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__5_value;
static const lean_closure_object l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__6 = (const lean_object*)&l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__6_value;
static const lean_closure_object l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__7 = (const lean_object*)&l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__7_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "let expression expected"};
static const lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.updateLetE!"};
static const lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__3 = (const lean_object*)&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__3_value;
static const lean_string_object l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Meta.ExtractLets.extractCore"};
static const lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__2 = (const lean_object*)&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__2_value;
static const lean_string_object l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Meta.Tactic.Lets"};
static const lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__1_value;
static lean_once_cell_t l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4;
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractTopLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractTopLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extract___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_liftLets___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_liftLets___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_liftLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_liftLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "made no progress"};
static const lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_extractLets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extract_lets"};
static const lean_object* l_Lean_MVarId_extractLets___closed__0 = (const lean_object*)&l_Lean_MVarId_extractLets___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_extractLets___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_extractLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(104, 33, 143, 120, 246, 234, 114, 64)}};
static const lean_object* l_Lean_MVarId_extractLets___closed__1 = (const lean_object*)&l_Lean_MVarId_extractLets___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__2___boxed(lean_object**);
static const lean_string_object l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unexpected auxiliary target"};
static const lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__0 = (const lean_object*)&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__0_value)}};
static const lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__1 = (const lean_object*)&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__1_value;
static lean_once_cell_t l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2;
static lean_once_cell_t l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3;
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_liftLets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "lift_lets"};
static const lean_object* l_Lean_MVarId_liftLets___closed__0 = (const lean_object*)&l_Lean_MVarId_liftLets___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_liftLets___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_liftLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 227, 82, 255, 128, 171, 101)}};
static const lean_object* l_Lean_MVarId_liftLets___closed__1 = (const lean_object*)&l_Lean_MVarId_liftLets___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_letToHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "let_to_have"};
static const lean_object* l_Lean_MVarId_letToHave___closed__0 = (const lean_object*)&l_Lean_MVarId_letToHave___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_letToHave___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_letToHave___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 121, 21, 93, 142, 174, 18, 85)}};
static const lean_object* l_Lean_MVarId_letToHave___closed__1 = (const lean_object*)&l_Lean_MVarId_letToHave___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__1(void){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_3_ = lean_box(0);
v___x_4_ = lean_unsigned_to_nat(16u);
v___x_5_ = lean_mk_array(v___x_4_, v___x_3_);
return v___x_5_;
}
}
static lean_object* _init_l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__2(void){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_6_ = lean_obj_once(&l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__1, &l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__1_once, _init_l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__1);
v___x_7_ = lean_unsigned_to_nat(0u);
v___x_8_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_8_, 0, v___x_7_);
lean_ctor_set(v___x_8_, 1, v___x_6_);
return v___x_8_;
}
}
static lean_object* _init_l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__3(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_9_ = lean_obj_once(&l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__2, &l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__2_once, _init_l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__2);
v___x_10_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_11_ = lean_box(0);
v___x_12_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_12_, 0, v___x_11_);
lean_ctor_set(v___x_12_, 1, v___x_10_);
lean_ctor_set(v___x_12_, 2, v___x_9_);
return v___x_12_;
}
}
static lean_object* _init_l_Lean_Meta_ExtractLets_instInhabitedState_default(void){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = lean_obj_once(&l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__3, &l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__3_once, _init_l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__3);
return v___x_13_;
}
}
static lean_object* _init_l_Lean_Meta_ExtractLets_instInhabitedState(void){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_Meta_ExtractLets_instInhabitedState_default;
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName___redArg(lean_object* v_a_15_, lean_object* v_a_16_){
_start:
{
lean_object* v___x_18_; uint8_t v_onlyGivenNames_19_; 
v___x_18_ = lean_st_ref_get(v_a_16_);
v_onlyGivenNames_19_ = lean_ctor_get_uint8(v_a_15_, 8);
if (v_onlyGivenNames_19_ == 0)
{
uint8_t v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
lean_dec(v___x_18_);
v___x_20_ = 1;
v___x_21_ = lean_box(v___x_20_);
v___x_22_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_22_, 0, v___x_21_);
return v___x_22_;
}
else
{
lean_object* v_givenNames_23_; uint8_t v___x_24_; 
v_givenNames_23_ = lean_ctor_get(v___x_18_, 0);
lean_inc(v_givenNames_23_);
lean_dec(v___x_18_);
v___x_24_ = l_List_isEmpty___redArg(v_givenNames_23_);
lean_dec(v_givenNames_23_);
if (v___x_24_ == 0)
{
lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_25_ = lean_box(v_onlyGivenNames_19_);
v___x_26_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_26_, 0, v___x_25_);
return v___x_26_;
}
else
{
uint8_t v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = 0;
v___x_28_ = lean_box(v___x_27_);
v___x_29_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
return v___x_29_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName___redArg___boxed(lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l_Lean_Meta_ExtractLets_hasNextName___redArg(v_a_30_, v_a_31_);
lean_dec(v_a_31_);
lean_dec_ref(v_a_30_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName(lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Lean_Meta_ExtractLets_hasNextName___redArg(v_a_34_, v_a_36_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName___boxed(lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = l_Lean_Meta_ExtractLets_hasNextName(v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
lean_dec(v_a_49_);
lean_dec_ref(v_a_48_);
lean_dec(v_a_47_);
lean_dec_ref(v_a_46_);
lean_dec(v_a_45_);
lean_dec(v_a_44_);
lean_dec_ref(v_a_43_);
return v_res_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg(lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v___x_60_; lean_object* v_givenNames_61_; 
v___x_60_ = lean_st_ref_get(v_a_58_);
v_givenNames_61_ = lean_ctor_get(v___x_60_, 0);
lean_inc(v_givenNames_61_);
if (!lean_is_scalar(v_givenNames_61_))
{
lean_object* v_decls_67_; lean_object* v_valueMap_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_80_; 
v_decls_67_ = lean_ctor_get(v___x_60_, 1);
v_valueMap_68_ = lean_ctor_get(v___x_60_, 2);
v_isSharedCheck_80_ = !lean_is_exclusive(v___x_60_);
if (v_isSharedCheck_80_ == 0)
{
lean_object* v_unused_81_; 
v_unused_81_ = lean_ctor_get(v___x_60_, 0);
lean_dec(v_unused_81_);
v___x_70_ = v___x_60_;
v_isShared_71_ = v_isSharedCheck_80_;
goto v_resetjp_69_;
}
else
{
lean_inc(v_valueMap_68_);
lean_inc(v_decls_67_);
lean_dec(v___x_60_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_80_;
goto v_resetjp_69_;
}
v_resetjp_69_:
{
lean_object* v_head_72_; lean_object* v_tail_73_; lean_object* v___x_75_; 
v_head_72_ = lean_ctor_get(v_givenNames_61_, 0);
lean_inc(v_head_72_);
v_tail_73_ = lean_ctor_get(v_givenNames_61_, 1);
lean_inc(v_tail_73_);
lean_dec_ref_known(v_givenNames_61_, 2);
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 0, v_tail_73_);
v___x_75_ = v___x_70_;
goto v_reusejp_74_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v_tail_73_);
lean_ctor_set(v_reuseFailAlloc_79_, 1, v_decls_67_);
lean_ctor_set(v_reuseFailAlloc_79_, 2, v_valueMap_68_);
v___x_75_ = v_reuseFailAlloc_79_;
goto v_reusejp_74_;
}
v_reusejp_74_:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_76_ = lean_st_ref_swap(v_a_58_, v___x_75_);
lean_dec(v___x_76_);
v___x_77_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_77_, 0, v_head_72_);
v___x_78_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_78_, 0, v___x_77_);
return v___x_78_;
}
}
}
else
{
uint8_t v_onlyGivenNames_62_; 
lean_dec(v___x_60_);
v_onlyGivenNames_62_ = lean_ctor_get_uint8(v_a_57_, 8);
if (v_onlyGivenNames_62_ == 0)
{
lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_63_ = ((lean_object*)(l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__2));
v___x_64_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
return v___x_64_;
}
else
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = lean_box(0);
v___x_66_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_66_, 0, v___x_65_);
return v___x_66_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg___boxed(lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_){
_start:
{
lean_object* v_res_85_; 
v_res_85_ = l_Lean_Meta_ExtractLets_nextName_x3f___redArg(v_a_82_, v_a_83_);
lean_dec(v_a_83_);
lean_dec_ref(v_a_82_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f(lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = l_Lean_Meta_ExtractLets_nextName_x3f___redArg(v_a_86_, v_a_88_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___boxed(lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l_Lean_Meta_ExtractLets_nextName_x3f(v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_);
lean_dec(v_a_101_);
lean_dec_ref(v_a_100_);
lean_dec(v_a_99_);
lean_dec_ref(v_a_98_);
lean_dec(v_a_97_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(lean_object* v_binderName_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_){
_start:
{
lean_object* v___x_113_; lean_object* v_a_114_; 
v___x_113_ = l_Lean_Meta_ExtractLets_nextName_x3f___redArg(v_a_108_, v_a_109_);
v_a_114_ = lean_ctor_get(v___x_113_, 0);
lean_inc(v_a_114_);
if (lean_obj_tag(v_a_114_) == 1)
{
lean_object* v_val_115_; lean_object* v___x_117_; uint8_t v_isShared_118_; uint8_t v_isSharedCheck_165_; 
v_val_115_ = lean_ctor_get(v_a_114_, 0);
v_isSharedCheck_165_ = !lean_is_exclusive(v_a_114_);
if (v_isSharedCheck_165_ == 0)
{
v___x_117_ = v_a_114_;
v_isShared_118_ = v_isSharedCheck_165_;
goto v_resetjp_116_;
}
else
{
lean_inc(v_val_115_);
lean_dec(v_a_114_);
v___x_117_ = lean_box(0);
v_isShared_118_ = v_isSharedCheck_165_;
goto v_resetjp_116_;
}
v_resetjp_116_:
{
lean_object* v___x_119_; uint8_t v___x_120_; 
v___x_119_ = ((lean_object*)(l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__1));
v___x_120_ = lean_name_eq(v_val_115_, v___x_119_);
if (v___x_120_ == 0)
{
lean_del_object(v___x_117_);
lean_dec(v_val_115_);
lean_dec(v_binderName_107_);
return v___x_113_;
}
else
{
uint8_t v___x_121_; 
v___x_121_ = l_Lean_Name_isAnonymous(v_binderName_107_);
if (v___x_121_ == 0)
{
uint8_t v_preserveBinderNames_122_; 
v_preserveBinderNames_122_ = lean_ctor_get_uint8(v_a_108_, 9);
if (v_preserveBinderNames_122_ == 0)
{
uint8_t v___x_123_; 
v___x_123_ = l_Lean_Name_hasMacroScopes(v_val_115_);
lean_dec(v_val_115_);
if (v___x_123_ == 0)
{
lean_object* v___x_124_; 
lean_dec_ref(v___x_113_);
v___x_124_ = l_Lean_Core_mkFreshUserName(v_binderName_107_, v_a_110_, v_a_111_);
if (lean_ptr_tag(v___x_124_) == 0)
{
lean_object* v_a_125_; lean_object* v___x_127_; uint8_t v_isShared_128_; uint8_t v_isSharedCheck_135_; 
v_a_125_ = lean_ctor_get(v___x_124_, 0);
v_isSharedCheck_135_ = !lean_is_exclusive(v___x_124_);
if (v_isSharedCheck_135_ == 0)
{
v___x_127_ = v___x_124_;
v_isShared_128_ = v_isSharedCheck_135_;
goto v_resetjp_126_;
}
else
{
lean_inc(v_a_125_);
lean_dec(v___x_124_);
v___x_127_ = lean_box(0);
v_isShared_128_ = v_isSharedCheck_135_;
goto v_resetjp_126_;
}
v_resetjp_126_:
{
lean_object* v___x_130_; 
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 0, v_a_125_);
v___x_130_ = v___x_117_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v_a_125_);
v___x_130_ = v_reuseFailAlloc_134_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
lean_object* v___x_132_; 
if (v_isShared_128_ == 0)
{
lean_ctor_set(v___x_127_, 0, v___x_130_);
v___x_132_ = v___x_127_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_130_);
v___x_132_ = v_reuseFailAlloc_133_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
return v___x_132_;
}
}
}
}
else
{
lean_object* v_a_136_; lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_143_; 
lean_del_object(v___x_117_);
v_a_136_ = lean_ctor_get(v___x_124_, 0);
v_isSharedCheck_143_ = !lean_is_exclusive(v___x_124_);
if (v_isSharedCheck_143_ == 0)
{
v___x_138_ = v___x_124_;
v_isShared_139_ = v_isSharedCheck_143_;
goto v_resetjp_137_;
}
else
{
lean_inc(v_a_136_);
lean_dec(v___x_124_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_143_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v___x_141_; 
if (v_isShared_139_ == 0)
{
v___x_141_ = v___x_138_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v_a_136_);
v___x_141_ = v_reuseFailAlloc_142_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
return v___x_141_;
}
}
}
}
else
{
lean_del_object(v___x_117_);
lean_dec(v_binderName_107_);
return v___x_113_;
}
}
else
{
lean_del_object(v___x_117_);
lean_dec(v_val_115_);
lean_dec(v_binderName_107_);
return v___x_113_;
}
}
else
{
lean_object* v___x_144_; lean_object* v___x_145_; 
lean_dec(v_val_115_);
lean_dec_ref(v___x_113_);
lean_dec(v_binderName_107_);
v___x_144_ = ((lean_object*)(l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__1));
v___x_145_ = l_Lean_Core_mkFreshUserName(v___x_144_, v_a_110_, v_a_111_);
if (lean_ptr_tag(v___x_145_) == 0)
{
lean_object* v_a_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_156_; 
v_a_146_ = lean_ctor_get(v___x_145_, 0);
v_isSharedCheck_156_ = !lean_is_exclusive(v___x_145_);
if (v_isSharedCheck_156_ == 0)
{
v___x_148_ = v___x_145_;
v_isShared_149_ = v_isSharedCheck_156_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_a_146_);
lean_dec(v___x_145_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_156_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___x_151_; 
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 0, v_a_146_);
v___x_151_ = v___x_117_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_a_146_);
v___x_151_ = v_reuseFailAlloc_155_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
lean_object* v___x_153_; 
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 0, v___x_151_);
v___x_153_ = v___x_148_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v___x_151_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
}
else
{
lean_object* v_a_157_; lean_object* v___x_159_; uint8_t v_isShared_160_; uint8_t v_isSharedCheck_164_; 
lean_del_object(v___x_117_);
v_a_157_ = lean_ctor_get(v___x_145_, 0);
v_isSharedCheck_164_ = !lean_is_exclusive(v___x_145_);
if (v_isSharedCheck_164_ == 0)
{
v___x_159_ = v___x_145_;
v_isShared_160_ = v_isSharedCheck_164_;
goto v_resetjp_158_;
}
else
{
lean_inc(v_a_157_);
lean_dec(v___x_145_);
v___x_159_ = lean_box(0);
v_isShared_160_ = v_isSharedCheck_164_;
goto v_resetjp_158_;
}
v_resetjp_158_:
{
lean_object* v___x_162_; 
if (v_isShared_160_ == 0)
{
v___x_162_ = v___x_159_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v_a_157_);
v___x_162_ = v_reuseFailAlloc_163_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
return v___x_162_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_167_; uint8_t v_isShared_168_; uint8_t v_isSharedCheck_173_; 
lean_dec(v_a_114_);
lean_dec(v_binderName_107_);
v_isSharedCheck_173_ = !lean_is_exclusive(v___x_113_);
if (v_isSharedCheck_173_ == 0)
{
lean_object* v_unused_174_; 
v_unused_174_ = lean_ctor_get(v___x_113_, 0);
lean_dec(v_unused_174_);
v___x_167_ = v___x_113_;
v_isShared_168_ = v_isSharedCheck_173_;
goto v_resetjp_166_;
}
else
{
lean_dec(v___x_113_);
v___x_167_ = lean_box(0);
v_isShared_168_ = v_isSharedCheck_173_;
goto v_resetjp_166_;
}
v_resetjp_166_:
{
lean_object* v___x_169_; lean_object* v___x_171_; 
v___x_169_ = lean_box(0);
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 0, v___x_169_);
v___x_171_ = v___x_167_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_169_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
return v___x_171_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___boxed(lean_object* v_binderName_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(v_binderName_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
lean_dec(v_a_179_);
lean_dec_ref(v_a_178_);
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f(lean_object* v_binderName_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(v_binderName_182_, v_a_183_, v_a_185_, v_a_188_, v_a_189_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___boxed(lean_object* v_binderName_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
lean_object* v_res_201_; 
v_res_201_ = l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f(v_binderName_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_);
lean_dec(v_a_199_);
lean_dec_ref(v_a_198_);
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec(v_a_194_);
lean_dec_ref(v_a_193_);
return v_res_201_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(lean_object* v_a_202_, lean_object* v_x_203_){
_start:
{
if (!lean_is_scalar(v_x_203_))
{
lean_object* v_head_205_; lean_object* v_tail_206_; uint8_t v___x_207_; 
v_head_205_ = lean_ctor_get(v_x_203_, 0);
v_tail_206_ = lean_ctor_get(v_x_203_, 1);
v___x_207_ = lean_expr_eqv(v_a_202_, v_head_205_);
if (v___x_207_ == 0)
{
v_x_203_ = v_tail_206_;
goto _start;
}
else
{
return v___x_207_;
}
}
else
{
uint8_t v___x_204_; 
v___x_204_ = 0;
return v___x_204_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0___boxed(lean_object* v_a_209_, lean_object* v_x_210_){
_start:
{
uint8_t v_res_211_; lean_object* v_r_212_; 
v_res_211_ = l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(v_a_209_, v_x_210_);
lean_dec(v_x_210_);
lean_dec_ref(v_a_209_);
v_r_212_ = lean_box(v_res_211_);
return v_r_212_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_extractable___lam__0(lean_object* v_fvars_213_, lean_object* v_e_214_){
_start:
{
uint8_t v___x_215_; 
v___x_215_ = l_Lean_Expr_hasFVar(v_e_214_);
if (v___x_215_ == 0)
{
uint8_t v___x_216_; 
v___x_216_ = 2;
return v___x_216_;
}
else
{
if (lean_ptr_tag(v_e_214_) == 1)
{
uint8_t v___x_217_; 
v___x_217_ = l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(v_e_214_, v_fvars_213_);
if (v___x_217_ == 0)
{
uint8_t v___x_218_; 
v___x_218_ = 1;
return v___x_218_;
}
else
{
uint8_t v___x_219_; 
v___x_219_ = 0;
return v___x_219_;
}
}
else
{
uint8_t v___x_220_; 
v___x_220_ = 1;
return v___x_220_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractable___lam__0___boxed(lean_object* v_fvars_221_, lean_object* v_e_222_){
_start:
{
uint8_t v_res_223_; lean_object* v_r_224_; 
v_res_223_ = l_Lean_Meta_ExtractLets_extractable___lam__0(v_fvars_221_, v_e_222_);
lean_dec_ref(v_e_222_);
lean_dec(v_fvars_221_);
v_r_224_ = lean_box(v_res_223_);
return v_r_224_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(lean_object* v_fvars_225_, lean_object* v_e_226_){
_start:
{
uint8_t v___x_227_; lean_object* v_d_229_; lean_object* v_b_230_; 
v___x_227_ = l_Lean_Expr_hasFVar(v_e_226_);
if (v___x_227_ == 0)
{
return v___x_227_;
}
else
{
switch(lean_ptr_tag(v_e_226_))
{
case 7:
{
lean_object* v_binderType_233_; lean_object* v_body_234_; 
v_binderType_233_ = lean_ctor_get(v_e_226_, 1);
v_body_234_ = lean_ctor_get(v_e_226_, 2);
v_d_229_ = v_binderType_233_;
v_b_230_ = v_body_234_;
goto v___jp_228_;
}
case 6:
{
lean_object* v_binderType_235_; lean_object* v_body_236_; 
v_binderType_235_ = lean_ctor_get(v_e_226_, 1);
v_body_236_ = lean_ctor_get(v_e_226_, 2);
v_d_229_ = v_binderType_235_;
v_b_230_ = v_body_236_;
goto v___jp_228_;
}
case 10:
{
lean_object* v_expr_237_; 
v_expr_237_ = lean_ctor_get(v_e_226_, 1);
v_e_226_ = v_expr_237_;
goto _start;
}
case 11:
{
lean_object* v_struct_239_; 
v_struct_239_ = lean_ctor_get(v_e_226_, 2);
v_e_226_ = v_struct_239_;
goto _start;
}
case 8:
{
lean_object* v_type_241_; lean_object* v_value_242_; lean_object* v_body_243_; uint8_t v___x_244_; 
v_type_241_ = lean_ctor_get(v_e_226_, 1);
v_value_242_ = lean_ctor_get(v_e_226_, 2);
v_body_243_ = lean_ctor_get(v_e_226_, 3);
v___x_244_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_225_, v_type_241_);
if (v___x_244_ == 0)
{
uint8_t v___x_245_; 
v___x_245_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_225_, v_value_242_);
if (v___x_245_ == 0)
{
v_e_226_ = v_body_243_;
goto _start;
}
else
{
return v___x_227_;
}
}
else
{
return v___x_227_;
}
}
case 5:
{
lean_object* v_fn_247_; lean_object* v_arg_248_; uint8_t v___x_249_; 
v_fn_247_ = lean_ctor_get(v_e_226_, 0);
v_arg_248_ = lean_ctor_get(v_e_226_, 1);
v___x_249_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_225_, v_fn_247_);
if (v___x_249_ == 0)
{
v_e_226_ = v_arg_248_;
goto _start;
}
else
{
return v___x_227_;
}
}
default: 
{
if (lean_ptr_tag(v_e_226_) == 1)
{
uint8_t v___x_251_; 
v___x_251_ = l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(v_e_226_, v_fvars_225_);
return v___x_251_;
}
else
{
uint8_t v___x_252_; 
v___x_252_ = 0;
return v___x_252_;
}
}
}
}
v___jp_228_:
{
uint8_t v___x_231_; 
v___x_231_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_225_, v_d_229_);
if (v___x_231_ == 0)
{
v_e_226_ = v_b_230_;
goto _start;
}
else
{
return v___x_227_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1___boxed(lean_object* v_fvars_253_, lean_object* v_e_254_){
_start:
{
uint8_t v_res_255_; lean_object* v_r_256_; 
v_res_255_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_253_, v_e_254_);
lean_dec_ref(v_e_254_);
lean_dec(v_fvars_253_);
v_r_256_ = lean_box(v_res_255_);
return v_r_256_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_extractable(lean_object* v_fvars_257_, lean_object* v_e_258_){
_start:
{
uint8_t v___x_259_; 
v___x_259_ = l_Lean_Expr_hasFVar(v_e_258_);
if (v___x_259_ == 0)
{
uint8_t v___x_260_; 
lean_dec(v_fvars_257_);
v___x_260_ = 1;
return v___x_260_;
}
else
{
uint32_t v___x_261_; uint32_t v___x_262_; uint8_t v___x_263_; 
v___x_261_ = l_Lean_Expr_approxDepth(v_e_258_);
v___x_262_ = 6;
v___x_263_ = lean_uint32_dec_lt(v___x_261_, v___x_262_);
if (v___x_263_ == 0)
{
lean_object* v___f_264_; lean_object* v___x_265_; 
v___f_264_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractable___lam__0___boxed), 2, 1);
lean_closure_set(v___f_264_, 0, v_fvars_257_);
v___x_265_ = lean_find_ext_expr(v___f_264_, v_e_258_);
lean_dec_ref(v___f_264_);
if (!lean_is_scalar(v___x_265_))
{
lean_dec_ref_known(v___x_265_, 1);
return v___x_263_;
}
else
{
return v___x_259_;
}
}
else
{
uint8_t v___x_266_; 
v___x_266_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_257_, v_e_258_);
lean_dec(v_fvars_257_);
if (v___x_266_ == 0)
{
return v___x_263_;
}
else
{
uint8_t v___x_267_; 
v___x_267_ = 0;
return v___x_267_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractable___boxed(lean_object* v_fvars_268_, lean_object* v_e_269_){
_start:
{
uint8_t v_res_270_; lean_object* v_r_271_; 
v_res_270_ = l_Lean_Meta_ExtractLets_extractable(v_fvars_268_, v_e_269_);
lean_dec_ref(v_e_269_);
v_r_271_ = lean_box(v_res_270_);
return v_r_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___redArg(lean_object* v_fvars_272_, lean_object* v_n_273_, lean_object* v_t_274_, lean_object* v_v_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_){
_start:
{
lean_object* v___y_282_; lean_object* v___x_287_; lean_object* v_a_288_; uint8_t v___x_289_; 
v___x_287_ = l_Lean_Meta_ExtractLets_hasNextName___redArg(v_a_276_, v_a_277_);
v_a_288_ = lean_ctor_get(v___x_287_, 0);
lean_inc(v_a_288_);
lean_dec_ref(v___x_287_);
v___x_289_ = lean_unbox(v_a_288_);
lean_dec(v_a_288_);
if (v___x_289_ == 0)
{
lean_dec(v_fvars_272_);
v___y_282_ = v_a_276_;
goto v___jp_281_;
}
else
{
uint8_t v___x_290_; 
lean_inc(v_fvars_272_);
v___x_290_ = l_Lean_Meta_ExtractLets_extractable(v_fvars_272_, v_t_274_);
if (v___x_290_ == 0)
{
lean_dec(v_fvars_272_);
v___y_282_ = v_a_276_;
goto v___jp_281_;
}
else
{
uint8_t v___x_291_; 
v___x_291_ = l_Lean_Meta_ExtractLets_extractable(v_fvars_272_, v_v_275_);
if (v___x_291_ == 0)
{
v___y_282_ = v_a_276_;
goto v___jp_281_;
}
else
{
lean_object* v___x_292_; 
lean_inc(v_n_273_);
v___x_292_ = l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(v_n_273_, v_a_276_, v_a_277_, v_a_278_, v_a_279_);
if (lean_ptr_tag(v___x_292_) == 0)
{
lean_object* v_a_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_303_; 
v_a_293_ = lean_ctor_get(v___x_292_, 0);
v_isSharedCheck_303_ = !lean_is_exclusive(v___x_292_);
if (v_isSharedCheck_303_ == 0)
{
v___x_295_ = v___x_292_;
v_isShared_296_ = v_isSharedCheck_303_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_a_293_);
lean_dec(v___x_292_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_303_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
if (lean_obj_tag(v_a_293_) == 1)
{
lean_object* v_val_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_301_; 
lean_dec(v_n_273_);
v_val_297_ = lean_ctor_get(v_a_293_, 0);
lean_inc(v_val_297_);
lean_dec_ref_known(v_a_293_, 1);
v___x_298_ = lean_box(v___x_290_);
v___x_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
lean_ctor_set(v___x_299_, 1, v_val_297_);
if (v_isShared_296_ == 0)
{
lean_ctor_set(v___x_295_, 0, v___x_299_);
v___x_301_ = v___x_295_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_299_);
v___x_301_ = v_reuseFailAlloc_302_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
return v___x_301_;
}
}
else
{
lean_del_object(v___x_295_);
lean_dec(v_a_293_);
v___y_282_ = v_a_276_;
goto v___jp_281_;
}
}
}
else
{
lean_object* v_a_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_311_; 
lean_dec(v_n_273_);
v_a_304_ = lean_ctor_get(v___x_292_, 0);
v_isSharedCheck_311_ = !lean_is_exclusive(v___x_292_);
if (v_isSharedCheck_311_ == 0)
{
v___x_306_ = v___x_292_;
v_isShared_307_ = v_isSharedCheck_311_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_a_304_);
lean_dec(v___x_292_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_311_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_309_; 
if (v_isShared_307_ == 0)
{
v___x_309_ = v___x_306_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v_a_304_);
v___x_309_ = v_reuseFailAlloc_310_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
return v___x_309_;
}
}
}
}
}
}
v___jp_281_:
{
uint8_t v_lift_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v_lift_283_ = lean_ctor_get_uint8(v___y_282_, 10);
v___x_284_ = lean_box(v_lift_283_);
v___x_285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_285_, 0, v___x_284_);
lean_ctor_set(v___x_285_, 1, v_n_273_);
v___x_286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_286_, 0, v___x_285_);
return v___x_286_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___redArg___boxed(lean_object* v_fvars_312_, lean_object* v_n_313_, lean_object* v_t_314_, lean_object* v_v_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Lean_Meta_ExtractLets_isExtractableLet___redArg(v_fvars_312_, v_n_313_, v_t_314_, v_v_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
lean_dec(v_a_319_);
lean_dec_ref(v_a_318_);
lean_dec(v_a_317_);
lean_dec_ref(v_a_316_);
lean_dec_ref(v_v_315_);
lean_dec_ref(v_t_314_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet(lean_object* v_fvars_322_, lean_object* v_n_323_, lean_object* v_t_324_, lean_object* v_v_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = l_Lean_Meta_ExtractLets_isExtractableLet___redArg(v_fvars_322_, v_n_323_, v_t_324_, v_v_325_, v_a_326_, v_a_328_, v_a_331_, v_a_332_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___boxed(lean_object* v_fvars_335_, lean_object* v_n_336_, lean_object* v_t_337_, lean_object* v_v_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lean_Meta_ExtractLets_isExtractableLet(v_fvars_335_, v_n_336_, v_t_337_, v_v_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_);
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec(v_a_341_);
lean_dec(v_a_340_);
lean_dec_ref(v_a_339_);
lean_dec_ref(v_v_338_);
lean_dec_ref(v_t_337_);
return v_res_347_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(lean_object* v_a_348_, lean_object* v_x_349_){
_start:
{
if (!lean_is_scalar(v_x_349_))
{
lean_object* v_key_351_; lean_object* v_tail_352_; uint8_t v___x_353_; 
v_key_351_ = lean_ctor_get(v_x_349_, 0);
v_tail_352_ = lean_ctor_get(v_x_349_, 2);
v___x_353_ = l_Lean_ExprStructEq_beq(v_key_351_, v_a_348_);
if (v___x_353_ == 0)
{
v_x_349_ = v_tail_352_;
goto _start;
}
else
{
return v___x_353_;
}
}
else
{
uint8_t v___x_350_; 
v___x_350_ = 0;
return v___x_350_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg___boxed(lean_object* v_a_355_, lean_object* v_x_356_){
_start:
{
uint8_t v_res_357_; lean_object* v_r_358_; 
v_res_357_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(v_a_355_, v_x_356_);
lean_dec(v_x_356_);
lean_dec_ref(v_a_355_);
v_r_358_ = lean_box(v_res_357_);
return v_r_358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(lean_object* v_a_359_, lean_object* v_b_360_, lean_object* v_x_361_){
_start:
{
if (!lean_is_scalar(v_x_361_))
{
lean_object* v_key_362_; lean_object* v_value_363_; lean_object* v_tail_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_376_; 
v_key_362_ = lean_ctor_get(v_x_361_, 0);
v_value_363_ = lean_ctor_get(v_x_361_, 1);
v_tail_364_ = lean_ctor_get(v_x_361_, 2);
v_isSharedCheck_376_ = !lean_is_exclusive(v_x_361_);
if (v_isSharedCheck_376_ == 0)
{
v___x_366_ = v_x_361_;
v_isShared_367_ = v_isSharedCheck_376_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_tail_364_);
lean_inc(v_value_363_);
lean_inc(v_key_362_);
lean_dec(v_x_361_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_376_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
uint8_t v___x_368_; 
v___x_368_ = l_Lean_ExprStructEq_beq(v_key_362_, v_a_359_);
if (v___x_368_ == 0)
{
lean_object* v___x_369_; lean_object* v___x_371_; 
v___x_369_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(v_a_359_, v_b_360_, v_tail_364_);
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 2, v___x_369_);
v___x_371_ = v___x_366_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v_key_362_);
lean_ctor_set(v_reuseFailAlloc_372_, 1, v_value_363_);
lean_ctor_set(v_reuseFailAlloc_372_, 2, v___x_369_);
v___x_371_ = v_reuseFailAlloc_372_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
return v___x_371_;
}
}
else
{
lean_object* v___x_374_; 
lean_dec(v_value_363_);
lean_dec(v_key_362_);
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 1, v_b_360_);
lean_ctor_set(v___x_366_, 0, v_a_359_);
v___x_374_ = v___x_366_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v_a_359_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v_b_360_);
lean_ctor_set(v_reuseFailAlloc_375_, 2, v_tail_364_);
v___x_374_ = v_reuseFailAlloc_375_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
return v___x_374_;
}
}
}
}
else
{
lean_dec(v_b_360_);
lean_dec_ref(v_a_359_);
return v_x_361_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_377_, lean_object* v_x_378_){
_start:
{
if (!lean_is_scalar(v_x_378_))
{
lean_object* v_key_379_; lean_object* v_value_380_; lean_object* v_tail_381_; lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_404_; 
v_key_379_ = lean_ctor_get(v_x_378_, 0);
v_value_380_ = lean_ctor_get(v_x_378_, 1);
v_tail_381_ = lean_ctor_get(v_x_378_, 2);
v_isSharedCheck_404_ = !lean_is_exclusive(v_x_378_);
if (v_isSharedCheck_404_ == 0)
{
v___x_383_ = v_x_378_;
v_isShared_384_ = v_isSharedCheck_404_;
goto v_resetjp_382_;
}
else
{
lean_inc(v_tail_381_);
lean_inc(v_value_380_);
lean_inc(v_key_379_);
lean_dec(v_x_378_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_404_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v___x_385_; uint64_t v___x_386_; uint64_t v___x_387_; uint64_t v___x_388_; uint64_t v_fold_389_; uint64_t v___x_390_; uint64_t v___x_391_; uint64_t v___x_392_; size_t v___x_393_; size_t v___x_394_; size_t v___x_395_; size_t v___x_396_; size_t v___x_397_; lean_object* v___x_398_; lean_object* v___x_400_; 
v___x_385_ = lean_array_get_size(v_x_377_);
v___x_386_ = l_Lean_ExprStructEq_hash(v_key_379_);
v___x_387_ = 32ULL;
v___x_388_ = lean_uint64_shift_right(v___x_386_, v___x_387_);
v_fold_389_ = lean_uint64_xor(v___x_386_, v___x_388_);
v___x_390_ = 16ULL;
v___x_391_ = lean_uint64_shift_right(v_fold_389_, v___x_390_);
v___x_392_ = lean_uint64_xor(v_fold_389_, v___x_391_);
v___x_393_ = lean_uint64_to_usize(v___x_392_);
v___x_394_ = lean_usize_of_nat(v___x_385_);
v___x_395_ = ((size_t)1ULL);
v___x_396_ = lean_usize_sub(v___x_394_, v___x_395_);
v___x_397_ = lean_usize_land(v___x_393_, v___x_396_);
v___x_398_ = lean_array_uget_borrowed(v_x_377_, v___x_397_);
lean_inc(v___x_398_);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 2, v___x_398_);
v___x_400_ = v___x_383_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_key_379_);
lean_ctor_set(v_reuseFailAlloc_403_, 1, v_value_380_);
lean_ctor_set(v_reuseFailAlloc_403_, 2, v___x_398_);
v___x_400_ = v_reuseFailAlloc_403_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
lean_object* v___x_401_; 
v___x_401_ = lean_array_uset(v_x_377_, v___x_397_, v___x_400_);
v_x_377_ = v___x_401_;
v_x_378_ = v_tail_381_;
goto _start;
}
}
}
else
{
return v_x_377_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(lean_object* v_i_405_, lean_object* v_source_406_, lean_object* v_target_407_){
_start:
{
lean_object* v___x_408_; uint8_t v___x_409_; 
v___x_408_ = lean_array_get_size(v_source_406_);
v___x_409_ = lean_nat_dec_lt(v_i_405_, v___x_408_);
if (v___x_409_ == 0)
{
lean_dec_ref(v_source_406_);
lean_dec(v_i_405_);
return v_target_407_;
}
else
{
lean_object* v_xs_410_; lean_object* v_es_411_; lean_object* v___x_412_; lean_object* v_source_413_; lean_object* v_target_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v_xs_410_ = lean_ensure_exclusive_array(v_source_406_);
v_es_411_ = lean_array_fget_borrowed(v_xs_410_, v_i_405_);
v___x_412_ = lean_box(0);
v_source_413_ = lean_array_fset_exclusive_no_dec(v_xs_410_, v_i_405_, v___x_412_);
v_target_414_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(v_target_407_, v_es_411_);
v___x_415_ = lean_unsigned_to_nat(1u);
v___x_416_ = lean_nat_add(v_i_405_, v___x_415_);
lean_dec(v_i_405_);
v_i_405_ = v___x_416_;
v_source_406_ = v_source_413_;
v_target_407_ = v_target_414_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(lean_object* v_data_418_){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v_nbuckets_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_419_ = lean_array_get_size(v_data_418_);
v___x_420_ = lean_unsigned_to_nat(2u);
v_nbuckets_421_ = lean_nat_mul(v___x_419_, v___x_420_);
v___x_422_ = lean_unsigned_to_nat(0u);
v___x_423_ = lean_box(0);
v___x_424_ = lean_mk_array(v_nbuckets_421_, v___x_423_);
v___x_425_ = lean_array_propagate_mark(v_data_418_, v___x_424_);
v___x_426_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(v___x_422_, v_data_418_, v___x_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(lean_object* v_m_427_, lean_object* v_a_428_, lean_object* v_b_429_){
_start:
{
lean_object* v_size_430_; lean_object* v_buckets_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_474_; 
v_size_430_ = lean_ctor_get(v_m_427_, 0);
v_buckets_431_ = lean_ctor_get(v_m_427_, 1);
v_isSharedCheck_474_ = !lean_is_exclusive(v_m_427_);
if (v_isSharedCheck_474_ == 0)
{
v___x_433_ = v_m_427_;
v_isShared_434_ = v_isSharedCheck_474_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_buckets_431_);
lean_inc(v_size_430_);
lean_dec(v_m_427_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_474_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; uint64_t v___x_436_; uint64_t v___x_437_; uint64_t v___x_438_; uint64_t v_fold_439_; uint64_t v___x_440_; uint64_t v___x_441_; uint64_t v___x_442_; size_t v___x_443_; size_t v___x_444_; size_t v___x_445_; size_t v___x_446_; size_t v___x_447_; lean_object* v_bkt_448_; uint8_t v___x_449_; 
v___x_435_ = lean_array_get_size(v_buckets_431_);
v___x_436_ = l_Lean_ExprStructEq_hash(v_a_428_);
v___x_437_ = 32ULL;
v___x_438_ = lean_uint64_shift_right(v___x_436_, v___x_437_);
v_fold_439_ = lean_uint64_xor(v___x_436_, v___x_438_);
v___x_440_ = 16ULL;
v___x_441_ = lean_uint64_shift_right(v_fold_439_, v___x_440_);
v___x_442_ = lean_uint64_xor(v_fold_439_, v___x_441_);
v___x_443_ = lean_uint64_to_usize(v___x_442_);
v___x_444_ = lean_usize_of_nat(v___x_435_);
v___x_445_ = ((size_t)1ULL);
v___x_446_ = lean_usize_sub(v___x_444_, v___x_445_);
v___x_447_ = lean_usize_land(v___x_443_, v___x_446_);
v_bkt_448_ = lean_array_uget_borrowed(v_buckets_431_, v___x_447_);
v___x_449_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(v_a_428_, v_bkt_448_);
if (v___x_449_ == 0)
{
lean_object* v___x_450_; lean_object* v_size_x27_451_; lean_object* v___x_452_; lean_object* v_buckets_x27_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; uint8_t v___x_459_; 
v___x_450_ = lean_unsigned_to_nat(1u);
v_size_x27_451_ = lean_nat_add(v_size_430_, v___x_450_);
lean_dec(v_size_430_);
lean_inc(v_bkt_448_);
v___x_452_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_452_, 0, v_a_428_);
lean_ctor_set(v___x_452_, 1, v_b_429_);
lean_ctor_set(v___x_452_, 2, v_bkt_448_);
v_buckets_x27_453_ = lean_array_uset(v_buckets_431_, v___x_447_, v___x_452_);
v___x_454_ = lean_unsigned_to_nat(4u);
v___x_455_ = lean_nat_mul(v_size_x27_451_, v___x_454_);
v___x_456_ = lean_unsigned_to_nat(3u);
v___x_457_ = lean_nat_div(v___x_455_, v___x_456_);
lean_dec(v___x_455_);
v___x_458_ = lean_array_get_size(v_buckets_x27_453_);
v___x_459_ = lean_nat_dec_le(v___x_457_, v___x_458_);
lean_dec(v___x_457_);
if (v___x_459_ == 0)
{
lean_object* v_val_460_; lean_object* v___x_462_; 
v_val_460_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(v_buckets_x27_453_);
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 1, v_val_460_);
lean_ctor_set(v___x_433_, 0, v_size_x27_451_);
v___x_462_ = v___x_433_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v_size_x27_451_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v_val_460_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
else
{
lean_object* v___x_465_; 
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 1, v_buckets_x27_453_);
lean_ctor_set(v___x_433_, 0, v_size_x27_451_);
v___x_465_ = v___x_433_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_size_x27_451_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v_buckets_x27_453_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
else
{
lean_object* v___x_467_; lean_object* v_buckets_x27_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_472_; 
lean_inc(v_bkt_448_);
v___x_467_ = lean_box(0);
v_buckets_x27_468_ = lean_array_uset(v_buckets_431_, v___x_447_, v___x_467_);
v___x_469_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(v_a_428_, v_b_429_, v_bkt_448_);
v___x_470_ = lean_array_uset(v_buckets_x27_468_, v___x_447_, v___x_469_);
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 1, v___x_470_);
v___x_472_ = v___x_433_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v_size_430_);
lean_ctor_set(v_reuseFailAlloc_473_, 1, v___x_470_);
v___x_472_ = v_reuseFailAlloc_473_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
return v___x_472_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___redArg(lean_object* v_decl_475_, uint8_t v_isLet_476_, lean_object* v_a_477_, lean_object* v_a_478_){
_start:
{
lean_object* v___x_480_; lean_object* v_fst_482_; lean_object* v_snd_483_; lean_object* v_givenNames_486_; lean_object* v_decls_487_; lean_object* v_valueMap_488_; lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_506_; 
v___x_480_ = lean_st_ref_take(v_a_478_);
v_givenNames_486_ = lean_ctor_get(v___x_480_, 0);
v_decls_487_ = lean_ctor_get(v___x_480_, 1);
v_valueMap_488_ = lean_ctor_get(v___x_480_, 2);
v_isSharedCheck_506_ = !lean_is_exclusive(v___x_480_);
if (v_isSharedCheck_506_ == 0)
{
v___x_490_ = v___x_480_;
v_isShared_491_ = v_isSharedCheck_506_;
goto v_resetjp_489_;
}
else
{
lean_inc(v_valueMap_488_);
lean_inc(v_decls_487_);
lean_inc(v_givenNames_486_);
lean_dec(v___x_480_);
v___x_490_ = lean_box(0);
v_isShared_491_ = v_isSharedCheck_506_;
goto v_resetjp_489_;
}
v___jp_481_:
{
lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_484_ = lean_st_ref_put(v_a_478_, v_snd_483_);
v___x_485_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_485_, 0, v_fst_482_);
return v___x_485_;
}
v_resetjp_489_:
{
uint8_t v_merge_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; 
v_merge_492_ = lean_ctor_get_uint8(v_a_477_, 6);
v___x_493_ = lean_box(0);
lean_inc_ref(v_decl_475_);
v___x_494_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_494_, 0, v_decl_475_);
lean_ctor_set_uint8(v___x_494_, sizeof(void*)*1, v_isLet_476_);
v___x_495_ = lean_array_push(v_decls_487_, v___x_494_);
if (v_merge_492_ == 0)
{
lean_object* v___x_497_; 
lean_dec_ref(v_decl_475_);
if (v_isShared_491_ == 0)
{
lean_ctor_set(v___x_490_, 1, v___x_495_);
v___x_497_ = v___x_490_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v_givenNames_486_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v___x_495_);
lean_ctor_set(v_reuseFailAlloc_498_, 2, v_valueMap_488_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
v_fst_482_ = v___x_493_;
v_snd_483_ = v___x_497_;
goto v___jp_481_;
}
}
else
{
uint8_t v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_504_; 
v___x_499_ = 0;
v___x_500_ = l_Lean_LocalDecl_value(v_decl_475_, v___x_499_);
v___x_501_ = l_Lean_LocalDecl_fvarId(v_decl_475_);
lean_dec_ref(v_decl_475_);
v___x_502_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_488_, v___x_500_, v___x_501_);
if (v_isShared_491_ == 0)
{
lean_ctor_set(v___x_490_, 2, v___x_502_);
lean_ctor_set(v___x_490_, 1, v___x_495_);
v___x_504_ = v___x_490_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v_givenNames_486_);
lean_ctor_set(v_reuseFailAlloc_505_, 1, v___x_495_);
lean_ctor_set(v_reuseFailAlloc_505_, 2, v___x_502_);
v___x_504_ = v_reuseFailAlloc_505_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
v_fst_482_ = v___x_493_;
v_snd_483_ = v___x_504_;
goto v___jp_481_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___redArg___boxed(lean_object* v_decl_507_, lean_object* v_isLet_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_){
_start:
{
uint8_t v_isLet_boxed_512_; lean_object* v_res_513_; 
v_isLet_boxed_512_ = lean_unbox(v_isLet_508_);
v_res_513_ = l_Lean_Meta_ExtractLets_addDecl___redArg(v_decl_507_, v_isLet_boxed_512_, v_a_509_, v_a_510_);
lean_dec(v_a_510_);
lean_dec_ref(v_a_509_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl(lean_object* v_decl_514_, uint8_t v_isLet_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_Lean_Meta_ExtractLets_addDecl___redArg(v_decl_514_, v_isLet_515_, v_a_516_, v_a_518_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___boxed(lean_object* v_decl_525_, lean_object* v_isLet_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_){
_start:
{
uint8_t v_isLet_boxed_535_; lean_object* v_res_536_; 
v_isLet_boxed_535_ = lean_unbox(v_isLet_526_);
v_res_536_ = l_Lean_Meta_ExtractLets_addDecl(v_decl_525_, v_isLet_boxed_535_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_);
lean_dec(v_a_533_);
lean_dec_ref(v_a_532_);
lean_dec(v_a_531_);
lean_dec_ref(v_a_530_);
lean_dec(v_a_529_);
lean_dec(v_a_528_);
lean_dec_ref(v_a_527_);
return v_res_536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0(lean_object* v_00_u03b2_537_, lean_object* v_m_538_, lean_object* v_a_539_, lean_object* v_b_540_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_m_538_, v_a_539_, v_b_540_);
return v___x_541_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0(lean_object* v_00_u03b2_542_, lean_object* v_a_543_, lean_object* v_x_544_){
_start:
{
uint8_t v___x_545_; 
v___x_545_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(v_a_543_, v_x_544_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_546_, lean_object* v_a_547_, lean_object* v_x_548_){
_start:
{
uint8_t v_res_549_; lean_object* v_r_550_; 
v_res_549_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0(v_00_u03b2_546_, v_a_547_, v_x_548_);
lean_dec(v_x_548_);
lean_dec_ref(v_a_547_);
v_r_550_ = lean_box(v_res_549_);
return v_r_550_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1(lean_object* v_00_u03b2_551_, lean_object* v_data_552_){
_start:
{
lean_object* v___x_553_; 
v___x_553_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(v_data_552_);
return v___x_553_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2(lean_object* v_00_u03b2_554_, lean_object* v_a_555_, lean_object* v_b_556_, lean_object* v_x_557_){
_start:
{
lean_object* v___x_558_; 
v___x_558_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(v_a_555_, v_b_556_, v_x_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_559_, lean_object* v_i_560_, lean_object* v_source_561_, lean_object* v_target_562_){
_start:
{
lean_object* v___x_563_; 
v___x_563_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(v_i_560_, v_source_561_, v_target_562_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_564_, lean_object* v_x_565_, lean_object* v_x_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(v_x_565_, v_x_566_);
return v___x_567_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(lean_object* v_k_568_, lean_object* v_t_569_){
_start:
{
if (!lean_is_scalar(v_t_569_))
{
lean_object* v_k_570_; lean_object* v_l_571_; lean_object* v_r_572_; uint8_t v___x_573_; 
v_k_570_ = lean_ctor_get(v_t_569_, 1);
v_l_571_ = lean_ctor_get(v_t_569_, 3);
v_r_572_ = lean_ctor_get(v_t_569_, 4);
v___x_573_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_568_, v_k_570_);
switch(v___x_573_)
{
case 0:
{
v_t_569_ = v_l_571_;
goto _start;
}
case 1:
{
uint8_t v___x_575_; 
v___x_575_ = 1;
return v___x_575_;
}
case 2:
{
v_t_569_ = v_r_572_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_577_; 
v___x_577_ = 0;
return v___x_577_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg___boxed(lean_object* v_k_578_, lean_object* v_t_579_){
_start:
{
uint8_t v_res_580_; lean_object* v_r_581_; 
v_res_580_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_k_578_, v_t_579_);
lean_dec(v_t_579_);
lean_dec(v_k_578_);
v_r_581_ = lean_box(v_res_580_);
return v_r_581_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0(lean_object* v_fst_582_, lean_object* v_e_583_){
_start:
{
uint8_t v___x_584_; 
v___x_584_ = l_Lean_Expr_hasFVar(v_e_583_);
if (v___x_584_ == 0)
{
uint8_t v___x_585_; 
v___x_585_ = 2;
return v___x_585_;
}
else
{
if (lean_ptr_tag(v_e_583_) == 1)
{
lean_object* v_fvarId_586_; uint8_t v___x_587_; 
v_fvarId_586_ = lean_ctor_get(v_e_583_, 0);
v___x_587_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_fvarId_586_, v_fst_582_);
if (v___x_587_ == 0)
{
uint8_t v___x_588_; 
v___x_588_ = 1;
return v___x_588_;
}
else
{
uint8_t v___x_589_; 
v___x_589_ = 0;
return v___x_589_;
}
}
else
{
uint8_t v___x_590_; 
v___x_590_ = 1;
return v___x_590_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed(lean_object* v_fst_591_, lean_object* v_e_592_){
_start:
{
uint8_t v_res_593_; lean_object* v_r_594_; 
v_res_593_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0(v_fst_591_, v_e_592_);
lean_dec_ref(v_e_592_);
lean_dec(v_fst_591_);
v_r_594_ = lean_box(v_res_593_);
return v_r_594_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(lean_object* v___x_595_, uint8_t v___y_596_, lean_object* v_e_597_){
_start:
{
uint8_t v___x_598_; lean_object* v_d_600_; lean_object* v_b_601_; 
v___x_598_ = l_Lean_Expr_hasFVar(v_e_597_);
if (v___x_598_ == 0)
{
return v___x_598_;
}
else
{
switch(lean_ptr_tag(v_e_597_))
{
case 7:
{
lean_object* v_binderType_604_; lean_object* v_body_605_; 
v_binderType_604_ = lean_ctor_get(v_e_597_, 1);
v_body_605_ = lean_ctor_get(v_e_597_, 2);
v_d_600_ = v_binderType_604_;
v_b_601_ = v_body_605_;
goto v___jp_599_;
}
case 6:
{
lean_object* v_binderType_606_; lean_object* v_body_607_; 
v_binderType_606_ = lean_ctor_get(v_e_597_, 1);
v_body_607_ = lean_ctor_get(v_e_597_, 2);
v_d_600_ = v_binderType_606_;
v_b_601_ = v_body_607_;
goto v___jp_599_;
}
case 10:
{
lean_object* v_expr_608_; 
v_expr_608_ = lean_ctor_get(v_e_597_, 1);
v_e_597_ = v_expr_608_;
goto _start;
}
case 11:
{
lean_object* v_struct_610_; 
v_struct_610_ = lean_ctor_get(v_e_597_, 2);
v_e_597_ = v_struct_610_;
goto _start;
}
case 8:
{
lean_object* v_type_612_; lean_object* v_value_613_; lean_object* v_body_614_; uint8_t v___x_615_; 
v_type_612_ = lean_ctor_get(v_e_597_, 1);
v_value_613_ = lean_ctor_get(v_e_597_, 2);
v_body_614_ = lean_ctor_get(v_e_597_, 3);
v___x_615_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_595_, v___y_596_, v_type_612_);
if (v___x_615_ == 0)
{
uint8_t v___x_616_; 
v___x_616_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_595_, v___y_596_, v_value_613_);
if (v___x_616_ == 0)
{
v_e_597_ = v_body_614_;
goto _start;
}
else
{
return v___x_598_;
}
}
else
{
return v___x_598_;
}
}
case 5:
{
lean_object* v_fn_618_; lean_object* v_arg_619_; uint8_t v___x_620_; 
v_fn_618_ = lean_ctor_get(v_e_597_, 0);
v_arg_619_ = lean_ctor_get(v_e_597_, 1);
v___x_620_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_595_, v___y_596_, v_fn_618_);
if (v___x_620_ == 0)
{
v_e_597_ = v_arg_619_;
goto _start;
}
else
{
return v___x_598_;
}
}
default: 
{
if (lean_ptr_tag(v_e_597_) == 1)
{
lean_object* v_fvarId_622_; uint8_t v___x_623_; 
v_fvarId_622_ = lean_ctor_get(v_e_597_, 0);
v___x_623_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_fvarId_622_, v___x_595_);
return v___x_623_;
}
else
{
return v___y_596_;
}
}
}
}
v___jp_599_:
{
uint8_t v___x_602_; 
v___x_602_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_595_, v___y_596_, v_d_600_);
if (v___x_602_ == 0)
{
v_e_597_ = v_b_601_;
goto _start;
}
else
{
return v___x_598_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1___boxed(lean_object* v___x_624_, lean_object* v___y_625_, lean_object* v_e_626_){
_start:
{
uint8_t v___y_4740__boxed_627_; uint8_t v_res_628_; lean_object* v_r_629_; 
v___y_4740__boxed_627_ = lean_unbox(v___y_625_);
v_res_628_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_624_, v___y_4740__boxed_627_, v_e_626_);
lean_dec_ref(v_e_626_);
lean_dec(v___x_624_);
v_r_629_ = lean_box(v_res_628_);
return v_r_629_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(lean_object* v___x_630_, lean_object* v_e_631_){
_start:
{
uint8_t v___x_632_; lean_object* v_d_634_; lean_object* v_b_635_; 
v___x_632_ = l_Lean_Expr_hasFVar(v_e_631_);
if (v___x_632_ == 0)
{
return v___x_632_;
}
else
{
switch(lean_ptr_tag(v_e_631_))
{
case 7:
{
lean_object* v_binderType_638_; lean_object* v_body_639_; 
v_binderType_638_ = lean_ctor_get(v_e_631_, 1);
v_body_639_ = lean_ctor_get(v_e_631_, 2);
v_d_634_ = v_binderType_638_;
v_b_635_ = v_body_639_;
goto v___jp_633_;
}
case 6:
{
lean_object* v_binderType_640_; lean_object* v_body_641_; 
v_binderType_640_ = lean_ctor_get(v_e_631_, 1);
v_body_641_ = lean_ctor_get(v_e_631_, 2);
v_d_634_ = v_binderType_640_;
v_b_635_ = v_body_641_;
goto v___jp_633_;
}
case 10:
{
lean_object* v_expr_642_; 
v_expr_642_ = lean_ctor_get(v_e_631_, 1);
v_e_631_ = v_expr_642_;
goto _start;
}
case 11:
{
lean_object* v_struct_644_; 
v_struct_644_ = lean_ctor_get(v_e_631_, 2);
v_e_631_ = v_struct_644_;
goto _start;
}
case 8:
{
lean_object* v_type_646_; lean_object* v_value_647_; lean_object* v_body_648_; uint8_t v___x_649_; 
v_type_646_ = lean_ctor_get(v_e_631_, 1);
v_value_647_ = lean_ctor_get(v_e_631_, 2);
v_body_648_ = lean_ctor_get(v_e_631_, 3);
v___x_649_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_630_, v_type_646_);
if (v___x_649_ == 0)
{
uint8_t v___x_650_; 
v___x_650_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_630_, v_value_647_);
if (v___x_650_ == 0)
{
v_e_631_ = v_body_648_;
goto _start;
}
else
{
return v___x_632_;
}
}
else
{
return v___x_632_;
}
}
case 5:
{
lean_object* v_fn_652_; lean_object* v_arg_653_; uint8_t v___x_654_; 
v_fn_652_ = lean_ctor_get(v_e_631_, 0);
v_arg_653_ = lean_ctor_get(v_e_631_, 1);
v___x_654_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_630_, v_fn_652_);
if (v___x_654_ == 0)
{
v_e_631_ = v_arg_653_;
goto _start;
}
else
{
return v___x_632_;
}
}
default: 
{
if (lean_ptr_tag(v_e_631_) == 1)
{
lean_object* v_fvarId_656_; uint8_t v___x_657_; 
v_fvarId_656_ = lean_ctor_get(v_e_631_, 0);
v___x_657_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_fvarId_656_, v___x_630_);
return v___x_657_;
}
else
{
uint8_t v___x_658_; 
v___x_658_ = 0;
return v___x_658_;
}
}
}
}
v___jp_633_:
{
uint8_t v___x_636_; 
v___x_636_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_630_, v_d_634_);
if (v___x_636_ == 0)
{
v_e_631_ = v_b_635_;
goto _start;
}
else
{
return v___x_632_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___boxed(lean_object* v___x_659_, lean_object* v_e_660_){
_start:
{
uint8_t v_res_661_; lean_object* v_r_662_; 
v_res_661_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_659_, v_e_660_);
lean_dec_ref(v_e_660_);
lean_dec(v___x_659_);
v_r_662_ = lean_box(v_res_661_);
return v_r_662_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(lean_object* v_as_663_, size_t v_sz_664_, size_t v_i_665_, lean_object* v_b_666_){
_start:
{
lean_object* v_a_669_; uint8_t v___x_673_; 
v___x_673_ = lean_usize_dec_lt(v_i_665_, v_sz_664_);
if (v___x_673_ == 0)
{
lean_object* v___x_674_; 
v___x_674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_674_, 0, v_b_666_);
return v___x_674_;
}
else
{
lean_object* v_snd_675_; lean_object* v_fst_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_720_; 
v_snd_675_ = lean_ctor_get(v_b_666_, 1);
v_fst_676_ = lean_ctor_get(v_b_666_, 0);
v_isSharedCheck_720_ = !lean_is_exclusive(v_b_666_);
if (v_isSharedCheck_720_ == 0)
{
v___x_678_ = v_b_666_;
v_isShared_679_ = v_isSharedCheck_720_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_snd_675_);
lean_inc(v_fst_676_);
lean_dec(v_b_666_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_720_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v_fst_680_; lean_object* v_snd_681_; lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_719_; 
v_fst_680_ = lean_ctor_get(v_snd_675_, 0);
v_snd_681_ = lean_ctor_get(v_snd_675_, 1);
v_isSharedCheck_719_ = !lean_is_exclusive(v_snd_675_);
if (v_isSharedCheck_719_ == 0)
{
v___x_683_ = v_snd_675_;
v_isShared_684_ = v_isSharedCheck_719_;
goto v_resetjp_682_;
}
else
{
lean_inc(v_snd_681_);
lean_inc(v_fst_680_);
lean_dec(v_snd_675_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_719_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
lean_object* v_a_685_; lean_object* v_decl_694_; uint8_t v___y_702_; lean_object* v___x_711_; uint8_t v___x_712_; 
v_a_685_ = lean_array_uget_borrowed(v_as_663_, v_i_665_);
v_decl_694_ = lean_ctor_get(v_a_685_, 0);
v___x_711_ = l_Lean_LocalDecl_type(v_decl_694_);
v___x_712_ = l_Lean_Expr_hasFVar(v___x_711_);
if (v___x_712_ == 0)
{
lean_dec_ref(v___x_711_);
v___y_702_ = v___x_712_;
goto v___jp_701_;
}
else
{
uint32_t v___x_713_; uint32_t v___x_714_; uint8_t v___x_715_; 
v___x_713_ = l_Lean_Expr_approxDepth(v___x_711_);
v___x_714_ = 6;
v___x_715_ = lean_uint32_dec_lt(v___x_713_, v___x_714_);
if (v___x_715_ == 0)
{
lean_object* v___f_716_; lean_object* v___x_717_; 
lean_inc(v_fst_676_);
v___f_716_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_716_, 0, v_fst_676_);
v___x_717_ = lean_find_ext_expr(v___f_716_, v___x_711_);
lean_dec_ref(v___x_711_);
lean_dec_ref(v___f_716_);
if (!lean_is_scalar(v___x_717_))
{
lean_dec_ref_known(v___x_717_, 1);
lean_del_object(v___x_683_);
lean_del_object(v___x_678_);
goto v___jp_695_;
}
else
{
v___y_702_ = v___x_715_;
goto v___jp_701_;
}
}
else
{
uint8_t v___x_718_; 
v___x_718_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v_fst_676_, v___x_711_);
lean_dec_ref(v___x_711_);
if (v___x_718_ == 0)
{
v___y_702_ = v___x_718_;
goto v___jp_701_;
}
else
{
lean_del_object(v___x_683_);
lean_del_object(v___x_678_);
goto v___jp_695_;
}
}
}
v___jp_686_:
{
lean_object* v___x_687_; lean_object* v___x_689_; 
lean_inc(v_a_685_);
v___x_687_ = lean_array_push(v_fst_680_, v_a_685_);
if (v_isShared_684_ == 0)
{
lean_ctor_set(v___x_683_, 0, v___x_687_);
v___x_689_ = v___x_683_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v___x_687_);
lean_ctor_set(v_reuseFailAlloc_693_, 1, v_snd_681_);
v___x_689_ = v_reuseFailAlloc_693_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
lean_object* v___x_691_; 
if (v_isShared_679_ == 0)
{
lean_ctor_set(v___x_678_, 1, v___x_689_);
v___x_691_ = v___x_678_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v_fst_676_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v___x_689_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
v_a_669_ = v___x_691_;
goto v___jp_668_;
}
}
}
v___jp_695_:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; 
lean_inc(v_a_685_);
v___x_696_ = lean_array_push(v_snd_681_, v_a_685_);
v___x_697_ = l_Lean_LocalDecl_fvarId(v_decl_694_);
v___x_698_ = l_Lean_FVarIdSet_insert(v_fst_676_, v___x_697_);
v___x_699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_699_, 0, v_fst_680_);
lean_ctor_set(v___x_699_, 1, v___x_696_);
v___x_700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_700_, 0, v___x_698_);
lean_ctor_set(v___x_700_, 1, v___x_699_);
v_a_669_ = v___x_700_;
goto v___jp_668_;
}
v___jp_701_:
{
lean_object* v___x_703_; uint8_t v___x_704_; 
v___x_703_ = l_Lean_LocalDecl_value(v_decl_694_, v___y_702_);
v___x_704_ = l_Lean_Expr_hasFVar(v___x_703_);
if (v___x_704_ == 0)
{
lean_dec_ref(v___x_703_);
goto v___jp_686_;
}
else
{
uint32_t v___x_705_; uint32_t v___x_706_; uint8_t v___x_707_; 
v___x_705_ = l_Lean_Expr_approxDepth(v___x_703_);
v___x_706_ = 6;
v___x_707_ = lean_uint32_dec_lt(v___x_705_, v___x_706_);
if (v___x_707_ == 0)
{
lean_object* v___f_708_; lean_object* v___x_709_; 
lean_inc(v_fst_676_);
v___f_708_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_708_, 0, v_fst_676_);
v___x_709_ = lean_find_ext_expr(v___f_708_, v___x_703_);
lean_dec_ref(v___x_703_);
lean_dec_ref(v___f_708_);
if (!lean_is_scalar(v___x_709_))
{
lean_dec_ref_known(v___x_709_, 1);
lean_del_object(v___x_683_);
lean_del_object(v___x_678_);
goto v___jp_695_;
}
else
{
goto v___jp_686_;
}
}
else
{
uint8_t v___x_710_; 
v___x_710_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v_fst_676_, v___y_702_, v___x_703_);
lean_dec_ref(v___x_703_);
if (v___x_710_ == 0)
{
goto v___jp_686_;
}
else
{
lean_del_object(v___x_683_);
lean_del_object(v___x_678_);
goto v___jp_695_;
}
}
}
}
}
}
}
v___jp_668_:
{
size_t v___x_670_; size_t v___x_671_; 
v___x_670_ = ((size_t)1ULL);
v___x_671_ = lean_usize_add(v_i_665_, v___x_670_);
v_i_665_ = v___x_671_;
v_b_666_ = v_a_669_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg___boxed(lean_object* v_as_721_, lean_object* v_sz_722_, lean_object* v_i_723_, lean_object* v_b_724_, lean_object* v___y_725_){
_start:
{
size_t v_sz_boxed_726_; size_t v_i_boxed_727_; lean_object* v_res_728_; 
v_sz_boxed_726_ = lean_unbox_usize(v_sz_722_);
lean_dec(v_sz_722_);
v_i_boxed_727_ = lean_unbox_usize(v_i_723_);
lean_dec(v_i_723_);
v_res_728_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(v_as_721_, v_sz_boxed_726_, v_i_boxed_727_, v_b_724_);
lean_dec_ref(v_as_721_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3(lean_object* v_as_729_, size_t v_sz_730_, size_t v_i_731_, lean_object* v_b_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_){
_start:
{
lean_object* v_a_742_; uint8_t v___x_746_; 
v___x_746_ = lean_usize_dec_lt(v_i_731_, v_sz_730_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; 
v___x_747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_747_, 0, v_b_732_);
return v___x_747_;
}
else
{
lean_object* v_snd_748_; lean_object* v_fst_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_793_; 
v_snd_748_ = lean_ctor_get(v_b_732_, 1);
v_fst_749_ = lean_ctor_get(v_b_732_, 0);
v_isSharedCheck_793_ = !lean_is_exclusive(v_b_732_);
if (v_isSharedCheck_793_ == 0)
{
v___x_751_ = v_b_732_;
v_isShared_752_ = v_isSharedCheck_793_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_snd_748_);
lean_inc(v_fst_749_);
lean_dec(v_b_732_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_793_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v_fst_753_; lean_object* v_snd_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_792_; 
v_fst_753_ = lean_ctor_get(v_snd_748_, 0);
v_snd_754_ = lean_ctor_get(v_snd_748_, 1);
v_isSharedCheck_792_ = !lean_is_exclusive(v_snd_748_);
if (v_isSharedCheck_792_ == 0)
{
v___x_756_ = v_snd_748_;
v_isShared_757_ = v_isSharedCheck_792_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_snd_754_);
lean_inc(v_fst_753_);
lean_dec(v_snd_748_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_792_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v_a_758_; lean_object* v_decl_767_; uint8_t v___y_775_; lean_object* v___x_784_; uint8_t v___x_785_; 
v_a_758_ = lean_array_uget_borrowed(v_as_729_, v_i_731_);
v_decl_767_ = lean_ctor_get(v_a_758_, 0);
v___x_784_ = l_Lean_LocalDecl_type(v_decl_767_);
v___x_785_ = l_Lean_Expr_hasFVar(v___x_784_);
if (v___x_785_ == 0)
{
lean_dec_ref(v___x_784_);
v___y_775_ = v___x_785_;
goto v___jp_774_;
}
else
{
uint32_t v___x_786_; uint32_t v___x_787_; uint8_t v___x_788_; 
v___x_786_ = l_Lean_Expr_approxDepth(v___x_784_);
v___x_787_ = 6;
v___x_788_ = lean_uint32_dec_lt(v___x_786_, v___x_787_);
if (v___x_788_ == 0)
{
lean_object* v___f_789_; lean_object* v___x_790_; 
lean_inc(v_fst_749_);
v___f_789_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_789_, 0, v_fst_749_);
v___x_790_ = lean_find_ext_expr(v___f_789_, v___x_784_);
lean_dec_ref(v___x_784_);
lean_dec_ref(v___f_789_);
if (!lean_is_scalar(v___x_790_))
{
lean_dec_ref_known(v___x_790_, 1);
lean_del_object(v___x_756_);
lean_del_object(v___x_751_);
goto v___jp_768_;
}
else
{
v___y_775_ = v___x_788_;
goto v___jp_774_;
}
}
else
{
uint8_t v___x_791_; 
v___x_791_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v_fst_749_, v___x_784_);
lean_dec_ref(v___x_784_);
if (v___x_791_ == 0)
{
v___y_775_ = v___x_791_;
goto v___jp_774_;
}
else
{
lean_del_object(v___x_756_);
lean_del_object(v___x_751_);
goto v___jp_768_;
}
}
}
v___jp_759_:
{
lean_object* v___x_760_; lean_object* v___x_762_; 
lean_inc(v_a_758_);
v___x_760_ = lean_array_push(v_fst_753_, v_a_758_);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 0, v___x_760_);
v___x_762_ = v___x_756_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v___x_760_);
lean_ctor_set(v_reuseFailAlloc_766_, 1, v_snd_754_);
v___x_762_ = v_reuseFailAlloc_766_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
lean_object* v___x_764_; 
if (v_isShared_752_ == 0)
{
lean_ctor_set(v___x_751_, 1, v___x_762_);
v___x_764_ = v___x_751_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v_fst_749_);
lean_ctor_set(v_reuseFailAlloc_765_, 1, v___x_762_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
v_a_742_ = v___x_764_;
goto v___jp_741_;
}
}
}
v___jp_768_:
{
lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; 
lean_inc(v_a_758_);
v___x_769_ = lean_array_push(v_snd_754_, v_a_758_);
v___x_770_ = l_Lean_LocalDecl_fvarId(v_decl_767_);
v___x_771_ = l_Lean_FVarIdSet_insert(v_fst_749_, v___x_770_);
v___x_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_772_, 0, v_fst_753_);
lean_ctor_set(v___x_772_, 1, v___x_769_);
v___x_773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_773_, 0, v___x_771_);
lean_ctor_set(v___x_773_, 1, v___x_772_);
v_a_742_ = v___x_773_;
goto v___jp_741_;
}
v___jp_774_:
{
lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_776_ = l_Lean_LocalDecl_value(v_decl_767_, v___y_775_);
v___x_777_ = l_Lean_Expr_hasFVar(v___x_776_);
if (v___x_777_ == 0)
{
lean_dec_ref(v___x_776_);
goto v___jp_759_;
}
else
{
uint32_t v___x_778_; uint32_t v___x_779_; uint8_t v___x_780_; 
v___x_778_ = l_Lean_Expr_approxDepth(v___x_776_);
v___x_779_ = 6;
v___x_780_ = lean_uint32_dec_lt(v___x_778_, v___x_779_);
if (v___x_780_ == 0)
{
lean_object* v___f_781_; lean_object* v___x_782_; 
lean_inc(v_fst_749_);
v___f_781_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_781_, 0, v_fst_749_);
v___x_782_ = lean_find_ext_expr(v___f_781_, v___x_776_);
lean_dec_ref(v___x_776_);
lean_dec_ref(v___f_781_);
if (!lean_is_scalar(v___x_782_))
{
lean_dec_ref_known(v___x_782_, 1);
lean_del_object(v___x_756_);
lean_del_object(v___x_751_);
goto v___jp_768_;
}
else
{
goto v___jp_759_;
}
}
else
{
uint8_t v___x_783_; 
v___x_783_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v_fst_749_, v___y_775_, v___x_776_);
lean_dec_ref(v___x_776_);
if (v___x_783_ == 0)
{
goto v___jp_759_;
}
else
{
lean_del_object(v___x_756_);
lean_del_object(v___x_751_);
goto v___jp_768_;
}
}
}
}
}
}
}
v___jp_741_:
{
size_t v___x_743_; size_t v___x_744_; lean_object* v___x_745_; 
v___x_743_ = ((size_t)1ULL);
v___x_744_ = lean_usize_add(v_i_731_, v___x_743_);
v___x_745_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(v_as_729_, v_sz_730_, v___x_744_, v_a_742_);
return v___x_745_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___boxed(lean_object* v_as_794_, lean_object* v_sz_795_, lean_object* v_i_796_, lean_object* v_b_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_){
_start:
{
size_t v_sz_boxed_806_; size_t v_i_boxed_807_; lean_object* v_res_808_; 
v_sz_boxed_806_ = lean_unbox_usize(v_sz_795_);
lean_dec(v_sz_795_);
v_i_boxed_807_ = lean_unbox_usize(v_i_796_);
lean_dec(v_i_796_);
v_res_808_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3(v_as_794_, v_sz_boxed_806_, v_i_boxed_807_, v_b_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_);
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
lean_dec(v___y_800_);
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec_ref(v_as_794_);
return v_res_808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls(lean_object* v_fvar_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_){
_start:
{
lean_object* v_fvarSet_820_; lean_object* v_fvarSet_821_; lean_object* v___x_822_; lean_object* v_decls_823_; lean_object* v___x_824_; lean_object* v___x_825_; size_t v_sz_826_; size_t v___x_827_; lean_object* v___x_828_; 
v_fvarSet_820_ = lean_box(1);
v_fvarSet_821_ = l_Lean_FVarIdSet_insert(v_fvarSet_820_, v_fvar_811_);
v___x_822_ = lean_st_ref_get(v_a_814_);
v_decls_823_ = lean_ctor_get(v___x_822_, 1);
lean_inc_ref(v_decls_823_);
lean_dec(v___x_822_);
v___x_824_ = ((lean_object*)(l_Lean_Meta_ExtractLets_flushDecls___closed__0));
v___x_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_825_, 0, v_fvarSet_821_);
lean_ctor_set(v___x_825_, 1, v___x_824_);
v_sz_826_ = lean_array_size(v_decls_823_);
v___x_827_ = ((size_t)0ULL);
v___x_828_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3(v_decls_823_, v_sz_826_, v___x_827_, v___x_825_, v_a_812_, v_a_813_, v_a_814_, v_a_815_, v_a_816_, v_a_817_, v_a_818_);
lean_dec_ref(v_decls_823_);
if (lean_ptr_tag(v___x_828_) == 0)
{
lean_object* v_a_829_; lean_object* v___x_831_; uint8_t v_isShared_832_; uint8_t v_isSharedCheck_851_; 
v_a_829_ = lean_ctor_get(v___x_828_, 0);
v_isSharedCheck_851_ = !lean_is_exclusive(v___x_828_);
if (v_isSharedCheck_851_ == 0)
{
v___x_831_ = v___x_828_;
v_isShared_832_ = v_isSharedCheck_851_;
goto v_resetjp_830_;
}
else
{
lean_inc(v_a_829_);
lean_dec(v___x_828_);
v___x_831_ = lean_box(0);
v_isShared_832_ = v_isSharedCheck_851_;
goto v_resetjp_830_;
}
v_resetjp_830_:
{
lean_object* v_snd_833_; lean_object* v_fst_834_; lean_object* v_snd_835_; lean_object* v___x_836_; lean_object* v_givenNames_837_; lean_object* v_valueMap_838_; lean_object* v___x_840_; uint8_t v_isShared_841_; uint8_t v_isSharedCheck_849_; 
v_snd_833_ = lean_ctor_get(v_a_829_, 1);
lean_inc(v_snd_833_);
lean_dec(v_a_829_);
v_fst_834_ = lean_ctor_get(v_snd_833_, 0);
lean_inc(v_fst_834_);
v_snd_835_ = lean_ctor_get(v_snd_833_, 1);
lean_inc(v_snd_835_);
lean_dec(v_snd_833_);
v___x_836_ = lean_st_ref_take(v_a_814_);
v_givenNames_837_ = lean_ctor_get(v___x_836_, 0);
v_valueMap_838_ = lean_ctor_get(v___x_836_, 2);
v_isSharedCheck_849_ = !lean_is_exclusive(v___x_836_);
if (v_isSharedCheck_849_ == 0)
{
lean_object* v_unused_850_; 
v_unused_850_ = lean_ctor_get(v___x_836_, 1);
lean_dec(v_unused_850_);
v___x_840_ = v___x_836_;
v_isShared_841_ = v_isSharedCheck_849_;
goto v_resetjp_839_;
}
else
{
lean_inc(v_valueMap_838_);
lean_inc(v_givenNames_837_);
lean_dec(v___x_836_);
v___x_840_ = lean_box(0);
v_isShared_841_ = v_isSharedCheck_849_;
goto v_resetjp_839_;
}
v_resetjp_839_:
{
lean_object* v___x_843_; 
if (v_isShared_841_ == 0)
{
lean_ctor_set(v___x_840_, 1, v_fst_834_);
v___x_843_ = v___x_840_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v_givenNames_837_);
lean_ctor_set(v_reuseFailAlloc_848_, 1, v_fst_834_);
lean_ctor_set(v_reuseFailAlloc_848_, 2, v_valueMap_838_);
v___x_843_ = v_reuseFailAlloc_848_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
lean_object* v___x_844_; lean_object* v___x_846_; 
v___x_844_ = lean_st_ref_put(v_a_814_, v___x_843_);
if (v_isShared_832_ == 0)
{
lean_ctor_set(v___x_831_, 0, v_snd_835_);
v___x_846_ = v___x_831_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v_snd_835_);
v___x_846_ = v_reuseFailAlloc_847_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
return v___x_846_;
}
}
}
}
}
else
{
lean_object* v_a_852_; lean_object* v___x_854_; uint8_t v_isShared_855_; uint8_t v_isSharedCheck_859_; 
v_a_852_ = lean_ctor_get(v___x_828_, 0);
v_isSharedCheck_859_ = !lean_is_exclusive(v___x_828_);
if (v_isSharedCheck_859_ == 0)
{
v___x_854_ = v___x_828_;
v_isShared_855_ = v_isSharedCheck_859_;
goto v_resetjp_853_;
}
else
{
lean_inc(v_a_852_);
lean_dec(v___x_828_);
v___x_854_ = lean_box(0);
v_isShared_855_ = v_isSharedCheck_859_;
goto v_resetjp_853_;
}
v_resetjp_853_:
{
lean_object* v___x_857_; 
if (v_isShared_855_ == 0)
{
v___x_857_ = v___x_854_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v_a_852_);
v___x_857_ = v_reuseFailAlloc_858_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
return v___x_857_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls___boxed(lean_object* v_fvar_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l_Lean_Meta_ExtractLets_flushDecls(v_fvar_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_);
lean_dec(v_a_867_);
lean_dec_ref(v_a_866_);
lean_dec(v_a_865_);
lean_dec_ref(v_a_864_);
lean_dec(v_a_863_);
lean_dec(v_a_862_);
lean_dec_ref(v_a_861_);
return v_res_869_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0(lean_object* v_00_u03b2_870_, lean_object* v_k_871_, lean_object* v_t_872_){
_start:
{
uint8_t v___x_873_; 
v___x_873_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_k_871_, v_t_872_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___boxed(lean_object* v_00_u03b2_874_, lean_object* v_k_875_, lean_object* v_t_876_){
_start:
{
uint8_t v_res_877_; lean_object* v_r_878_; 
v_res_877_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0(v_00_u03b2_874_, v_k_875_, v_t_876_);
lean_dec(v_t_876_);
lean_dec(v_k_875_);
v_r_878_ = lean_box(v_res_877_);
return v_r_878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3(lean_object* v_as_879_, size_t v_sz_880_, size_t v_i_881_, lean_object* v_b_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_){
_start:
{
lean_object* v___x_891_; 
v___x_891_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(v_as_879_, v_sz_880_, v_i_881_, v_b_882_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___boxed(lean_object* v_as_892_, lean_object* v_sz_893_, lean_object* v_i_894_, lean_object* v_b_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_){
_start:
{
size_t v_sz_boxed_904_; size_t v_i_boxed_905_; lean_object* v_res_906_; 
v_sz_boxed_904_ = lean_unbox_usize(v_sz_893_);
lean_dec(v_sz_893_);
v_i_boxed_905_ = lean_unbox_usize(v_i_894_);
lean_dec(v_i_894_);
v_res_906_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3(v_as_892_, v_sz_boxed_904_, v_i_boxed_905_, v_b_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_);
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec(v___y_898_);
lean_dec(v___y_897_);
lean_dec_ref(v___y_896_);
lean_dec_ref(v_as_892_);
return v_res_906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0(lean_object* v_x_907_){
_start:
{
lean_object* v_decl_908_; 
v_decl_908_ = lean_ctor_get(v_x_907_, 0);
lean_inc_ref(v_decl_908_);
return v_decl_908_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0___boxed(lean_object* v_x_909_){
_start:
{
lean_object* v_res_910_; 
v_res_910_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0(v_x_909_);
lean_dec_ref(v_x_909_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1(lean_object* v_lctx_911_, lean_object* v_x1_912_, lean_object* v_x2_913_){
_start:
{
lean_object* v_decl_914_; lean_object* v___x_915_; uint8_t v___x_916_; 
v_decl_914_ = lean_ctor_get(v_x2_913_, 0);
v___x_915_ = l_Lean_LocalDecl_fvarId(v_decl_914_);
v___x_916_ = l_Lean_LocalContext_contains(v_lctx_911_, v___x_915_);
lean_dec(v___x_915_);
if (v___x_916_ == 0)
{
lean_object* v___x_917_; 
v___x_917_ = lean_array_push(v_x1_912_, v_x2_913_);
return v___x_917_;
}
else
{
lean_dec_ref(v_x2_913_);
return v_x1_912_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1___boxed(lean_object* v_lctx_918_, lean_object* v_x1_919_, lean_object* v_x2_920_){
_start:
{
lean_object* v_res_921_; 
v_res_921_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1(v_lctx_918_, v_x1_919_, v_x2_920_);
lean_dec_ref(v_lctx_918_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2(lean_object* v___f_941_, lean_object* v_inst_942_, lean_object* v_inst_943_, lean_object* v_k_944_, lean_object* v_decls_945_, lean_object* v_lctx_946_){
_start:
{
lean_object* v___y_948_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; uint8_t v___x_959_; 
v___x_955_ = lean_unsigned_to_nat(0u);
v___x_956_ = lean_array_get_size(v_decls_945_);
v___x_957_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_958_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__9));
v___x_959_ = lean_nat_dec_lt(v___x_955_, v___x_956_);
if (v___x_959_ == 0)
{
lean_dec_ref(v_lctx_946_);
lean_dec_ref(v_decls_945_);
v___y_948_ = v___x_957_;
goto v___jp_947_;
}
else
{
lean_object* v___f_960_; size_t v___x_961_; size_t v___x_962_; lean_object* v___x_963_; 
v___f_960_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_960_, 0, v_lctx_946_);
v___x_961_ = ((size_t)0ULL);
v___x_962_ = lean_usize_of_nat(v___x_956_);
v___x_963_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_958_, v___f_960_, v_decls_945_, v___x_961_, v___x_962_, v___x_957_);
v___y_948_ = v___x_963_;
goto v___jp_947_;
}
v___jp_947_:
{
lean_object* v___x_949_; size_t v_sz_950_; size_t v___x_951_; lean_object* v_decls_952_; lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_949_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__9));
v_sz_950_ = lean_array_size(v___y_948_);
v___x_951_ = ((size_t)0ULL);
v_decls_952_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_949_, v___f_941_, v_sz_950_, v___x_951_, v___y_948_);
v___x_953_ = lean_array_to_list(v_decls_952_);
v___x_954_ = l_Lean_Meta_withExistingLocalDecls___redArg(v_inst_942_, v_inst_943_, v___x_953_, v_k_944_);
return v___x_954_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg(lean_object* v_inst_965_, lean_object* v_inst_966_, lean_object* v_inst_967_, lean_object* v_decls_968_, lean_object* v_k_969_){
_start:
{
lean_object* v_toBind_970_; lean_object* v___f_971_; lean_object* v___f_972_; lean_object* v___x_973_; 
v_toBind_970_ = lean_ctor_get(v_inst_965_, 1);
lean_inc(v_toBind_970_);
v___f_971_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___closed__0));
v___f_972_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2), 6, 5);
lean_closure_set(v___f_972_, 0, v___f_971_);
lean_closure_set(v___f_972_, 1, v_inst_966_);
lean_closure_set(v___f_972_, 2, v_inst_965_);
lean_closure_set(v___f_972_, 3, v_k_969_);
lean_closure_set(v___f_972_, 4, v_decls_968_);
v___x_973_ = lean_apply_4(v_toBind_970_, lean_box(0), lean_box(0), v_inst_967_, v___f_972_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext(lean_object* v_m_974_, lean_object* v_00_u03b1_975_, lean_object* v_inst_976_, lean_object* v_inst_977_, lean_object* v_inst_978_, lean_object* v_decls_979_, lean_object* v_k_980_){
_start:
{
lean_object* v___x_981_; 
v___x_981_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg(v_inst_976_, v_inst_977_, v_inst_978_, v_decls_979_, v_k_980_);
return v___x_981_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(lean_object* v_as_982_, size_t v_i_983_, size_t v_stop_984_, lean_object* v_b_985_){
_start:
{
uint8_t v___x_986_; 
v___x_986_ = lean_usize_dec_eq(v_i_983_, v_stop_984_);
if (v___x_986_ == 0)
{
size_t v___x_987_; size_t v___x_988_; lean_object* v___x_989_; lean_object* v_decl_990_; uint8_t v_isLet_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v___x_987_ = ((size_t)1ULL);
v___x_988_ = lean_usize_sub(v_i_983_, v___x_987_);
v___x_989_ = lean_array_uget_borrowed(v_as_982_, v___x_988_);
v_decl_990_ = lean_ctor_get(v___x_989_, 0);
v_isLet_991_ = lean_ctor_get_uint8(v___x_989_, sizeof(void*)*1);
v___x_992_ = l_Lean_LocalDecl_userName(v_decl_990_);
v___x_993_ = l_Lean_LocalDecl_type(v_decl_990_);
v___x_994_ = l_Lean_LocalDecl_value(v_decl_990_, v___x_986_);
lean_inc_ref(v_decl_990_);
v___x_995_ = l_Lean_LocalDecl_toExpr(v_decl_990_);
v___x_996_ = lean_unsigned_to_nat(1u);
v___x_997_ = lean_mk_empty_array_with_capacity(v___x_996_);
v___x_998_ = lean_array_push(v___x_997_, v___x_995_);
v___x_999_ = lean_expr_abstract(v_b_985_, v___x_998_);
lean_dec_ref(v___x_998_);
lean_dec_ref(v_b_985_);
if (v_isLet_991_ == 0)
{
uint8_t v___x_1000_; lean_object* v___x_1001_; 
v___x_1000_ = 1;
v___x_1001_ = l_Lean_Expr_letE___override(v___x_992_, v___x_993_, v___x_994_, v___x_999_, v___x_1000_);
v_i_983_ = v___x_988_;
v_b_985_ = v___x_1001_;
goto _start;
}
else
{
lean_object* v___x_1003_; 
v___x_1003_ = l_Lean_Expr_letE___override(v___x_992_, v___x_993_, v___x_994_, v___x_999_, v___x_986_);
v_i_983_ = v___x_988_;
v_b_985_ = v___x_1003_;
goto _start;
}
}
else
{
return v_b_985_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0___boxed(lean_object* v_as_1005_, lean_object* v_i_1006_, lean_object* v_stop_1007_, lean_object* v_b_1008_){
_start:
{
size_t v_i_boxed_1009_; size_t v_stop_boxed_1010_; lean_object* v_res_1011_; 
v_i_boxed_1009_ = lean_unbox_usize(v_i_1006_);
lean_dec(v_i_1006_);
v_stop_boxed_1010_ = lean_unbox_usize(v_stop_1007_);
lean_dec(v_stop_1007_);
v_res_1011_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(v_as_1005_, v_i_boxed_1009_, v_stop_boxed_1010_, v_b_1008_);
lean_dec_ref(v_as_1005_);
return v_res_1011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_mkLetDecls(lean_object* v_decls_1012_, lean_object* v_e_1013_){
_start:
{
lean_object* v___x_1014_; lean_object* v___x_1015_; uint8_t v___x_1016_; 
v___x_1014_ = lean_array_get_size(v_decls_1012_);
v___x_1015_ = lean_unsigned_to_nat(0u);
v___x_1016_ = lean_nat_dec_lt(v___x_1015_, v___x_1014_);
if (v___x_1016_ == 0)
{
return v_e_1013_;
}
else
{
size_t v___x_1017_; size_t v___x_1018_; lean_object* v___x_1019_; 
v___x_1017_ = lean_usize_of_nat(v___x_1014_);
v___x_1018_ = ((size_t)0ULL);
v___x_1019_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(v_decls_1012_, v___x_1017_, v___x_1018_, v_e_1013_);
return v___x_1019_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_mkLetDecls___boxed(lean_object* v_decls_1020_, lean_object* v_e_1021_){
_start:
{
lean_object* v_res_1022_; 
v_res_1022_ = l_Lean_Meta_ExtractLets_mkLetDecls(v_decls_1020_, v_e_1021_);
lean_dec_ref(v_decls_1020_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(lean_object* v_fvarId_1023_, size_t v_sz_1024_, size_t v_i_1025_, lean_object* v_bs_1026_){
_start:
{
uint8_t v___x_1027_; 
v___x_1027_ = lean_usize_dec_lt(v_i_1025_, v_sz_1024_);
if (v___x_1027_ == 0)
{
return v_bs_1026_;
}
else
{
lean_object* v_v_1028_; lean_object* v_decl_1029_; lean_object* v___x_1030_; lean_object* v_bs_x27_1031_; lean_object* v___y_1033_; lean_object* v___x_1038_; uint8_t v___x_1039_; 
v_v_1028_ = lean_array_uget(v_bs_1026_, v_i_1025_);
v_decl_1029_ = lean_ctor_get(v_v_1028_, 0);
v___x_1030_ = lean_unsigned_to_nat(0u);
v_bs_x27_1031_ = lean_array_uset(v_bs_1026_, v_i_1025_, v___x_1030_);
v___x_1038_ = l_Lean_LocalDecl_fvarId(v_decl_1029_);
v___x_1039_ = l_Lean_instBEqFVarId_beq(v___x_1038_, v_fvarId_1023_);
lean_dec(v___x_1038_);
if (v___x_1039_ == 0)
{
v___y_1033_ = v_v_1028_;
goto v___jp_1032_;
}
else
{
lean_object* v___x_1041_; uint8_t v_isShared_1042_; uint8_t v_isSharedCheck_1046_; 
lean_inc_ref(v_decl_1029_);
v_isSharedCheck_1046_ = !lean_is_exclusive(v_v_1028_);
if (v_isSharedCheck_1046_ == 0)
{
lean_object* v_unused_1047_; 
v_unused_1047_ = lean_ctor_get(v_v_1028_, 0);
lean_dec(v_unused_1047_);
v___x_1041_ = v_v_1028_;
v_isShared_1042_ = v_isSharedCheck_1046_;
goto v_resetjp_1040_;
}
else
{
lean_dec(v_v_1028_);
v___x_1041_ = lean_box(0);
v_isShared_1042_ = v_isSharedCheck_1046_;
goto v_resetjp_1040_;
}
v_resetjp_1040_:
{
lean_object* v___x_1044_; 
if (v_isShared_1042_ == 0)
{
v___x_1044_ = v___x_1041_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v_decl_1029_);
v___x_1044_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
lean_ctor_set_uint8(v___x_1044_, sizeof(void*)*1, v___x_1039_);
v___y_1033_ = v___x_1044_;
goto v___jp_1032_;
}
}
}
v___jp_1032_:
{
size_t v___x_1034_; size_t v___x_1035_; lean_object* v___x_1036_; 
v___x_1034_ = ((size_t)1ULL);
v___x_1035_ = lean_usize_add(v_i_1025_, v___x_1034_);
v___x_1036_ = lean_array_uset(v_bs_x27_1031_, v_i_1025_, v___y_1033_);
v_i_1025_ = v___x_1035_;
v_bs_1026_ = v___x_1036_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0___boxed(lean_object* v_fvarId_1048_, lean_object* v_sz_1049_, lean_object* v_i_1050_, lean_object* v_bs_1051_){
_start:
{
size_t v_sz_boxed_1052_; size_t v_i_boxed_1053_; lean_object* v_res_1054_; 
v_sz_boxed_1052_ = lean_unbox_usize(v_sz_1049_);
lean_dec(v_sz_1049_);
v_i_boxed_1053_ = lean_unbox_usize(v_i_1050_);
lean_dec(v_i_1050_);
v_res_1054_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(v_fvarId_1048_, v_sz_boxed_1052_, v_i_boxed_1053_, v_bs_1051_);
lean_dec(v_fvarId_1048_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___redArg(lean_object* v_fvarId_1055_, lean_object* v_a_1056_){
_start:
{
lean_object* v___x_1058_; lean_object* v_givenNames_1059_; lean_object* v_decls_1060_; lean_object* v_valueMap_1061_; lean_object* v___x_1063_; uint8_t v_isShared_1064_; uint8_t v_isSharedCheck_1074_; 
v___x_1058_ = lean_st_ref_take(v_a_1056_);
v_givenNames_1059_ = lean_ctor_get(v___x_1058_, 0);
v_decls_1060_ = lean_ctor_get(v___x_1058_, 1);
v_valueMap_1061_ = lean_ctor_get(v___x_1058_, 2);
v_isSharedCheck_1074_ = !lean_is_exclusive(v___x_1058_);
if (v_isSharedCheck_1074_ == 0)
{
v___x_1063_ = v___x_1058_;
v_isShared_1064_ = v_isSharedCheck_1074_;
goto v_resetjp_1062_;
}
else
{
lean_inc(v_valueMap_1061_);
lean_inc(v_decls_1060_);
lean_inc(v_givenNames_1059_);
lean_dec(v___x_1058_);
v___x_1063_ = lean_box(0);
v_isShared_1064_ = v_isSharedCheck_1074_;
goto v_resetjp_1062_;
}
v_resetjp_1062_:
{
lean_object* v___x_1065_; size_t v_sz_1066_; size_t v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1070_; 
v___x_1065_ = lean_box(0);
v_sz_1066_ = lean_array_size(v_decls_1060_);
v___x_1067_ = ((size_t)0ULL);
v___x_1068_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(v_fvarId_1055_, v_sz_1066_, v___x_1067_, v_decls_1060_);
if (v_isShared_1064_ == 0)
{
lean_ctor_set(v___x_1063_, 1, v___x_1068_);
v___x_1070_ = v___x_1063_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v_givenNames_1059_);
lean_ctor_set(v_reuseFailAlloc_1073_, 1, v___x_1068_);
lean_ctor_set(v_reuseFailAlloc_1073_, 2, v_valueMap_1061_);
v___x_1070_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1071_ = lean_st_ref_put(v_a_1056_, v___x_1070_);
v___x_1072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1065_);
return v___x_1072_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___redArg___boxed(lean_object* v_fvarId_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_fvarId_1075_, v_a_1076_);
lean_dec(v_a_1076_);
lean_dec(v_fvarId_1075_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet(lean_object* v_fvarId_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_){
_start:
{
lean_object* v___x_1088_; 
v___x_1088_ = l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_fvarId_1079_, v_a_1082_);
return v___x_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___boxed(lean_object* v_fvarId_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l_Lean_Meta_ExtractLets_ensureIsLet(v_fvarId_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_);
lean_dec(v_a_1096_);
lean_dec_ref(v_a_1095_);
lean_dec(v_a_1094_);
lean_dec_ref(v_a_1093_);
lean_dec(v_a_1092_);
lean_dec(v_a_1091_);
lean_dec_ref(v_a_1090_);
lean_dec(v_fvarId_1089_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(size_t v_sz_1099_, size_t v_i_1100_, lean_object* v_bs_1101_){
_start:
{
uint8_t v___x_1102_; 
v___x_1102_ = lean_usize_dec_lt(v_i_1100_, v_sz_1099_);
if (v___x_1102_ == 0)
{
return v_bs_1101_;
}
else
{
lean_object* v_v_1103_; lean_object* v_decl_1104_; lean_object* v___x_1105_; lean_object* v_bs_x27_1106_; size_t v___x_1107_; size_t v___x_1108_; lean_object* v___x_1109_; 
v_v_1103_ = lean_array_uget_borrowed(v_bs_1101_, v_i_1100_);
v_decl_1104_ = lean_ctor_get(v_v_1103_, 0);
lean_inc_ref(v_decl_1104_);
v___x_1105_ = lean_unsigned_to_nat(0u);
v_bs_x27_1106_ = lean_array_uset(v_bs_1101_, v_i_1100_, v___x_1105_);
v___x_1107_ = ((size_t)1ULL);
v___x_1108_ = lean_usize_add(v_i_1100_, v___x_1107_);
v___x_1109_ = lean_array_uset(v_bs_x27_1106_, v_i_1100_, v_decl_1104_);
v_i_1100_ = v___x_1108_;
v_bs_1101_ = v___x_1109_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1___boxed(lean_object* v_sz_1111_, lean_object* v_i_1112_, lean_object* v_bs_1113_){
_start:
{
size_t v_sz_boxed_1114_; size_t v_i_boxed_1115_; lean_object* v_res_1116_; 
v_sz_boxed_1114_ = lean_unbox_usize(v_sz_1111_);
lean_dec(v_sz_1111_);
v_i_boxed_1115_ = lean_unbox_usize(v_i_1112_);
lean_dec(v_i_1112_);
v_res_1116_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_boxed_1114_, v_i_boxed_1115_, v_bs_1113_);
return v_res_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0(lean_object* v_x_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_){
_start:
{
lean_object* v___x_1126_; 
lean_inc(v___y_1120_);
lean_inc(v___y_1119_);
lean_inc_ref(v___y_1118_);
v___x_1126_ = lean_apply_8(v_x_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, lean_box(0));
return v___x_1126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0___boxed(lean_object* v_x_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
lean_object* v_res_1136_; 
v_res_1136_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0(v_x_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_);
lean_dec(v___y_1130_);
lean_dec(v___y_1129_);
lean_dec_ref(v___y_1128_);
return v_res_1136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(lean_object* v_decls_1137_, lean_object* v_x_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_){
_start:
{
lean_object* v___f_1147_; lean_object* v___x_1148_; 
lean_inc(v___y_1141_);
lean_inc(v___y_1140_);
lean_inc_ref(v___y_1139_);
v___f_1147_ = lean_alloc_closure((void*)(l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1147_, 0, v_x_1138_);
lean_closure_set(v___f_1147_, 1, v___y_1139_);
lean_closure_set(v___f_1147_, 2, v___y_1140_);
lean_closure_set(v___f_1147_, 3, v___y_1141_);
v___x_1148_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_1137_, v___f_1147_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
if (lean_ptr_tag(v___x_1148_) == 0)
{
return v___x_1148_;
}
else
{
lean_object* v_a_1149_; lean_object* v___x_1151_; uint8_t v_isShared_1152_; uint8_t v_isSharedCheck_1156_; 
v_a_1149_ = lean_ctor_get(v___x_1148_, 0);
v_isSharedCheck_1156_ = !lean_is_exclusive(v___x_1148_);
if (v_isSharedCheck_1156_ == 0)
{
v___x_1151_ = v___x_1148_;
v_isShared_1152_ = v_isSharedCheck_1156_;
goto v_resetjp_1150_;
}
else
{
lean_inc(v_a_1149_);
lean_dec(v___x_1148_);
v___x_1151_ = lean_box(0);
v_isShared_1152_ = v_isSharedCheck_1156_;
goto v_resetjp_1150_;
}
v_resetjp_1150_:
{
lean_object* v___x_1154_; 
if (v_isShared_1152_ == 0)
{
v___x_1154_ = v___x_1151_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v_a_1149_);
v___x_1154_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
return v___x_1154_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___boxed(lean_object* v_decls_1157_, lean_object* v_x_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_){
_start:
{
lean_object* v_res_1167_; 
v_res_1167_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v_decls_1157_, v_x_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_);
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
lean_dec(v___y_1163_);
lean_dec_ref(v___y_1162_);
lean_dec(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(lean_object* v___x_1168_, lean_object* v_as_1169_, size_t v_i_1170_, size_t v_stop_1171_, lean_object* v_b_1172_){
_start:
{
lean_object* v___y_1174_; uint8_t v___x_1178_; 
v___x_1178_ = lean_usize_dec_eq(v_i_1170_, v_stop_1171_);
if (v___x_1178_ == 0)
{
lean_object* v___x_1179_; lean_object* v_decl_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v___x_1179_ = lean_array_uget_borrowed(v_as_1169_, v_i_1170_);
v_decl_1180_ = lean_ctor_get(v___x_1179_, 0);
v___x_1181_ = l_Lean_LocalDecl_fvarId(v_decl_1180_);
v___x_1182_ = l_Lean_LocalContext_contains(v___x_1168_, v___x_1181_);
lean_dec(v___x_1181_);
if (v___x_1182_ == 0)
{
lean_object* v___x_1183_; 
lean_inc(v___x_1179_);
v___x_1183_ = lean_array_push(v_b_1172_, v___x_1179_);
v___y_1174_ = v___x_1183_;
goto v___jp_1173_;
}
else
{
v___y_1174_ = v_b_1172_;
goto v___jp_1173_;
}
}
else
{
return v_b_1172_;
}
v___jp_1173_:
{
size_t v___x_1175_; size_t v___x_1176_; 
v___x_1175_ = ((size_t)1ULL);
v___x_1176_ = lean_usize_add(v_i_1170_, v___x_1175_);
v_i_1170_ = v___x_1176_;
v_b_1172_ = v___y_1174_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3___boxed(lean_object* v___x_1184_, lean_object* v_as_1185_, lean_object* v_i_1186_, lean_object* v_stop_1187_, lean_object* v_b_1188_){
_start:
{
size_t v_i_boxed_1189_; size_t v_stop_boxed_1190_; lean_object* v_res_1191_; 
v_i_boxed_1189_ = lean_unbox_usize(v_i_1186_);
lean_dec(v_i_1186_);
v_stop_boxed_1190_ = lean_unbox_usize(v_stop_1187_);
lean_dec(v_stop_1187_);
v_res_1191_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(v___x_1184_, v_as_1185_, v_i_boxed_1189_, v_stop_boxed_1190_, v_b_1188_);
lean_dec_ref(v_as_1185_);
lean_dec_ref(v___x_1184_);
return v_res_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(lean_object* v_decls_1192_, lean_object* v_k_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
lean_object* v___y_1203_; lean_object* v_lctx_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; uint8_t v___x_1213_; 
v_lctx_1209_ = lean_ctor_get(v___y_1197_, 2);
v___x_1210_ = lean_unsigned_to_nat(0u);
v___x_1211_ = lean_array_get_size(v_decls_1192_);
v___x_1212_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_1213_ = lean_nat_dec_lt(v___x_1210_, v___x_1211_);
if (v___x_1213_ == 0)
{
v___y_1203_ = v___x_1212_;
goto v___jp_1202_;
}
else
{
size_t v___x_1214_; size_t v___x_1215_; lean_object* v___x_1216_; 
v___x_1214_ = ((size_t)0ULL);
v___x_1215_ = lean_usize_of_nat(v___x_1211_);
v___x_1216_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(v_lctx_1209_, v_decls_1192_, v___x_1214_, v___x_1215_, v___x_1212_);
v___y_1203_ = v___x_1216_;
goto v___jp_1202_;
}
v___jp_1202_:
{
size_t v_sz_1204_; size_t v___x_1205_; lean_object* v_decls_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
v_sz_1204_ = lean_array_size(v___y_1203_);
v___x_1205_ = ((size_t)0ULL);
v_decls_1206_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_1204_, v___x_1205_, v___y_1203_);
v___x_1207_ = lean_array_to_list(v_decls_1206_);
v___x_1208_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v___x_1207_, v_k_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_);
return v___x_1208_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg___boxed(lean_object* v_decls_1217_, lean_object* v_k_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
lean_object* v_res_1227_; 
v_res_1227_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v_decls_1217_, v_k_1218_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
lean_dec(v___y_1223_);
lean_dec_ref(v___y_1222_);
lean_dec(v___y_1221_);
lean_dec(v___y_1220_);
lean_dec_ref(v___y_1219_);
lean_dec_ref(v_decls_1217_);
return v_res_1227_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(lean_object* v_fvarId_1228_, lean_object* v_as_1229_, lean_object* v_j_1230_){
_start:
{
lean_object* v___x_1231_; uint8_t v___x_1232_; 
v___x_1231_ = lean_array_get_size(v_as_1229_);
v___x_1232_ = lean_nat_dec_lt(v_j_1230_, v___x_1231_);
if (v___x_1232_ == 0)
{
lean_object* v___x_1233_; 
lean_dec(v_j_1230_);
v___x_1233_ = lean_box(0);
return v___x_1233_;
}
else
{
lean_object* v___x_1234_; lean_object* v_decl_1235_; lean_object* v___x_1236_; uint8_t v___x_1237_; 
v___x_1234_ = lean_array_fget_borrowed(v_as_1229_, v_j_1230_);
v_decl_1235_ = lean_ctor_get(v___x_1234_, 0);
v___x_1236_ = l_Lean_LocalDecl_fvarId(v_decl_1235_);
v___x_1237_ = l_Lean_instBEqFVarId_beq(v___x_1236_, v_fvarId_1228_);
lean_dec(v___x_1236_);
if (v___x_1237_ == 0)
{
lean_object* v___x_1238_; lean_object* v___x_1239_; 
v___x_1238_ = lean_unsigned_to_nat(1u);
v___x_1239_ = lean_nat_add(v_j_1230_, v___x_1238_);
lean_dec(v_j_1230_);
v_j_1230_ = v___x_1239_;
goto _start;
}
else
{
lean_object* v___x_1241_; 
v___x_1241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1241_, 0, v_j_1230_);
return v___x_1241_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0___boxed(lean_object* v_fvarId_1242_, lean_object* v_as_1243_, lean_object* v_j_1244_){
_start:
{
lean_object* v_res_1245_; 
v_res_1245_ = l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(v_fvarId_1242_, v_as_1243_, v_j_1244_);
lean_dec_ref(v_as_1243_);
lean_dec(v_fvarId_1242_);
return v_res_1245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___redArg(lean_object* v_fvarId_1246_, lean_object* v_k_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_){
_start:
{
lean_object* v___x_1256_; lean_object* v_lctx_1257_; uint8_t v___x_1258_; 
v___x_1256_ = lean_st_ref_get(v_a_1250_);
v_lctx_1257_ = lean_ctor_get(v_a_1251_, 2);
v___x_1258_ = l_Lean_LocalContext_contains(v_lctx_1257_, v_fvarId_1246_);
if (v___x_1258_ == 0)
{
lean_object* v_decls_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; 
v_decls_1259_ = lean_ctor_get(v___x_1256_, 1);
lean_inc_ref(v_decls_1259_);
lean_dec(v___x_1256_);
v___x_1260_ = lean_unsigned_to_nat(0u);
v___x_1261_ = l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(v_fvarId_1246_, v_decls_1259_, v___x_1260_);
if (lean_obj_tag(v___x_1261_) == 1)
{
lean_object* v_val_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
v_val_1262_ = lean_ctor_get(v___x_1261_, 0);
lean_inc(v_val_1262_);
lean_dec_ref_known(v___x_1261_, 1);
v___x_1263_ = lean_unsigned_to_nat(1u);
v___x_1264_ = lean_nat_add(v_val_1262_, v___x_1263_);
lean_dec(v_val_1262_);
v___x_1265_ = l_Array_toSubarray___redArg(v_decls_1259_, v___x_1260_, v___x_1264_);
v___x_1266_ = l_Subarray_copy___redArg(v___x_1265_);
v___x_1267_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v___x_1266_, v_k_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_);
lean_dec_ref(v___x_1266_);
return v___x_1267_;
}
else
{
lean_object* v___x_1268_; 
lean_dec(v___x_1261_);
lean_dec_ref(v_decls_1259_);
lean_inc(v_a_1254_);
lean_inc_ref(v_a_1253_);
lean_inc(v_a_1252_);
lean_inc_ref(v_a_1251_);
lean_inc(v_a_1250_);
lean_inc(v_a_1249_);
lean_inc_ref(v_a_1248_);
v___x_1268_ = lean_apply_8(v_k_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, lean_box(0));
return v___x_1268_;
}
}
else
{
lean_object* v___x_1269_; 
lean_dec(v___x_1256_);
lean_inc(v_a_1254_);
lean_inc_ref(v_a_1253_);
lean_inc(v_a_1252_);
lean_inc_ref(v_a_1251_);
lean_inc(v_a_1250_);
lean_inc(v_a_1249_);
lean_inc_ref(v_a_1248_);
v___x_1269_ = lean_apply_8(v_k_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, lean_box(0));
return v___x_1269_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___redArg___boxed(lean_object* v_fvarId_1270_, lean_object* v_k_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_){
_start:
{
lean_object* v_res_1280_; 
v_res_1280_ = l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v_fvarId_1270_, v_k_1271_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_);
lean_dec(v_a_1278_);
lean_dec_ref(v_a_1277_);
lean_dec(v_a_1276_);
lean_dec_ref(v_a_1275_);
lean_dec(v_a_1274_);
lean_dec(v_a_1273_);
lean_dec_ref(v_a_1272_);
lean_dec(v_fvarId_1270_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext(lean_object* v_00_u03b1_1281_, lean_object* v_fvarId_1282_, lean_object* v_k_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_){
_start:
{
lean_object* v___x_1292_; 
v___x_1292_ = l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v_fvarId_1282_, v_k_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_, v_a_1290_);
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___boxed(lean_object* v_00_u03b1_1293_, lean_object* v_fvarId_1294_, lean_object* v_k_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_){
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l_Lean_Meta_ExtractLets_withDeclInContext(v_00_u03b1_1293_, v_fvarId_1294_, v_k_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_);
lean_dec(v_a_1302_);
lean_dec_ref(v_a_1301_);
lean_dec(v_a_1300_);
lean_dec_ref(v_a_1299_);
lean_dec(v_a_1298_);
lean_dec(v_a_1297_);
lean_dec_ref(v_a_1296_);
lean_dec(v_fvarId_1294_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2(lean_object* v_00_u03b1_1305_, lean_object* v_decls_1306_, lean_object* v_x_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
lean_object* v___x_1316_; 
v___x_1316_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v_decls_1306_, v_x_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_);
return v___x_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1317_, lean_object* v_decls_1318_, lean_object* v_x_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_){
_start:
{
lean_object* v_res_1328_; 
v_res_1328_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2(v_00_u03b1_1317_, v_decls_1318_, v_x_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_);
lean_dec(v___y_1326_);
lean_dec_ref(v___y_1325_);
lean_dec(v___y_1324_);
lean_dec_ref(v___y_1323_);
lean_dec(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
return v_res_1328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1(lean_object* v_00_u03b1_1329_, lean_object* v_decls_1330_, lean_object* v_k_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v___x_1340_; 
v___x_1340_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v_decls_1330_, v_k_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_);
return v___x_1340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___boxed(lean_object* v_00_u03b1_1341_, lean_object* v_decls_1342_, lean_object* v_k_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_){
_start:
{
lean_object* v_res_1352_; 
v_res_1352_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1(v_00_u03b1_1341_, v_decls_1342_, v_k_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_);
lean_dec(v___y_1350_);
lean_dec_ref(v___y_1349_);
lean_dec(v___y_1348_);
lean_dec_ref(v___y_1347_);
lean_dec(v___y_1346_);
lean_dec(v___y_1345_);
lean_dec_ref(v___y_1344_);
lean_dec_ref(v_decls_1342_);
return v_res_1352_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(lean_object* v_e_1353_, lean_object* v___y_1354_){
_start:
{
uint8_t v___x_1356_; 
v___x_1356_ = l_Lean_Expr_hasMVar(v_e_1353_);
if (v___x_1356_ == 0)
{
lean_object* v___x_1357_; 
v___x_1357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1357_, 0, v_e_1353_);
return v___x_1357_;
}
else
{
lean_object* v___x_1358_; lean_object* v_mctx_1359_; lean_object* v___x_1360_; lean_object* v_fst_1361_; lean_object* v_snd_1362_; lean_object* v___x_1363_; lean_object* v_cache_1364_; lean_object* v_zetaDeltaFVarIds_1365_; lean_object* v_postponed_1366_; lean_object* v_diag_1367_; lean_object* v___x_1369_; uint8_t v_isShared_1370_; uint8_t v_isSharedCheck_1376_; 
v___x_1358_ = lean_st_ref_get(v___y_1354_);
v_mctx_1359_ = lean_ctor_get(v___x_1358_, 0);
lean_inc_ref(v_mctx_1359_);
lean_dec(v___x_1358_);
v___x_1360_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1353_, v_mctx_1359_);
v_fst_1361_ = lean_ctor_get(v___x_1360_, 0);
lean_inc(v_fst_1361_);
v_snd_1362_ = lean_ctor_get(v___x_1360_, 1);
lean_inc(v_snd_1362_);
lean_dec_ref(v___x_1360_);
v___x_1363_ = lean_st_ref_take(v___y_1354_);
v_cache_1364_ = lean_ctor_get(v___x_1363_, 1);
v_zetaDeltaFVarIds_1365_ = lean_ctor_get(v___x_1363_, 2);
v_postponed_1366_ = lean_ctor_get(v___x_1363_, 3);
v_diag_1367_ = lean_ctor_get(v___x_1363_, 4);
v_isSharedCheck_1376_ = !lean_is_exclusive(v___x_1363_);
if (v_isSharedCheck_1376_ == 0)
{
lean_object* v_unused_1377_; 
v_unused_1377_ = lean_ctor_get(v___x_1363_, 0);
lean_dec(v_unused_1377_);
v___x_1369_ = v___x_1363_;
v_isShared_1370_ = v_isSharedCheck_1376_;
goto v_resetjp_1368_;
}
else
{
lean_inc(v_diag_1367_);
lean_inc(v_postponed_1366_);
lean_inc(v_zetaDeltaFVarIds_1365_);
lean_inc(v_cache_1364_);
lean_dec(v___x_1363_);
v___x_1369_ = lean_box(0);
v_isShared_1370_ = v_isSharedCheck_1376_;
goto v_resetjp_1368_;
}
v_resetjp_1368_:
{
lean_object* v___x_1372_; 
if (v_isShared_1370_ == 0)
{
lean_ctor_set(v___x_1369_, 0, v_snd_1362_);
v___x_1372_ = v___x_1369_;
goto v_reusejp_1371_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v_snd_1362_);
lean_ctor_set(v_reuseFailAlloc_1375_, 1, v_cache_1364_);
lean_ctor_set(v_reuseFailAlloc_1375_, 2, v_zetaDeltaFVarIds_1365_);
lean_ctor_set(v_reuseFailAlloc_1375_, 3, v_postponed_1366_);
lean_ctor_set(v_reuseFailAlloc_1375_, 4, v_diag_1367_);
v___x_1372_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1371_;
}
v_reusejp_1371_:
{
lean_object* v___x_1373_; lean_object* v___x_1374_; 
v___x_1373_ = lean_st_ref_put(v___y_1354_, v___x_1372_);
v___x_1374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1374_, 0, v_fst_1361_);
return v___x_1374_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg___boxed(lean_object* v_e_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_){
_start:
{
lean_object* v_res_1381_; 
v_res_1381_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_1378_, v___y_1379_);
lean_dec(v___y_1379_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0(lean_object* v_e_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
lean_object* v___x_1391_; 
v___x_1391_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_1382_, v___y_1387_);
return v___x_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___boxed(lean_object* v_e_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0(v_e_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_);
lean_dec(v___y_1399_);
lean_dec_ref(v___y_1398_);
lean_dec(v___y_1397_);
lean_dec_ref(v___y_1396_);
lean_dec(v___y_1395_);
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(lean_object* v_as_1402_, size_t v_i_1403_, size_t v_stop_1404_, lean_object* v_b_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_){
_start:
{
lean_object* v_a_1415_; uint8_t v___x_1421_; 
v___x_1421_ = lean_usize_dec_eq(v_i_1403_, v_stop_1404_);
if (v___x_1421_ == 0)
{
lean_object* v___x_1422_; 
v___x_1422_ = lean_array_uget_borrowed(v_as_1402_, v_i_1403_);
if (!lean_is_scalar(v___x_1422_))
{
lean_object* v_val_1424_; uint8_t v___x_1425_; 
v_val_1424_ = lean_ctor_get(v___x_1422_, 0);
v___x_1425_ = l_Lean_LocalDecl_isLet(v_val_1424_, v___x_1421_);
if (v___x_1425_ == 0)
{
goto v___jp_1419_;
}
else
{
uint8_t v___x_1426_; 
v___x_1426_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1424_);
if (v___x_1426_ == 0)
{
lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1427_ = l_Lean_LocalDecl_value(v_val_1424_, v___x_1421_);
v___x_1428_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v___x_1427_, v___y_1410_);
if (lean_ptr_tag(v___x_1428_) == 0)
{
lean_object* v_a_1429_; lean_object* v___x_1430_; lean_object* v_givenNames_1431_; lean_object* v_decls_1432_; lean_object* v_valueMap_1433_; lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1444_; 
v_a_1429_ = lean_ctor_get(v___x_1428_, 0);
lean_inc(v_a_1429_);
lean_dec_ref_known(v___x_1428_, 1);
v___x_1430_ = lean_st_ref_take(v___y_1408_);
v_givenNames_1431_ = lean_ctor_get(v___x_1430_, 0);
v_decls_1432_ = lean_ctor_get(v___x_1430_, 1);
v_valueMap_1433_ = lean_ctor_get(v___x_1430_, 2);
v_isSharedCheck_1444_ = !lean_is_exclusive(v___x_1430_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1435_ = v___x_1430_;
v_isShared_1436_ = v_isSharedCheck_1444_;
goto v_resetjp_1434_;
}
else
{
lean_inc(v_valueMap_1433_);
lean_inc(v_decls_1432_);
lean_inc(v_givenNames_1431_);
lean_dec(v___x_1430_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1444_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1441_; 
v___x_1437_ = lean_box(0);
v___x_1438_ = l_Lean_LocalDecl_fvarId(v_val_1424_);
v___x_1439_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_1433_, v_a_1429_, v___x_1438_);
if (v_isShared_1436_ == 0)
{
lean_ctor_set(v___x_1435_, 2, v___x_1439_);
v___x_1441_ = v___x_1435_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v_givenNames_1431_);
lean_ctor_set(v_reuseFailAlloc_1443_, 1, v_decls_1432_);
lean_ctor_set(v_reuseFailAlloc_1443_, 2, v___x_1439_);
v___x_1441_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
lean_object* v___x_1442_; 
v___x_1442_ = lean_st_ref_put(v___y_1408_, v___x_1441_);
v_a_1415_ = v___x_1437_;
goto v___jp_1414_;
}
}
}
else
{
lean_object* v_a_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1452_; 
v_a_1445_ = lean_ctor_get(v___x_1428_, 0);
v_isSharedCheck_1452_ = !lean_is_exclusive(v___x_1428_);
if (v_isSharedCheck_1452_ == 0)
{
v___x_1447_ = v___x_1428_;
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_a_1445_);
lean_dec(v___x_1428_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v___x_1450_; 
if (v_isShared_1448_ == 0)
{
v___x_1450_ = v___x_1447_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v_a_1445_);
v___x_1450_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
return v___x_1450_;
}
}
}
}
else
{
goto v___jp_1419_;
}
}
}
else
{
lean_object* v___x_1423_; 
v___x_1423_ = lean_box(0);
v_a_1415_ = v___x_1423_;
goto v___jp_1414_;
}
}
else
{
lean_object* v___x_1453_; 
v___x_1453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1453_, 0, v_b_1405_);
return v___x_1453_;
}
v___jp_1414_:
{
size_t v___x_1416_; size_t v___x_1417_; 
v___x_1416_ = ((size_t)1ULL);
v___x_1417_ = lean_usize_add(v_i_1403_, v___x_1416_);
v_i_1403_ = v___x_1417_;
v_b_1405_ = v_a_1415_;
goto _start;
}
v___jp_1419_:
{
lean_object* v___x_1420_; 
v___x_1420_ = lean_box(0);
v_a_1415_ = v___x_1420_;
goto v___jp_1414_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6___boxed(lean_object* v_as_1454_, lean_object* v_i_1455_, lean_object* v_stop_1456_, lean_object* v_b_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_){
_start:
{
size_t v_i_boxed_1466_; size_t v_stop_boxed_1467_; lean_object* v_res_1468_; 
v_i_boxed_1466_ = lean_unbox_usize(v_i_1455_);
lean_dec(v_i_1455_);
v_stop_boxed_1467_ = lean_unbox_usize(v_stop_1456_);
lean_dec(v_stop_1456_);
v_res_1468_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(v_as_1454_, v_i_boxed_1466_, v_stop_boxed_1467_, v_b_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_);
lean_dec(v___y_1464_);
lean_dec_ref(v___y_1463_);
lean_dec(v___y_1462_);
lean_dec_ref(v___y_1461_);
lean_dec(v___y_1460_);
lean_dec(v___y_1459_);
lean_dec_ref(v___y_1458_);
lean_dec_ref(v_as_1454_);
return v_res_1468_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(lean_object* v_as_1469_, size_t v_i_1470_, size_t v_stop_1471_, lean_object* v_b_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_){
_start:
{
lean_object* v_a_1482_; uint8_t v___x_1488_; 
v___x_1488_ = lean_usize_dec_eq(v_i_1470_, v_stop_1471_);
if (v___x_1488_ == 0)
{
lean_object* v___x_1489_; 
v___x_1489_ = lean_array_uget_borrowed(v_as_1469_, v_i_1470_);
if (!lean_is_scalar(v___x_1489_))
{
lean_object* v_val_1491_; uint8_t v___x_1492_; 
v_val_1491_ = lean_ctor_get(v___x_1489_, 0);
v___x_1492_ = l_Lean_LocalDecl_isLet(v_val_1491_, v___x_1488_);
if (v___x_1492_ == 0)
{
goto v___jp_1486_;
}
else
{
uint8_t v___x_1493_; 
v___x_1493_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1491_);
if (v___x_1493_ == 0)
{
lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1494_ = l_Lean_LocalDecl_value(v_val_1491_, v___x_1488_);
v___x_1495_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v___x_1494_, v___y_1477_);
if (lean_ptr_tag(v___x_1495_) == 0)
{
lean_object* v_a_1496_; lean_object* v___x_1497_; lean_object* v_givenNames_1498_; lean_object* v_decls_1499_; lean_object* v_valueMap_1500_; lean_object* v___x_1502_; uint8_t v_isShared_1503_; uint8_t v_isSharedCheck_1511_; 
v_a_1496_ = lean_ctor_get(v___x_1495_, 0);
lean_inc(v_a_1496_);
lean_dec_ref_known(v___x_1495_, 1);
v___x_1497_ = lean_st_ref_take(v___y_1475_);
v_givenNames_1498_ = lean_ctor_get(v___x_1497_, 0);
v_decls_1499_ = lean_ctor_get(v___x_1497_, 1);
v_valueMap_1500_ = lean_ctor_get(v___x_1497_, 2);
v_isSharedCheck_1511_ = !lean_is_exclusive(v___x_1497_);
if (v_isSharedCheck_1511_ == 0)
{
v___x_1502_ = v___x_1497_;
v_isShared_1503_ = v_isSharedCheck_1511_;
goto v_resetjp_1501_;
}
else
{
lean_inc(v_valueMap_1500_);
lean_inc(v_decls_1499_);
lean_inc(v_givenNames_1498_);
lean_dec(v___x_1497_);
v___x_1502_ = lean_box(0);
v_isShared_1503_ = v_isSharedCheck_1511_;
goto v_resetjp_1501_;
}
v_resetjp_1501_:
{
lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1508_; 
v___x_1504_ = lean_box(0);
v___x_1505_ = l_Lean_LocalDecl_fvarId(v_val_1491_);
v___x_1506_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_1500_, v_a_1496_, v___x_1505_);
if (v_isShared_1503_ == 0)
{
lean_ctor_set(v___x_1502_, 2, v___x_1506_);
v___x_1508_ = v___x_1502_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v_givenNames_1498_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v_decls_1499_);
lean_ctor_set(v_reuseFailAlloc_1510_, 2, v___x_1506_);
v___x_1508_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
lean_object* v___x_1509_; 
v___x_1509_ = lean_st_ref_put(v___y_1475_, v___x_1508_);
v_a_1482_ = v___x_1504_;
goto v___jp_1481_;
}
}
}
else
{
lean_object* v_a_1512_; lean_object* v___x_1514_; uint8_t v_isShared_1515_; uint8_t v_isSharedCheck_1519_; 
v_a_1512_ = lean_ctor_get(v___x_1495_, 0);
v_isSharedCheck_1519_ = !lean_is_exclusive(v___x_1495_);
if (v_isSharedCheck_1519_ == 0)
{
v___x_1514_ = v___x_1495_;
v_isShared_1515_ = v_isSharedCheck_1519_;
goto v_resetjp_1513_;
}
else
{
lean_inc(v_a_1512_);
lean_dec(v___x_1495_);
v___x_1514_ = lean_box(0);
v_isShared_1515_ = v_isSharedCheck_1519_;
goto v_resetjp_1513_;
}
v_resetjp_1513_:
{
lean_object* v___x_1517_; 
if (v_isShared_1515_ == 0)
{
v___x_1517_ = v___x_1514_;
goto v_reusejp_1516_;
}
else
{
lean_object* v_reuseFailAlloc_1518_; 
v_reuseFailAlloc_1518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1518_, 0, v_a_1512_);
v___x_1517_ = v_reuseFailAlloc_1518_;
goto v_reusejp_1516_;
}
v_reusejp_1516_:
{
return v___x_1517_;
}
}
}
}
else
{
goto v___jp_1486_;
}
}
}
else
{
lean_object* v___x_1490_; 
v___x_1490_ = lean_box(0);
v_a_1482_ = v___x_1490_;
goto v___jp_1481_;
}
}
else
{
lean_object* v___x_1520_; 
v___x_1520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1520_, 0, v_b_1472_);
return v___x_1520_;
}
v___jp_1481_:
{
size_t v___x_1483_; size_t v___x_1484_; lean_object* v___x_1485_; 
v___x_1483_ = ((size_t)1ULL);
v___x_1484_ = lean_usize_add(v_i_1470_, v___x_1483_);
v___x_1485_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(v_as_1469_, v___x_1484_, v_stop_1471_, v_a_1482_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_);
return v___x_1485_;
}
v___jp_1486_:
{
lean_object* v___x_1487_; 
v___x_1487_ = lean_box(0);
v_a_1482_ = v___x_1487_;
goto v___jp_1481_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3___boxed(lean_object* v_as_1521_, lean_object* v_i_1522_, lean_object* v_stop_1523_, lean_object* v_b_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_){
_start:
{
size_t v_i_boxed_1533_; size_t v_stop_boxed_1534_; lean_object* v_res_1535_; 
v_i_boxed_1533_ = lean_unbox_usize(v_i_1522_);
lean_dec(v_i_1522_);
v_stop_boxed_1534_ = lean_unbox_usize(v_stop_1523_);
lean_dec(v_stop_1523_);
v_res_1535_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_as_1521_, v_i_boxed_1533_, v_stop_boxed_1534_, v_b_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_);
lean_dec(v___y_1531_);
lean_dec_ref(v___y_1530_);
lean_dec(v___y_1529_);
lean_dec_ref(v___y_1528_);
lean_dec(v___y_1527_);
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec_ref(v_as_1521_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(lean_object* v_x_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_){
_start:
{
if (lean_ptr_tag(v_x_1536_) == 0)
{
lean_object* v_cs_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1559_; 
v_cs_1545_ = lean_ctor_get(v_x_1536_, 0);
v_isSharedCheck_1559_ = !lean_is_exclusive(v_x_1536_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1547_ = v_x_1536_;
v_isShared_1548_ = v_isSharedCheck_1559_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_cs_1545_);
lean_dec(v_x_1536_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1559_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; uint8_t v___x_1552_; 
v___x_1549_ = lean_unsigned_to_nat(0u);
v___x_1550_ = lean_array_get_size(v_cs_1545_);
v___x_1551_ = lean_box(0);
v___x_1552_ = lean_nat_dec_lt(v___x_1549_, v___x_1550_);
if (v___x_1552_ == 0)
{
lean_object* v___x_1554_; 
lean_dec_ref(v_cs_1545_);
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 0, v___x_1551_);
v___x_1554_ = v___x_1547_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1551_);
v___x_1554_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
return v___x_1554_;
}
}
else
{
size_t v___x_1556_; size_t v___x_1557_; lean_object* v___x_1558_; 
lean_del_object(v___x_1547_);
v___x_1556_ = ((size_t)0ULL);
v___x_1557_ = lean_usize_of_nat(v___x_1550_);
v___x_1558_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_cs_1545_, v___x_1556_, v___x_1557_, v___x_1551_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_);
lean_dec_ref(v_cs_1545_);
return v___x_1558_;
}
}
}
else
{
lean_object* v_vs_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1574_; 
v_vs_1560_ = lean_ctor_get(v_x_1536_, 0);
v_isSharedCheck_1574_ = !lean_is_exclusive(v_x_1536_);
if (v_isSharedCheck_1574_ == 0)
{
v___x_1562_ = v_x_1536_;
v_isShared_1563_ = v_isSharedCheck_1574_;
goto v_resetjp_1561_;
}
else
{
lean_inc(v_vs_1560_);
lean_dec(v_x_1536_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1574_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; uint8_t v___x_1567_; 
v___x_1564_ = lean_unsigned_to_nat(0u);
v___x_1565_ = lean_array_get_size(v_vs_1560_);
v___x_1566_ = lean_box(0);
v___x_1567_ = lean_nat_dec_lt(v___x_1564_, v___x_1565_);
if (v___x_1567_ == 0)
{
lean_object* v___x_1569_; 
lean_dec_ref(v_vs_1560_);
if (v_isShared_1563_ == 0)
{
lean_ctor_set_tag(v___x_1562_, 0);
lean_ctor_set(v___x_1562_, 0, v___x_1566_);
v___x_1569_ = v___x_1562_;
goto v_reusejp_1568_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v___x_1566_);
v___x_1569_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1568_;
}
v_reusejp_1568_:
{
return v___x_1569_;
}
}
else
{
size_t v___x_1571_; size_t v___x_1572_; lean_object* v___x_1573_; 
lean_del_object(v___x_1562_);
v___x_1571_ = ((size_t)0ULL);
v___x_1572_ = lean_usize_of_nat(v___x_1565_);
v___x_1573_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_vs_1560_, v___x_1571_, v___x_1572_, v___x_1566_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_);
lean_dec_ref(v_vs_1560_);
return v___x_1573_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(lean_object* v_as_1575_, size_t v_i_1576_, size_t v_stop_1577_, lean_object* v_b_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_){
_start:
{
uint8_t v___x_1587_; 
v___x_1587_ = lean_usize_dec_eq(v_i_1576_, v_stop_1577_);
if (v___x_1587_ == 0)
{
lean_object* v___x_1588_; lean_object* v___x_1589_; 
v___x_1588_ = lean_array_uget_borrowed(v_as_1575_, v_i_1576_);
lean_inc(v___x_1588_);
v___x_1589_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v___x_1588_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_);
if (lean_ptr_tag(v___x_1589_) == 0)
{
lean_object* v_a_1590_; size_t v___x_1591_; size_t v___x_1592_; 
v_a_1590_ = lean_ctor_get(v___x_1589_, 0);
lean_inc(v_a_1590_);
lean_dec_ref_known(v___x_1589_, 1);
v___x_1591_ = ((size_t)1ULL);
v___x_1592_ = lean_usize_add(v_i_1576_, v___x_1591_);
v_i_1576_ = v___x_1592_;
v_b_1578_ = v_a_1590_;
goto _start;
}
else
{
return v___x_1589_;
}
}
else
{
lean_object* v___x_1594_; 
v___x_1594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1594_, 0, v_b_1578_);
return v___x_1594_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_as_1595_, lean_object* v_i_1596_, lean_object* v_stop_1597_, lean_object* v_b_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_){
_start:
{
size_t v_i_boxed_1607_; size_t v_stop_boxed_1608_; lean_object* v_res_1609_; 
v_i_boxed_1607_ = lean_unbox_usize(v_i_1596_);
lean_dec(v_i_1596_);
v_stop_boxed_1608_ = lean_unbox_usize(v_stop_1597_);
lean_dec(v_stop_1597_);
v_res_1609_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_as_1595_, v_i_boxed_1607_, v_stop_boxed_1608_, v_b_1598_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_);
lean_dec(v___y_1605_);
lean_dec_ref(v___y_1604_);
lean_dec(v___y_1603_);
lean_dec_ref(v___y_1602_);
lean_dec(v___y_1601_);
lean_dec(v___y_1600_);
lean_dec_ref(v___y_1599_);
lean_dec_ref(v_as_1595_);
return v_res_1609_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3___boxed(lean_object* v_x_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_){
_start:
{
lean_object* v_res_1619_; 
v_res_1619_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v_x_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_);
lean_dec(v___y_1617_);
lean_dec_ref(v___y_1616_);
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec(v___y_1612_);
lean_dec_ref(v___y_1611_);
return v_res_1619_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(lean_object* v_t_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_){
_start:
{
lean_object* v_root_1629_; lean_object* v_tail_1630_; lean_object* v___x_1631_; 
v_root_1629_ = lean_ctor_get(v_t_1620_, 0);
lean_inc_ref(v_root_1629_);
v_tail_1630_ = lean_ctor_get(v_t_1620_, 1);
lean_inc_ref(v_tail_1630_);
lean_dec_ref(v_t_1620_);
v___x_1631_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v_root_1629_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_);
if (lean_ptr_tag(v___x_1631_) == 0)
{
lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1645_; 
v_isSharedCheck_1645_ = !lean_is_exclusive(v___x_1631_);
if (v_isSharedCheck_1645_ == 0)
{
lean_object* v_unused_1646_; 
v_unused_1646_ = lean_ctor_get(v___x_1631_, 0);
lean_dec(v_unused_1646_);
v___x_1633_ = v___x_1631_;
v_isShared_1634_ = v_isSharedCheck_1645_;
goto v_resetjp_1632_;
}
else
{
lean_dec(v___x_1631_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1645_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; uint8_t v___x_1638_; 
v___x_1635_ = lean_unsigned_to_nat(0u);
v___x_1636_ = lean_array_get_size(v_tail_1630_);
v___x_1637_ = lean_box(0);
v___x_1638_ = lean_nat_dec_lt(v___x_1635_, v___x_1636_);
if (v___x_1638_ == 0)
{
lean_object* v___x_1640_; 
lean_dec_ref(v_tail_1630_);
if (v_isShared_1634_ == 0)
{
lean_ctor_set(v___x_1633_, 0, v___x_1637_);
v___x_1640_ = v___x_1633_;
goto v_reusejp_1639_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v___x_1637_);
v___x_1640_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1639_;
}
v_reusejp_1639_:
{
return v___x_1640_;
}
}
else
{
size_t v___x_1642_; size_t v___x_1643_; lean_object* v___x_1644_; 
lean_del_object(v___x_1633_);
v___x_1642_ = ((size_t)0ULL);
v___x_1643_ = lean_usize_of_nat(v___x_1636_);
v___x_1644_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1630_, v___x_1642_, v___x_1643_, v___x_1637_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_);
lean_dec_ref(v_tail_1630_);
return v___x_1644_;
}
}
}
else
{
lean_dec_ref(v_tail_1630_);
return v___x_1631_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4___boxed(lean_object* v_t_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_){
_start:
{
lean_object* v_res_1656_; 
v_res_1656_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(v_t_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_);
lean_dec(v___y_1654_);
lean_dec_ref(v___y_1653_);
lean_dec(v___y_1652_);
lean_dec_ref(v___y_1651_);
lean_dec(v___y_1650_);
lean_dec(v___y_1649_);
lean_dec_ref(v___y_1648_);
return v_res_1656_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1657_; 
v___x_1657_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(lean_object* v_x_1658_, size_t v_x_1659_, size_t v_x_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_){
_start:
{
if (lean_ptr_tag(v_x_1658_) == 0)
{
lean_object* v_cs_1669_; lean_object* v___x_1670_; size_t v___x_1671_; lean_object* v_j_1672_; lean_object* v___x_1673_; size_t v___x_1674_; size_t v___x_1675_; size_t v___x_1676_; size_t v___x_1677_; size_t v___x_1678_; size_t v___x_1679_; lean_object* v___x_1680_; 
v_cs_1669_ = lean_ctor_get(v_x_1658_, 0);
lean_inc_ref(v_cs_1669_);
lean_dec_ref_known(v_x_1658_, 1);
v___x_1670_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0);
v___x_1671_ = lean_usize_shift_right(v_x_1659_, v_x_1660_);
v_j_1672_ = lean_usize_to_nat(v___x_1671_);
v___x_1673_ = lean_array_get_borrowed(v___x_1670_, v_cs_1669_, v_j_1672_);
v___x_1674_ = ((size_t)1ULL);
v___x_1675_ = lean_usize_shift_left(v___x_1674_, v_x_1660_);
v___x_1676_ = lean_usize_sub(v___x_1675_, v___x_1674_);
v___x_1677_ = lean_usize_land(v_x_1659_, v___x_1676_);
v___x_1678_ = ((size_t)5ULL);
v___x_1679_ = lean_usize_sub(v_x_1660_, v___x_1678_);
lean_inc(v___x_1673_);
v___x_1680_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v___x_1673_, v___x_1677_, v___x_1679_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_);
if (lean_ptr_tag(v___x_1680_) == 0)
{
lean_object* v___x_1682_; uint8_t v_isShared_1683_; uint8_t v_isSharedCheck_1695_; 
v_isSharedCheck_1695_ = !lean_is_exclusive(v___x_1680_);
if (v_isSharedCheck_1695_ == 0)
{
lean_object* v_unused_1696_; 
v_unused_1696_ = lean_ctor_get(v___x_1680_, 0);
lean_dec(v_unused_1696_);
v___x_1682_ = v___x_1680_;
v_isShared_1683_ = v_isSharedCheck_1695_;
goto v_resetjp_1681_;
}
else
{
lean_dec(v___x_1680_);
v___x_1682_ = lean_box(0);
v_isShared_1683_ = v_isSharedCheck_1695_;
goto v_resetjp_1681_;
}
v_resetjp_1681_:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; uint8_t v___x_1688_; 
v___x_1684_ = lean_unsigned_to_nat(1u);
v___x_1685_ = lean_nat_add(v_j_1672_, v___x_1684_);
lean_dec(v_j_1672_);
v___x_1686_ = lean_array_get_size(v_cs_1669_);
v___x_1687_ = lean_box(0);
v___x_1688_ = lean_nat_dec_lt(v___x_1685_, v___x_1686_);
if (v___x_1688_ == 0)
{
lean_object* v___x_1690_; 
lean_dec(v___x_1685_);
lean_dec_ref(v_cs_1669_);
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 0, v___x_1687_);
v___x_1690_ = v___x_1682_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v___x_1687_);
v___x_1690_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
return v___x_1690_;
}
}
else
{
size_t v___x_1692_; size_t v___x_1693_; lean_object* v___x_1694_; 
lean_del_object(v___x_1682_);
v___x_1692_ = lean_usize_of_nat(v___x_1685_);
lean_dec(v___x_1685_);
v___x_1693_ = lean_usize_of_nat(v___x_1686_);
v___x_1694_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_cs_1669_, v___x_1692_, v___x_1693_, v___x_1687_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_);
lean_dec_ref(v_cs_1669_);
return v___x_1694_;
}
}
}
else
{
lean_dec(v_j_1672_);
lean_dec_ref(v_cs_1669_);
return v___x_1680_;
}
}
else
{
lean_object* v_vs_1697_; lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1711_; 
v_vs_1697_ = lean_ctor_get(v_x_1658_, 0);
v_isSharedCheck_1711_ = !lean_is_exclusive(v_x_1658_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1699_ = v_x_1658_;
v_isShared_1700_ = v_isSharedCheck_1711_;
goto v_resetjp_1698_;
}
else
{
lean_inc(v_vs_1697_);
lean_dec(v_x_1658_);
v___x_1699_ = lean_box(0);
v_isShared_1700_ = v_isSharedCheck_1711_;
goto v_resetjp_1698_;
}
v_resetjp_1698_:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v___x_1701_ = lean_usize_to_nat(v_x_1659_);
v___x_1702_ = lean_array_get_size(v_vs_1697_);
v___x_1703_ = lean_box(0);
v___x_1704_ = lean_nat_dec_lt(v___x_1701_, v___x_1702_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1706_; 
lean_dec(v___x_1701_);
lean_dec_ref(v_vs_1697_);
if (v_isShared_1700_ == 0)
{
lean_ctor_set_tag(v___x_1699_, 0);
lean_ctor_set(v___x_1699_, 0, v___x_1703_);
v___x_1706_ = v___x_1699_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v___x_1703_);
v___x_1706_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
return v___x_1706_;
}
}
else
{
size_t v___x_1708_; size_t v___x_1709_; lean_object* v___x_1710_; 
lean_del_object(v___x_1699_);
v___x_1708_ = lean_usize_of_nat(v___x_1701_);
lean_dec(v___x_1701_);
v___x_1709_ = lean_usize_of_nat(v___x_1702_);
v___x_1710_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_vs_1697_, v___x_1708_, v___x_1709_, v___x_1703_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_);
lean_dec_ref(v_vs_1697_);
return v___x_1710_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___boxed(lean_object* v_x_1712_, lean_object* v_x_1713_, lean_object* v_x_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_){
_start:
{
size_t v_x_7394__boxed_1723_; size_t v_x_7395__boxed_1724_; lean_object* v_res_1725_; 
v_x_7394__boxed_1723_ = lean_unbox_usize(v_x_1713_);
lean_dec(v_x_1713_);
v_x_7395__boxed_1724_ = lean_unbox_usize(v_x_1714_);
lean_dec(v_x_1714_);
v_res_1725_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v_x_1712_, v_x_7394__boxed_1723_, v_x_7395__boxed_1724_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_);
lean_dec(v___y_1721_);
lean_dec_ref(v___y_1720_);
lean_dec(v___y_1719_);
lean_dec_ref(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec(v___y_1716_);
lean_dec_ref(v___y_1715_);
return v_res_1725_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(lean_object* v_t_1726_, lean_object* v_start_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_){
_start:
{
lean_object* v___x_1736_; uint8_t v___x_1737_; 
v___x_1736_ = lean_unsigned_to_nat(0u);
v___x_1737_ = lean_nat_dec_eq(v_start_1727_, v___x_1736_);
if (v___x_1737_ == 0)
{
lean_object* v_root_1738_; lean_object* v_tail_1739_; size_t v_shift_1740_; lean_object* v_tailOff_1741_; uint8_t v___x_1742_; 
v_root_1738_ = lean_ctor_get(v_t_1726_, 0);
lean_inc_ref(v_root_1738_);
v_tail_1739_ = lean_ctor_get(v_t_1726_, 1);
lean_inc_ref(v_tail_1739_);
v_shift_1740_ = lean_ctor_get_usize(v_t_1726_, 4);
v_tailOff_1741_ = lean_ctor_get(v_t_1726_, 3);
lean_inc(v_tailOff_1741_);
lean_dec_ref(v_t_1726_);
v___x_1742_ = lean_nat_dec_le(v_tailOff_1741_, v_start_1727_);
if (v___x_1742_ == 0)
{
size_t v___x_1743_; lean_object* v___x_1744_; 
lean_dec(v_tailOff_1741_);
v___x_1743_ = lean_usize_of_nat(v_start_1727_);
v___x_1744_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v_root_1738_, v___x_1743_, v_shift_1740_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_);
if (lean_ptr_tag(v___x_1744_) == 0)
{
lean_object* v___x_1746_; uint8_t v_isShared_1747_; uint8_t v_isSharedCheck_1757_; 
v_isSharedCheck_1757_ = !lean_is_exclusive(v___x_1744_);
if (v_isSharedCheck_1757_ == 0)
{
lean_object* v_unused_1758_; 
v_unused_1758_ = lean_ctor_get(v___x_1744_, 0);
lean_dec(v_unused_1758_);
v___x_1746_ = v___x_1744_;
v_isShared_1747_ = v_isSharedCheck_1757_;
goto v_resetjp_1745_;
}
else
{
lean_dec(v___x_1744_);
v___x_1746_ = lean_box(0);
v_isShared_1747_ = v_isSharedCheck_1757_;
goto v_resetjp_1745_;
}
v_resetjp_1745_:
{
lean_object* v___x_1748_; lean_object* v___x_1749_; uint8_t v___x_1750_; 
v___x_1748_ = lean_array_get_size(v_tail_1739_);
v___x_1749_ = lean_box(0);
v___x_1750_ = lean_nat_dec_lt(v___x_1736_, v___x_1748_);
if (v___x_1750_ == 0)
{
lean_object* v___x_1752_; 
lean_dec_ref(v_tail_1739_);
if (v_isShared_1747_ == 0)
{
lean_ctor_set(v___x_1746_, 0, v___x_1749_);
v___x_1752_ = v___x_1746_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1753_; 
v_reuseFailAlloc_1753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1753_, 0, v___x_1749_);
v___x_1752_ = v_reuseFailAlloc_1753_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
return v___x_1752_;
}
}
else
{
size_t v___x_1754_; size_t v___x_1755_; lean_object* v___x_1756_; 
lean_del_object(v___x_1746_);
v___x_1754_ = ((size_t)0ULL);
v___x_1755_ = lean_usize_of_nat(v___x_1748_);
v___x_1756_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1739_, v___x_1754_, v___x_1755_, v___x_1749_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_);
lean_dec_ref(v_tail_1739_);
return v___x_1756_;
}
}
}
else
{
lean_dec_ref(v_tail_1739_);
return v___x_1744_;
}
}
else
{
lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; uint8_t v___x_1762_; 
lean_dec_ref(v_root_1738_);
v___x_1759_ = lean_nat_sub(v_start_1727_, v_tailOff_1741_);
lean_dec(v_tailOff_1741_);
v___x_1760_ = lean_array_get_size(v_tail_1739_);
v___x_1761_ = lean_box(0);
v___x_1762_ = lean_nat_dec_lt(v___x_1759_, v___x_1760_);
if (v___x_1762_ == 0)
{
lean_object* v___x_1763_; 
lean_dec(v___x_1759_);
lean_dec_ref(v_tail_1739_);
v___x_1763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1763_, 0, v___x_1761_);
return v___x_1763_;
}
else
{
size_t v___x_1764_; size_t v___x_1765_; lean_object* v___x_1766_; 
v___x_1764_ = lean_usize_of_nat(v___x_1759_);
lean_dec(v___x_1759_);
v___x_1765_ = lean_usize_of_nat(v___x_1760_);
v___x_1766_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1739_, v___x_1764_, v___x_1765_, v___x_1761_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_);
lean_dec_ref(v_tail_1739_);
return v___x_1766_;
}
}
}
else
{
lean_object* v___x_1767_; 
v___x_1767_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(v_t_1726_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_);
return v___x_1767_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1___boxed(lean_object* v_t_1768_, lean_object* v_start_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_){
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(v_t_1768_, v_start_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_);
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
lean_dec(v___y_1774_);
lean_dec_ref(v___y_1773_);
lean_dec(v___y_1772_);
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
lean_dec(v_start_1769_);
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(lean_object* v_lctx_1779_, lean_object* v_start_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_){
_start:
{
lean_object* v_decls_1789_; lean_object* v___x_1790_; 
v_decls_1789_ = lean_ctor_get(v_lctx_1779_, 1);
lean_inc_ref(v_decls_1789_);
lean_dec_ref(v_lctx_1779_);
v___x_1790_ = l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(v_decls_1789_, v_start_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_);
return v___x_1790_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1___boxed(lean_object* v_lctx_1791_, lean_object* v_start_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_){
_start:
{
lean_object* v_res_1801_; 
v_res_1801_ = l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(v_lctx_1791_, v_start_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_);
lean_dec(v___y_1799_);
lean_dec_ref(v___y_1798_);
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
lean_dec(v___y_1795_);
lean_dec(v___y_1794_);
lean_dec_ref(v___y_1793_);
lean_dec(v_start_1792_);
return v_res_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_initializeValueMap(lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_){
_start:
{
lean_object* v_lctx_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; 
v_lctx_1810_ = lean_ctor_get(v_a_1805_, 2);
v___x_1811_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_lctx_1810_);
v___x_1812_ = l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(v_lctx_1810_, v___x_1811_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_);
return v___x_1812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_initializeValueMap___boxed(lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_){
_start:
{
lean_object* v_res_1821_; 
v_res_1821_ = l_Lean_Meta_ExtractLets_initializeValueMap(v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_);
lean_dec(v_a_1819_);
lean_dec_ref(v_a_1818_);
lean_dec(v_a_1817_);
lean_dec_ref(v_a_1816_);
lean_dec(v_a_1815_);
lean_dec(v_a_1814_);
lean_dec_ref(v_a_1813_);
return v_res_1821_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_containsLet(lean_object* v_e_1823_){
_start:
{
lean_object* v___f_1824_; lean_object* v___x_1825_; 
v___f_1824_ = ((lean_object*)(l_Lean_Meta_ExtractLets_containsLet___closed__0));
v___x_1825_ = lean_find_expr(v___f_1824_, v_e_1823_);
if (!lean_is_scalar(v___x_1825_))
{
uint8_t v___x_1827_; 
lean_dec_ref_known(v___x_1825_, 1);
v___x_1827_ = 1;
return v___x_1827_;
}
else
{
uint8_t v___x_1826_; 
v___x_1826_ = 0;
return v___x_1826_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_containsLet___boxed(lean_object* v_e_1828_){
_start:
{
uint8_t v_res_1829_; lean_object* v_r_1830_; 
v_res_1829_ = l_Lean_Meta_ExtractLets_containsLet(v_e_1828_);
lean_dec_ref(v_e_1828_);
v_r_1830_ = lean_box(v_res_1829_);
return v_r_1830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0(lean_object* v_k_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v_b_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_){
_start:
{
lean_object* v___x_1841_; 
lean_inc(v___y_1839_);
lean_inc_ref(v___y_1838_);
lean_inc(v___y_1837_);
lean_inc_ref(v___y_1836_);
lean_inc(v___y_1834_);
lean_inc(v___y_1833_);
lean_inc_ref(v___y_1832_);
v___x_1841_ = lean_apply_9(v_k_1831_, v_b_1835_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, lean_box(0));
return v___x_1841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed(lean_object* v_k_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v_b_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0(v_k_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v_b_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
lean_dec(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v___y_1848_);
lean_dec_ref(v___y_1847_);
lean_dec(v___y_1845_);
lean_dec(v___y_1844_);
lean_dec_ref(v___y_1843_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(lean_object* v_name_1853_, uint8_t v_bi_1854_, lean_object* v_type_1855_, lean_object* v_k_1856_, uint8_t v_kind_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_){
_start:
{
lean_object* v___f_1866_; lean_object* v___x_1867_; 
lean_inc(v___y_1860_);
lean_inc(v___y_1859_);
lean_inc_ref(v___y_1858_);
v___f_1866_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1866_, 0, v_k_1856_);
lean_closure_set(v___f_1866_, 1, v___y_1858_);
lean_closure_set(v___f_1866_, 2, v___y_1859_);
lean_closure_set(v___f_1866_, 3, v___y_1860_);
v___x_1867_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1853_, v_bi_1854_, v_type_1855_, v___f_1866_, v_kind_1857_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_);
if (lean_ptr_tag(v___x_1867_) == 0)
{
return v___x_1867_;
}
else
{
lean_object* v_a_1868_; lean_object* v___x_1870_; uint8_t v_isShared_1871_; uint8_t v_isSharedCheck_1875_; 
v_a_1868_ = lean_ctor_get(v___x_1867_, 0);
v_isSharedCheck_1875_ = !lean_is_exclusive(v___x_1867_);
if (v_isSharedCheck_1875_ == 0)
{
v___x_1870_ = v___x_1867_;
v_isShared_1871_ = v_isSharedCheck_1875_;
goto v_resetjp_1869_;
}
else
{
lean_inc(v_a_1868_);
lean_dec(v___x_1867_);
v___x_1870_ = lean_box(0);
v_isShared_1871_ = v_isSharedCheck_1875_;
goto v_resetjp_1869_;
}
v_resetjp_1869_:
{
lean_object* v___x_1873_; 
if (v_isShared_1871_ == 0)
{
v___x_1873_ = v___x_1870_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v_a_1868_);
v___x_1873_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
return v___x_1873_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___boxed(lean_object* v_name_1876_, lean_object* v_bi_1877_, lean_object* v_type_1878_, lean_object* v_k_1879_, lean_object* v_kind_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_){
_start:
{
uint8_t v_bi_boxed_1889_; uint8_t v_kind_boxed_1890_; lean_object* v_res_1891_; 
v_bi_boxed_1889_ = lean_unbox(v_bi_1877_);
v_kind_boxed_1890_ = lean_unbox(v_kind_1880_);
v_res_1891_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_name_1876_, v_bi_boxed_1889_, v_type_1878_, v_k_1879_, v_kind_boxed_1890_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
lean_dec(v___y_1885_);
lean_dec_ref(v___y_1884_);
lean_dec(v___y_1883_);
lean_dec(v___y_1882_);
lean_dec_ref(v___y_1881_);
return v_res_1891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0(lean_object* v_00_u03b1_1892_, lean_object* v_name_1893_, uint8_t v_bi_1894_, lean_object* v_type_1895_, lean_object* v_k_1896_, uint8_t v_kind_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_name_1893_, v_bi_1894_, v_type_1895_, v_k_1896_, v_kind_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___boxed(lean_object* v_00_u03b1_1907_, lean_object* v_name_1908_, lean_object* v_bi_1909_, lean_object* v_type_1910_, lean_object* v_k_1911_, lean_object* v_kind_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_){
_start:
{
uint8_t v_bi_boxed_1921_; uint8_t v_kind_boxed_1922_; lean_object* v_res_1923_; 
v_bi_boxed_1921_ = lean_unbox(v_bi_1909_);
v_kind_boxed_1922_ = lean_unbox(v_kind_1912_);
v_res_1923_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0(v_00_u03b1_1907_, v_name_1908_, v_bi_boxed_1921_, v_type_1910_, v_k_1911_, v_kind_boxed_1922_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_);
lean_dec(v___y_1919_);
lean_dec_ref(v___y_1918_);
lean_dec(v___y_1917_);
lean_dec_ref(v___y_1916_);
lean_dec(v___y_1915_);
lean_dec(v___y_1914_);
lean_dec_ref(v___y_1913_);
return v_res_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__4(uint8_t v_types_1924_, lean_object* v_e_1925_, lean_object* v___f_1926_, lean_object* v_____r_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_){
_start:
{
if (v_types_1924_ == 0)
{
lean_object* v___x_1936_; 
lean_inc_ref(v_e_1925_);
v___x_1936_ = l_Lean_Meta_isType(v_e_1925_, v___y_1931_, v___y_1932_, v___y_1933_, v___y_1934_);
if (lean_ptr_tag(v___x_1936_) == 0)
{
lean_object* v_a_1937_; lean_object* v___x_1939_; uint8_t v_isShared_1940_; uint8_t v_isSharedCheck_1947_; 
v_a_1937_ = lean_ctor_get(v___x_1936_, 0);
v_isSharedCheck_1947_ = !lean_is_exclusive(v___x_1936_);
if (v_isSharedCheck_1947_ == 0)
{
v___x_1939_ = v___x_1936_;
v_isShared_1940_ = v_isSharedCheck_1947_;
goto v_resetjp_1938_;
}
else
{
lean_inc(v_a_1937_);
lean_dec(v___x_1936_);
v___x_1939_ = lean_box(0);
v_isShared_1940_ = v_isSharedCheck_1947_;
goto v_resetjp_1938_;
}
v_resetjp_1938_:
{
uint8_t v___x_1941_; 
v___x_1941_ = lean_unbox(v_a_1937_);
lean_dec(v_a_1937_);
if (v___x_1941_ == 0)
{
lean_object* v___x_1942_; lean_object* v___x_1943_; 
lean_del_object(v___x_1939_);
lean_dec_ref(v_e_1925_);
v___x_1942_ = lean_box(0);
lean_inc(v___y_1934_);
lean_inc_ref(v___y_1933_);
lean_inc(v___y_1932_);
lean_inc_ref(v___y_1931_);
lean_inc(v___y_1930_);
lean_inc(v___y_1929_);
lean_inc_ref(v___y_1928_);
v___x_1943_ = lean_apply_9(v___f_1926_, v___x_1942_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_, v___y_1934_, lean_box(0));
return v___x_1943_;
}
else
{
lean_object* v___x_1945_; 
lean_dec_ref(v___f_1926_);
if (v_isShared_1940_ == 0)
{
lean_ctor_set(v___x_1939_, 0, v_e_1925_);
v___x_1945_ = v___x_1939_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v_e_1925_);
v___x_1945_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
return v___x_1945_;
}
}
}
}
else
{
lean_object* v_a_1948_; lean_object* v___x_1950_; uint8_t v_isShared_1951_; uint8_t v_isSharedCheck_1955_; 
lean_dec_ref(v___f_1926_);
lean_dec_ref(v_e_1925_);
v_a_1948_ = lean_ctor_get(v___x_1936_, 0);
v_isSharedCheck_1955_ = !lean_is_exclusive(v___x_1936_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1950_ = v___x_1936_;
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
else
{
lean_inc(v_a_1948_);
lean_dec(v___x_1936_);
v___x_1950_ = lean_box(0);
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
v_resetjp_1949_:
{
lean_object* v___x_1953_; 
if (v_isShared_1951_ == 0)
{
v___x_1953_ = v___x_1950_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v_a_1948_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
return v___x_1953_;
}
}
}
}
else
{
lean_object* v___x_1956_; lean_object* v___x_1957_; 
lean_dec_ref(v_e_1925_);
v___x_1956_ = lean_box(0);
lean_inc(v___y_1934_);
lean_inc_ref(v___y_1933_);
lean_inc(v___y_1932_);
lean_inc_ref(v___y_1931_);
lean_inc(v___y_1930_);
lean_inc(v___y_1929_);
lean_inc_ref(v___y_1928_);
v___x_1957_ = lean_apply_9(v___f_1926_, v___x_1956_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_, v___y_1934_, lean_box(0));
return v___x_1957_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__4___boxed(lean_object* v_types_1958_, lean_object* v_e_1959_, lean_object* v___f_1960_, lean_object* v_____r_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_){
_start:
{
uint8_t v_types_boxed_1970_; lean_object* v_res_1971_; 
v_types_boxed_1970_ = lean_unbox(v_types_1958_);
v_res_1971_ = l_Lean_Meta_ExtractLets_extractCore___lam__4(v_types_boxed_1970_, v_e_1959_, v___f_1960_, v_____r_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_);
lean_dec(v___y_1968_);
lean_dec_ref(v___y_1967_);
lean_dec(v___y_1966_);
lean_dec_ref(v___y_1965_);
lean_dec(v___y_1964_);
lean_dec(v___y_1963_);
lean_dec_ref(v___y_1962_);
return v_res_1971_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0(uint8_t v___y_1972_, uint8_t v___y_1973_){
_start:
{
if (v___y_1973_ == 0)
{
if (v___y_1972_ == 0)
{
uint8_t v___x_1974_; 
v___x_1974_ = 1;
return v___x_1974_;
}
else
{
return v___y_1973_;
}
}
else
{
return v___y_1972_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0___boxed(lean_object* v___y_1975_, lean_object* v___y_1976_){
_start:
{
uint8_t v___y_37408__boxed_1977_; uint8_t v___y_37409__boxed_1978_; uint8_t v_res_1979_; lean_object* v_r_1980_; 
v___y_37408__boxed_1977_ = lean_unbox(v___y_1975_);
v___y_37409__boxed_1978_ = lean_unbox(v___y_1976_);
v_res_1979_ = l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0(v___y_37408__boxed_1977_, v___y_37409__boxed_1978_);
v_r_1980_ = lean_box(v_res_1979_);
return v_r_1980_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1981_; 
v___x_1981_ = l_instMonadEIO___redArg();
return v___x_1981_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(lean_object* v_msg_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_){
_start:
{
lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v_toApplicative_2001_; lean_object* v___x_2003_; uint8_t v_isShared_2004_; uint8_t v_isSharedCheck_2072_; 
v___x_1998_ = lean_box(0);
v___x_1999_ = lean_obj_once(&l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0, &l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0_once, _init_l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0);
v___x_2000_ = l_StateRefT_x27_instMonad___redArg(v___x_1999_);
v_toApplicative_2001_ = lean_ctor_get(v___x_2000_, 0);
v_isSharedCheck_2072_ = !lean_is_exclusive(v___x_2000_);
if (v_isSharedCheck_2072_ == 0)
{
lean_object* v_unused_2073_; 
v_unused_2073_ = lean_ctor_get(v___x_2000_, 1);
lean_dec(v_unused_2073_);
v___x_2003_ = v___x_2000_;
v_isShared_2004_ = v_isSharedCheck_2072_;
goto v_resetjp_2002_;
}
else
{
lean_inc(v_toApplicative_2001_);
lean_dec(v___x_2000_);
v___x_2003_ = lean_box(0);
v_isShared_2004_ = v_isSharedCheck_2072_;
goto v_resetjp_2002_;
}
v_resetjp_2002_:
{
lean_object* v_toFunctor_2005_; lean_object* v_toSeq_2006_; lean_object* v_toSeqLeft_2007_; lean_object* v_toSeqRight_2008_; lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2070_; 
v_toFunctor_2005_ = lean_ctor_get(v_toApplicative_2001_, 0);
v_toSeq_2006_ = lean_ctor_get(v_toApplicative_2001_, 2);
v_toSeqLeft_2007_ = lean_ctor_get(v_toApplicative_2001_, 3);
v_toSeqRight_2008_ = lean_ctor_get(v_toApplicative_2001_, 4);
v_isSharedCheck_2070_ = !lean_is_exclusive(v_toApplicative_2001_);
if (v_isSharedCheck_2070_ == 0)
{
lean_object* v_unused_2071_; 
v_unused_2071_ = lean_ctor_get(v_toApplicative_2001_, 1);
lean_dec(v_unused_2071_);
v___x_2010_ = v_toApplicative_2001_;
v_isShared_2011_ = v_isSharedCheck_2070_;
goto v_resetjp_2009_;
}
else
{
lean_inc(v_toSeqRight_2008_);
lean_inc(v_toSeqLeft_2007_);
lean_inc(v_toSeq_2006_);
lean_inc(v_toFunctor_2005_);
lean_dec(v_toApplicative_2001_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2070_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v___f_2012_; lean_object* v___f_2013_; lean_object* v___f_2014_; lean_object* v___f_2015_; lean_object* v___x_2016_; lean_object* v___f_2017_; lean_object* v___f_2018_; lean_object* v___f_2019_; lean_object* v___x_2021_; 
v___f_2012_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__1));
v___f_2013_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__2));
lean_inc_ref(v_toFunctor_2005_);
v___f_2014_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2014_, 0, v_toFunctor_2005_);
v___f_2015_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2015_, 0, v_toFunctor_2005_);
v___x_2016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2016_, 0, v___f_2014_);
lean_ctor_set(v___x_2016_, 1, v___f_2015_);
v___f_2017_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2017_, 0, v_toSeqRight_2008_);
v___f_2018_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2018_, 0, v_toSeqLeft_2007_);
v___f_2019_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2019_, 0, v_toSeq_2006_);
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 4, v___f_2017_);
lean_ctor_set(v___x_2010_, 3, v___f_2018_);
lean_ctor_set(v___x_2010_, 2, v___f_2019_);
lean_ctor_set(v___x_2010_, 1, v___f_2012_);
lean_ctor_set(v___x_2010_, 0, v___x_2016_);
v___x_2021_ = v___x_2010_;
goto v_reusejp_2020_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v___x_2016_);
lean_ctor_set(v_reuseFailAlloc_2069_, 1, v___f_2012_);
lean_ctor_set(v_reuseFailAlloc_2069_, 2, v___f_2019_);
lean_ctor_set(v_reuseFailAlloc_2069_, 3, v___f_2018_);
lean_ctor_set(v_reuseFailAlloc_2069_, 4, v___f_2017_);
v___x_2021_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2020_;
}
v_reusejp_2020_:
{
lean_object* v___x_2023_; 
if (v_isShared_2004_ == 0)
{
lean_ctor_set(v___x_2003_, 1, v___f_2013_);
lean_ctor_set(v___x_2003_, 0, v___x_2021_);
v___x_2023_ = v___x_2003_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v___x_2021_);
lean_ctor_set(v_reuseFailAlloc_2068_, 1, v___f_2013_);
v___x_2023_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
lean_object* v___x_2024_; lean_object* v_toApplicative_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2066_; 
v___x_2024_ = l_StateRefT_x27_instMonad___redArg(v___x_2023_);
v_toApplicative_2025_ = lean_ctor_get(v___x_2024_, 0);
v_isSharedCheck_2066_ = !lean_is_exclusive(v___x_2024_);
if (v_isSharedCheck_2066_ == 0)
{
lean_object* v_unused_2067_; 
v_unused_2067_ = lean_ctor_get(v___x_2024_, 1);
lean_dec(v_unused_2067_);
v___x_2027_ = v___x_2024_;
v_isShared_2028_ = v_isSharedCheck_2066_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_toApplicative_2025_);
lean_dec(v___x_2024_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2066_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
lean_object* v_toFunctor_2029_; lean_object* v_toSeq_2030_; lean_object* v_toSeqLeft_2031_; lean_object* v_toSeqRight_2032_; lean_object* v___x_2034_; uint8_t v_isShared_2035_; uint8_t v_isSharedCheck_2064_; 
v_toFunctor_2029_ = lean_ctor_get(v_toApplicative_2025_, 0);
v_toSeq_2030_ = lean_ctor_get(v_toApplicative_2025_, 2);
v_toSeqLeft_2031_ = lean_ctor_get(v_toApplicative_2025_, 3);
v_toSeqRight_2032_ = lean_ctor_get(v_toApplicative_2025_, 4);
v_isSharedCheck_2064_ = !lean_is_exclusive(v_toApplicative_2025_);
if (v_isSharedCheck_2064_ == 0)
{
lean_object* v_unused_2065_; 
v_unused_2065_ = lean_ctor_get(v_toApplicative_2025_, 1);
lean_dec(v_unused_2065_);
v___x_2034_ = v_toApplicative_2025_;
v_isShared_2035_ = v_isSharedCheck_2064_;
goto v_resetjp_2033_;
}
else
{
lean_inc(v_toSeqRight_2032_);
lean_inc(v_toSeqLeft_2031_);
lean_inc(v_toSeq_2030_);
lean_inc(v_toFunctor_2029_);
lean_dec(v_toApplicative_2025_);
v___x_2034_ = lean_box(0);
v_isShared_2035_ = v_isSharedCheck_2064_;
goto v_resetjp_2033_;
}
v_resetjp_2033_:
{
lean_object* v___f_2036_; lean_object* v___f_2037_; lean_object* v___x_2038_; lean_object* v___f_2039_; lean_object* v___f_2040_; lean_object* v___x_2041_; lean_object* v___f_2042_; lean_object* v___f_2043_; lean_object* v___f_2044_; lean_object* v___f_2045_; lean_object* v___f_2046_; lean_object* v___x_2047_; lean_object* v___f_2048_; lean_object* v___f_2049_; lean_object* v___f_2050_; lean_object* v___x_2052_; 
v___f_2036_ = lean_alloc_closure((void*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0___boxed), 2, 0);
v___f_2037_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2037_, 0, v___f_2036_);
v___x_2038_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__3));
v___f_2039_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2039_, 0, v___f_2037_);
lean_closure_set(v___f_2039_, 1, v___x_2038_);
v___f_2040_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__4));
v___x_2041_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__5));
v___f_2042_ = lean_alloc_closure((void*)(l_instHashableProd___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2042_, 0, v___f_2040_);
lean_closure_set(v___f_2042_, 1, v___x_2041_);
v___f_2043_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__6));
v___f_2044_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__7));
lean_inc_ref(v_toFunctor_2029_);
v___f_2045_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2045_, 0, v_toFunctor_2029_);
v___f_2046_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2046_, 0, v_toFunctor_2029_);
v___x_2047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2047_, 0, v___f_2045_);
lean_ctor_set(v___x_2047_, 1, v___f_2046_);
v___f_2048_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2048_, 0, v_toSeqRight_2032_);
v___f_2049_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2049_, 0, v_toSeqLeft_2031_);
v___f_2050_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2050_, 0, v_toSeq_2030_);
if (v_isShared_2035_ == 0)
{
lean_ctor_set(v___x_2034_, 4, v___f_2048_);
lean_ctor_set(v___x_2034_, 3, v___f_2049_);
lean_ctor_set(v___x_2034_, 2, v___f_2050_);
lean_ctor_set(v___x_2034_, 1, v___f_2043_);
lean_ctor_set(v___x_2034_, 0, v___x_2047_);
v___x_2052_ = v___x_2034_;
goto v_reusejp_2051_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v___x_2047_);
lean_ctor_set(v_reuseFailAlloc_2063_, 1, v___f_2043_);
lean_ctor_set(v_reuseFailAlloc_2063_, 2, v___f_2050_);
lean_ctor_set(v_reuseFailAlloc_2063_, 3, v___f_2049_);
lean_ctor_set(v_reuseFailAlloc_2063_, 4, v___f_2048_);
v___x_2052_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2051_;
}
v_reusejp_2051_:
{
lean_object* v___x_2054_; 
if (v_isShared_2028_ == 0)
{
lean_ctor_set(v___x_2027_, 1, v___f_2044_);
lean_ctor_set(v___x_2027_, 0, v___x_2052_);
v___x_2054_ = v___x_2027_;
goto v_reusejp_2053_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v___x_2052_);
lean_ctor_set(v_reuseFailAlloc_2062_, 1, v___f_2044_);
v___x_2054_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2053_;
}
v_reusejp_2053_:
{
lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___f_2059_; lean_object* v___x_34642__overap_2060_; lean_object* v___x_2061_; 
v___x_2055_ = l_StateRefT_x27_instMonad___redArg(v___x_2054_);
v___x_2056_ = l_Lean_MonadCacheT_instMonad___redArg(v___x_1998_, v___f_2039_, v___f_2042_, v___x_2055_);
v___x_2057_ = l_Lean_instInhabitedExpr;
v___x_2058_ = l_instInhabitedOfMonad___redArg(v___x_2056_, v___x_2057_);
v___f_2059_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2059_, 0, v___x_2058_);
v___x_34642__overap_2060_ = lean_panic_fn_borrowed(v___f_2059_, v_msg_1989_);
lean_dec_ref(v___f_2059_);
lean_inc(v___y_1996_);
lean_inc_ref(v___y_1995_);
lean_inc(v___y_1994_);
lean_inc_ref(v___y_1993_);
lean_inc(v___y_1992_);
lean_inc(v___y_1991_);
lean_inc_ref(v___y_1990_);
v___x_2061_ = lean_apply_8(v___x_34642__overap_2060_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, lean_box(0));
return v___x_2061_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___boxed(lean_object* v_msg_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_){
_start:
{
lean_object* v_res_2083_; 
v_res_2083_ = l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(v_msg_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_);
lean_dec(v___y_2081_);
lean_dec_ref(v___y_2080_);
lean_dec(v___y_2079_);
lean_dec_ref(v___y_2078_);
lean_dec(v___y_2077_);
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
return v_res_2083_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0(lean_object* v_binderType_2084_, lean_object* v_binderName_2085_, uint8_t v_binderInfo_2086_, lean_object* v_body_2087_, lean_object* v_e_2088_, lean_object* v_t_2089_, lean_object* v_b_2090_){
_start:
{
size_t v___x_2091_; size_t v___x_2092_; uint8_t v___x_2093_; 
v___x_2091_ = lean_ptr_addr(v_binderType_2084_);
v___x_2092_ = lean_ptr_addr(v_t_2089_);
v___x_2093_ = lean_usize_dec_eq(v___x_2091_, v___x_2092_);
if (v___x_2093_ == 0)
{
lean_object* v___x_2094_; 
v___x_2094_ = l_Lean_Expr_lam___override(v_binderName_2085_, v_t_2089_, v_b_2090_, v_binderInfo_2086_);
return v___x_2094_;
}
else
{
size_t v___x_2095_; size_t v___x_2096_; uint8_t v___x_2097_; 
v___x_2095_ = lean_ptr_addr(v_body_2087_);
v___x_2096_ = lean_ptr_addr(v_b_2090_);
v___x_2097_ = lean_usize_dec_eq(v___x_2095_, v___x_2096_);
if (v___x_2097_ == 0)
{
lean_object* v___x_2098_; 
v___x_2098_ = l_Lean_Expr_lam___override(v_binderName_2085_, v_t_2089_, v_b_2090_, v_binderInfo_2086_);
return v___x_2098_;
}
else
{
uint8_t v___x_2099_; 
v___x_2099_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2086_, v_binderInfo_2086_);
if (v___x_2099_ == 0)
{
lean_object* v___x_2100_; 
v___x_2100_ = l_Lean_Expr_lam___override(v_binderName_2085_, v_t_2089_, v_b_2090_, v_binderInfo_2086_);
return v___x_2100_;
}
else
{
lean_dec_ref(v_b_2090_);
lean_dec_ref(v_t_2089_);
lean_dec(v_binderName_2085_);
lean_inc_ref(v_e_2088_);
return v_e_2088_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0___boxed(lean_object* v_binderType_2101_, lean_object* v_binderName_2102_, lean_object* v_binderInfo_2103_, lean_object* v_body_2104_, lean_object* v_e_2105_, lean_object* v_t_2106_, lean_object* v_b_2107_){
_start:
{
uint8_t v_binderInfo_37596__boxed_2108_; lean_object* v_res_2109_; 
v_binderInfo_37596__boxed_2108_ = lean_unbox(v_binderInfo_2103_);
v_res_2109_ = l_Lean_Meta_ExtractLets_extractCore___lam__0(v_binderType_2101_, v_binderName_2102_, v_binderInfo_37596__boxed_2108_, v_body_2104_, v_e_2105_, v_t_2106_, v_b_2107_);
lean_dec_ref(v_e_2105_);
lean_dec_ref(v_body_2104_);
lean_dec_ref(v_binderType_2101_);
return v_res_2109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1(lean_object* v_binderType_2110_, lean_object* v_binderName_2111_, uint8_t v_binderInfo_2112_, lean_object* v_body_2113_, lean_object* v_e_2114_, lean_object* v_t_2115_, lean_object* v_b_2116_){
_start:
{
size_t v___x_2117_; size_t v___x_2118_; uint8_t v___x_2119_; 
v___x_2117_ = lean_ptr_addr(v_binderType_2110_);
v___x_2118_ = lean_ptr_addr(v_t_2115_);
v___x_2119_ = lean_usize_dec_eq(v___x_2117_, v___x_2118_);
if (v___x_2119_ == 0)
{
lean_object* v___x_2120_; 
v___x_2120_ = l_Lean_Expr_forallE___override(v_binderName_2111_, v_t_2115_, v_b_2116_, v_binderInfo_2112_);
return v___x_2120_;
}
else
{
size_t v___x_2121_; size_t v___x_2122_; uint8_t v___x_2123_; 
v___x_2121_ = lean_ptr_addr(v_body_2113_);
v___x_2122_ = lean_ptr_addr(v_b_2116_);
v___x_2123_ = lean_usize_dec_eq(v___x_2121_, v___x_2122_);
if (v___x_2123_ == 0)
{
lean_object* v___x_2124_; 
v___x_2124_ = l_Lean_Expr_forallE___override(v_binderName_2111_, v_t_2115_, v_b_2116_, v_binderInfo_2112_);
return v___x_2124_;
}
else
{
uint8_t v___x_2125_; 
v___x_2125_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2112_, v_binderInfo_2112_);
if (v___x_2125_ == 0)
{
lean_object* v___x_2126_; 
v___x_2126_ = l_Lean_Expr_forallE___override(v_binderName_2111_, v_t_2115_, v_b_2116_, v_binderInfo_2112_);
return v___x_2126_;
}
else
{
lean_dec_ref(v_b_2116_);
lean_dec_ref(v_t_2115_);
lean_dec(v_binderName_2111_);
lean_inc_ref(v_e_2114_);
return v_e_2114_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1___boxed(lean_object* v_binderType_2127_, lean_object* v_binderName_2128_, lean_object* v_binderInfo_2129_, lean_object* v_body_2130_, lean_object* v_e_2131_, lean_object* v_t_2132_, lean_object* v_b_2133_){
_start:
{
uint8_t v_binderInfo_37628__boxed_2134_; lean_object* v_res_2135_; 
v_binderInfo_37628__boxed_2134_ = lean_unbox(v_binderInfo_2129_);
v_res_2135_ = l_Lean_Meta_ExtractLets_extractCore___lam__1(v_binderType_2127_, v_binderName_2128_, v_binderInfo_37628__boxed_2134_, v_body_2130_, v_e_2131_, v_t_2132_, v_b_2133_);
lean_dec_ref(v_e_2131_);
lean_dec_ref(v_body_2130_);
lean_dec_ref(v_binderType_2127_);
return v_res_2135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(lean_object* v_name_2136_, lean_object* v_type_2137_, lean_object* v_val_2138_, lean_object* v_k_2139_, uint8_t v_nondep_2140_, uint8_t v_kind_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_){
_start:
{
lean_object* v___f_2150_; lean_object* v___x_2151_; 
lean_inc(v___y_2144_);
lean_inc(v___y_2143_);
lean_inc_ref(v___y_2142_);
v___f_2150_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_2150_, 0, v_k_2139_);
lean_closure_set(v___f_2150_, 1, v___y_2142_);
lean_closure_set(v___f_2150_, 2, v___y_2143_);
lean_closure_set(v___f_2150_, 3, v___y_2144_);
v___x_2151_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_2136_, v_type_2137_, v_val_2138_, v___f_2150_, v_nondep_2140_, v_kind_2141_, v___y_2145_, v___y_2146_, v___y_2147_, v___y_2148_);
if (lean_ptr_tag(v___x_2151_) == 0)
{
return v___x_2151_;
}
else
{
lean_object* v_a_2152_; lean_object* v___x_2154_; uint8_t v_isShared_2155_; uint8_t v_isSharedCheck_2159_; 
v_a_2152_ = lean_ctor_get(v___x_2151_, 0);
v_isSharedCheck_2159_ = !lean_is_exclusive(v___x_2151_);
if (v_isSharedCheck_2159_ == 0)
{
v___x_2154_ = v___x_2151_;
v_isShared_2155_ = v_isSharedCheck_2159_;
goto v_resetjp_2153_;
}
else
{
lean_inc(v_a_2152_);
lean_dec(v___x_2151_);
v___x_2154_ = lean_box(0);
v_isShared_2155_ = v_isSharedCheck_2159_;
goto v_resetjp_2153_;
}
v_resetjp_2153_:
{
lean_object* v___x_2157_; 
if (v_isShared_2155_ == 0)
{
v___x_2157_ = v___x_2154_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v_a_2152_);
v___x_2157_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
return v___x_2157_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg___boxed(lean_object* v_name_2160_, lean_object* v_type_2161_, lean_object* v_val_2162_, lean_object* v_k_2163_, lean_object* v_nondep_2164_, lean_object* v_kind_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_){
_start:
{
uint8_t v_nondep_boxed_2174_; uint8_t v_kind_boxed_2175_; lean_object* v_res_2176_; 
v_nondep_boxed_2174_ = lean_unbox(v_nondep_2164_);
v_kind_boxed_2175_ = lean_unbox(v_kind_2165_);
v_res_2176_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v_name_2160_, v_type_2161_, v_val_2162_, v_k_2163_, v_nondep_boxed_2174_, v_kind_boxed_2175_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_, v___y_2170_, v___y_2171_, v___y_2172_);
lean_dec(v___y_2172_);
lean_dec_ref(v___y_2171_);
lean_dec(v___y_2170_);
lean_dec_ref(v___y_2169_);
lean_dec(v___y_2168_);
lean_dec(v___y_2167_);
lean_dec_ref(v___y_2166_);
return v_res_2176_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(lean_object* v_msg_2177_){
_start:
{
lean_object* v___x_2178_; lean_object* v___x_2179_; 
v___x_2178_ = l_Lean_instInhabitedExpr;
v___x_2179_ = lean_panic_fn_borrowed(v___x_2178_, v_msg_2177_);
return v___x_2179_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(lean_object* v_a_2180_, lean_object* v_x_2181_){
_start:
{
if (!lean_is_scalar(v_x_2181_))
{
lean_object* v_key_2183_; lean_object* v_value_2184_; lean_object* v_tail_2185_; uint8_t v___x_2186_; 
v_key_2183_ = lean_ctor_get(v_x_2181_, 0);
v_value_2184_ = lean_ctor_get(v_x_2181_, 1);
v_tail_2185_ = lean_ctor_get(v_x_2181_, 2);
v___x_2186_ = l_Lean_ExprStructEq_beq(v_key_2183_, v_a_2180_);
if (v___x_2186_ == 0)
{
v_x_2181_ = v_tail_2185_;
goto _start;
}
else
{
lean_object* v___x_2188_; 
lean_inc(v_value_2184_);
v___x_2188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2188_, 0, v_value_2184_);
return v___x_2188_;
}
}
else
{
lean_object* v___x_2182_; 
v___x_2182_ = lean_box(0);
return v___x_2182_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg___boxed(lean_object* v_a_2189_, lean_object* v_x_2190_){
_start:
{
lean_object* v_res_2191_; 
v_res_2191_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_2189_, v_x_2190_);
lean_dec(v_x_2190_);
lean_dec_ref(v_a_2189_);
return v_res_2191_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(lean_object* v_m_2192_, lean_object* v_a_2193_){
_start:
{
lean_object* v_buckets_2194_; lean_object* v___x_2195_; uint64_t v___x_2196_; uint64_t v___x_2197_; uint64_t v___x_2198_; uint64_t v_fold_2199_; uint64_t v___x_2200_; uint64_t v___x_2201_; uint64_t v___x_2202_; size_t v___x_2203_; size_t v___x_2204_; size_t v___x_2205_; size_t v___x_2206_; size_t v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; 
v_buckets_2194_ = lean_ctor_get(v_m_2192_, 1);
v___x_2195_ = lean_array_get_size(v_buckets_2194_);
v___x_2196_ = l_Lean_ExprStructEq_hash(v_a_2193_);
v___x_2197_ = 32ULL;
v___x_2198_ = lean_uint64_shift_right(v___x_2196_, v___x_2197_);
v_fold_2199_ = lean_uint64_xor(v___x_2196_, v___x_2198_);
v___x_2200_ = 16ULL;
v___x_2201_ = lean_uint64_shift_right(v_fold_2199_, v___x_2200_);
v___x_2202_ = lean_uint64_xor(v_fold_2199_, v___x_2201_);
v___x_2203_ = lean_uint64_to_usize(v___x_2202_);
v___x_2204_ = lean_usize_of_nat(v___x_2195_);
v___x_2205_ = ((size_t)1ULL);
v___x_2206_ = lean_usize_sub(v___x_2204_, v___x_2205_);
v___x_2207_ = lean_usize_land(v___x_2203_, v___x_2206_);
v___x_2208_ = lean_array_uget_borrowed(v_buckets_2194_, v___x_2207_);
v___x_2209_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_2193_, v___x_2208_);
return v___x_2209_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg___boxed(lean_object* v_m_2210_, lean_object* v_a_2211_){
_start:
{
lean_object* v_res_2212_; 
v_res_2212_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_m_2210_, v_a_2211_);
lean_dec_ref(v_a_2211_);
lean_dec_ref(v_m_2210_);
return v_res_2212_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(lean_object* v_a_2213_, lean_object* v_x_2214_){
_start:
{
if (!lean_is_scalar(v_x_2214_))
{
lean_object* v_key_2216_; lean_object* v_tail_2217_; lean_object* v_fst_2218_; lean_object* v_snd_2219_; lean_object* v_fst_2220_; lean_object* v_snd_2221_; uint8_t v___x_2225_; 
v_key_2216_ = lean_ctor_get(v_x_2214_, 0);
v_tail_2217_ = lean_ctor_get(v_x_2214_, 2);
v_fst_2218_ = lean_ctor_get(v_key_2216_, 0);
v_snd_2219_ = lean_ctor_get(v_key_2216_, 1);
v_fst_2220_ = lean_ctor_get(v_a_2213_, 0);
v_snd_2221_ = lean_ctor_get(v_a_2213_, 1);
v___x_2225_ = lean_unbox(v_fst_2220_);
if (v___x_2225_ == 0)
{
uint8_t v___x_2226_; 
v___x_2226_ = lean_unbox(v_fst_2218_);
if (v___x_2226_ == 0)
{
goto v___jp_2222_;
}
else
{
v_x_2214_ = v_tail_2217_;
goto _start;
}
}
else
{
uint8_t v___x_2228_; 
v___x_2228_ = lean_unbox(v_fst_2218_);
if (v___x_2228_ == 0)
{
v_x_2214_ = v_tail_2217_;
goto _start;
}
else
{
goto v___jp_2222_;
}
}
v___jp_2222_:
{
uint8_t v___x_2223_; 
v___x_2223_ = l_Lean_ExprStructEq_beq(v_snd_2219_, v_snd_2221_);
if (v___x_2223_ == 0)
{
v_x_2214_ = v_tail_2217_;
goto _start;
}
else
{
return v___x_2223_;
}
}
}
else
{
uint8_t v___x_2215_; 
v___x_2215_ = 0;
return v___x_2215_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg___boxed(lean_object* v_a_2230_, lean_object* v_x_2231_){
_start:
{
uint8_t v_res_2232_; lean_object* v_r_2233_; 
v_res_2232_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_2230_, v_x_2231_);
lean_dec(v_x_2231_);
lean_dec_ref(v_a_2230_);
v_r_2233_ = lean_box(v_res_2232_);
return v_r_2233_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(lean_object* v_a_2234_, lean_object* v_b_2235_, lean_object* v_x_2236_){
_start:
{
if (!lean_is_scalar(v_x_2236_))
{
lean_object* v_key_2237_; lean_object* v_value_2238_; lean_object* v_tail_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2258_; 
v_key_2237_ = lean_ctor_get(v_x_2236_, 0);
v_value_2238_ = lean_ctor_get(v_x_2236_, 1);
v_tail_2239_ = lean_ctor_get(v_x_2236_, 2);
v_isSharedCheck_2258_ = !lean_is_exclusive(v_x_2236_);
if (v_isSharedCheck_2258_ == 0)
{
v___x_2241_ = v_x_2236_;
v_isShared_2242_ = v_isSharedCheck_2258_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_tail_2239_);
lean_inc(v_value_2238_);
lean_inc(v_key_2237_);
lean_dec(v_x_2236_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2258_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v_fst_2248_; lean_object* v_snd_2249_; lean_object* v_fst_2250_; lean_object* v_snd_2251_; uint8_t v___x_2255_; 
v_fst_2248_ = lean_ctor_get(v_key_2237_, 0);
v_snd_2249_ = lean_ctor_get(v_key_2237_, 1);
v_fst_2250_ = lean_ctor_get(v_a_2234_, 0);
v_snd_2251_ = lean_ctor_get(v_a_2234_, 1);
v___x_2255_ = lean_unbox(v_fst_2250_);
if (v___x_2255_ == 0)
{
uint8_t v___x_2256_; 
v___x_2256_ = lean_unbox(v_fst_2248_);
if (v___x_2256_ == 0)
{
goto v___jp_2252_;
}
else
{
goto v___jp_2243_;
}
}
else
{
uint8_t v___x_2257_; 
v___x_2257_ = lean_unbox(v_fst_2248_);
if (v___x_2257_ == 0)
{
goto v___jp_2243_;
}
else
{
goto v___jp_2252_;
}
}
v___jp_2243_:
{
lean_object* v___x_2244_; lean_object* v___x_2246_; 
v___x_2244_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_2234_, v_b_2235_, v_tail_2239_);
if (v_isShared_2242_ == 0)
{
lean_ctor_set(v___x_2241_, 2, v___x_2244_);
v___x_2246_ = v___x_2241_;
goto v_reusejp_2245_;
}
else
{
lean_object* v_reuseFailAlloc_2247_; 
v_reuseFailAlloc_2247_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2247_, 0, v_key_2237_);
lean_ctor_set(v_reuseFailAlloc_2247_, 1, v_value_2238_);
lean_ctor_set(v_reuseFailAlloc_2247_, 2, v___x_2244_);
v___x_2246_ = v_reuseFailAlloc_2247_;
goto v_reusejp_2245_;
}
v_reusejp_2245_:
{
return v___x_2246_;
}
}
v___jp_2252_:
{
uint8_t v___x_2253_; 
v___x_2253_ = l_Lean_ExprStructEq_beq(v_snd_2249_, v_snd_2251_);
if (v___x_2253_ == 0)
{
goto v___jp_2243_;
}
else
{
lean_object* v___x_2254_; 
lean_del_object(v___x_2241_);
lean_dec(v_value_2238_);
lean_dec(v_key_2237_);
v___x_2254_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2254_, 0, v_a_2234_);
lean_ctor_set(v___x_2254_, 1, v_b_2235_);
lean_ctor_set(v___x_2254_, 2, v_tail_2239_);
return v___x_2254_;
}
}
}
}
else
{
lean_dec(v_b_2235_);
lean_dec_ref(v_a_2234_);
return v_x_2236_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(lean_object* v_x_2259_, lean_object* v_x_2260_){
_start:
{
if (!lean_is_scalar(v_x_2260_))
{
lean_object* v_key_2261_; lean_object* v_value_2262_; lean_object* v_tail_2263_; lean_object* v___x_2265_; uint8_t v_isShared_2266_; uint8_t v_isSharedCheck_2294_; 
v_key_2261_ = lean_ctor_get(v_x_2260_, 0);
v_value_2262_ = lean_ctor_get(v_x_2260_, 1);
v_tail_2263_ = lean_ctor_get(v_x_2260_, 2);
v_isSharedCheck_2294_ = !lean_is_exclusive(v_x_2260_);
if (v_isSharedCheck_2294_ == 0)
{
v___x_2265_ = v_x_2260_;
v_isShared_2266_ = v_isSharedCheck_2294_;
goto v_resetjp_2264_;
}
else
{
lean_inc(v_tail_2263_);
lean_inc(v_value_2262_);
lean_inc(v_key_2261_);
lean_dec(v_x_2260_);
v___x_2265_ = lean_box(0);
v_isShared_2266_ = v_isSharedCheck_2294_;
goto v_resetjp_2264_;
}
v_resetjp_2264_:
{
lean_object* v_fst_2267_; lean_object* v_snd_2268_; lean_object* v___x_2269_; uint64_t v___y_2271_; uint8_t v___x_2291_; 
v_fst_2267_ = lean_ctor_get(v_key_2261_, 0);
v_snd_2268_ = lean_ctor_get(v_key_2261_, 1);
v___x_2269_ = lean_array_get_size(v_x_2259_);
v___x_2291_ = lean_unbox(v_fst_2267_);
if (v___x_2291_ == 0)
{
uint64_t v___x_2292_; 
v___x_2292_ = 13ULL;
v___y_2271_ = v___x_2292_;
goto v___jp_2270_;
}
else
{
uint64_t v___x_2293_; 
v___x_2293_ = 11ULL;
v___y_2271_ = v___x_2293_;
goto v___jp_2270_;
}
v___jp_2270_:
{
uint64_t v___x_2272_; uint64_t v___x_2273_; uint64_t v___x_2274_; uint64_t v___x_2275_; uint64_t v_fold_2276_; uint64_t v___x_2277_; uint64_t v___x_2278_; uint64_t v___x_2279_; size_t v___x_2280_; size_t v___x_2281_; size_t v___x_2282_; size_t v___x_2283_; size_t v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2287_; 
v___x_2272_ = l_Lean_ExprStructEq_hash(v_snd_2268_);
v___x_2273_ = lean_uint64_mix_hash(v___y_2271_, v___x_2272_);
v___x_2274_ = 32ULL;
v___x_2275_ = lean_uint64_shift_right(v___x_2273_, v___x_2274_);
v_fold_2276_ = lean_uint64_xor(v___x_2273_, v___x_2275_);
v___x_2277_ = 16ULL;
v___x_2278_ = lean_uint64_shift_right(v_fold_2276_, v___x_2277_);
v___x_2279_ = lean_uint64_xor(v_fold_2276_, v___x_2278_);
v___x_2280_ = lean_uint64_to_usize(v___x_2279_);
v___x_2281_ = lean_usize_of_nat(v___x_2269_);
v___x_2282_ = ((size_t)1ULL);
v___x_2283_ = lean_usize_sub(v___x_2281_, v___x_2282_);
v___x_2284_ = lean_usize_land(v___x_2280_, v___x_2283_);
v___x_2285_ = lean_array_uget_borrowed(v_x_2259_, v___x_2284_);
lean_inc(v___x_2285_);
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 2, v___x_2285_);
v___x_2287_ = v___x_2265_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v_key_2261_);
lean_ctor_set(v_reuseFailAlloc_2290_, 1, v_value_2262_);
lean_ctor_set(v_reuseFailAlloc_2290_, 2, v___x_2285_);
v___x_2287_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
lean_object* v___x_2288_; 
v___x_2288_ = lean_array_uset(v_x_2259_, v___x_2284_, v___x_2287_);
v_x_2259_ = v___x_2288_;
v_x_2260_ = v_tail_2263_;
goto _start;
}
}
}
}
else
{
return v_x_2259_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(lean_object* v_i_2295_, lean_object* v_source_2296_, lean_object* v_target_2297_){
_start:
{
lean_object* v___x_2298_; uint8_t v___x_2299_; 
v___x_2298_ = lean_array_get_size(v_source_2296_);
v___x_2299_ = lean_nat_dec_lt(v_i_2295_, v___x_2298_);
if (v___x_2299_ == 0)
{
lean_dec_ref(v_source_2296_);
lean_dec(v_i_2295_);
return v_target_2297_;
}
else
{
lean_object* v_xs_2300_; lean_object* v_es_2301_; lean_object* v___x_2302_; lean_object* v_source_2303_; lean_object* v_target_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; 
v_xs_2300_ = lean_ensure_exclusive_array(v_source_2296_);
v_es_2301_ = lean_array_fget_borrowed(v_xs_2300_, v_i_2295_);
v___x_2302_ = lean_box(0);
v_source_2303_ = lean_array_fset_exclusive_no_dec(v_xs_2300_, v_i_2295_, v___x_2302_);
v_target_2304_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(v_target_2297_, v_es_2301_);
v___x_2305_ = lean_unsigned_to_nat(1u);
v___x_2306_ = lean_nat_add(v_i_2295_, v___x_2305_);
lean_dec(v_i_2295_);
v_i_2295_ = v___x_2306_;
v_source_2296_ = v_source_2303_;
v_target_2297_ = v_target_2304_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(lean_object* v_data_2308_){
_start:
{
lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v_nbuckets_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; 
v___x_2309_ = lean_array_get_size(v_data_2308_);
v___x_2310_ = lean_unsigned_to_nat(2u);
v_nbuckets_2311_ = lean_nat_mul(v___x_2309_, v___x_2310_);
v___x_2312_ = lean_unsigned_to_nat(0u);
v___x_2313_ = lean_box(0);
v___x_2314_ = lean_mk_array(v_nbuckets_2311_, v___x_2313_);
v___x_2315_ = lean_array_propagate_mark(v_data_2308_, v___x_2314_);
v___x_2316_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(v___x_2312_, v_data_2308_, v___x_2315_);
return v___x_2316_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(lean_object* v_m_2317_, lean_object* v_a_2318_, lean_object* v_b_2319_){
_start:
{
lean_object* v_size_2320_; lean_object* v_buckets_2321_; lean_object* v___x_2323_; uint8_t v_isShared_2324_; uint8_t v_isSharedCheck_2372_; 
v_size_2320_ = lean_ctor_get(v_m_2317_, 0);
v_buckets_2321_ = lean_ctor_get(v_m_2317_, 1);
v_isSharedCheck_2372_ = !lean_is_exclusive(v_m_2317_);
if (v_isSharedCheck_2372_ == 0)
{
v___x_2323_ = v_m_2317_;
v_isShared_2324_ = v_isSharedCheck_2372_;
goto v_resetjp_2322_;
}
else
{
lean_inc(v_buckets_2321_);
lean_inc(v_size_2320_);
lean_dec(v_m_2317_);
v___x_2323_ = lean_box(0);
v_isShared_2324_ = v_isSharedCheck_2372_;
goto v_resetjp_2322_;
}
v_resetjp_2322_:
{
lean_object* v_fst_2325_; lean_object* v_snd_2326_; lean_object* v___x_2327_; uint64_t v___y_2329_; uint8_t v___x_2369_; 
v_fst_2325_ = lean_ctor_get(v_a_2318_, 0);
v_snd_2326_ = lean_ctor_get(v_a_2318_, 1);
v___x_2327_ = lean_array_get_size(v_buckets_2321_);
v___x_2369_ = lean_unbox(v_fst_2325_);
if (v___x_2369_ == 0)
{
uint64_t v___x_2370_; 
v___x_2370_ = 13ULL;
v___y_2329_ = v___x_2370_;
goto v___jp_2328_;
}
else
{
uint64_t v___x_2371_; 
v___x_2371_ = 11ULL;
v___y_2329_ = v___x_2371_;
goto v___jp_2328_;
}
v___jp_2328_:
{
uint64_t v___x_2330_; uint64_t v___x_2331_; uint64_t v___x_2332_; uint64_t v___x_2333_; uint64_t v_fold_2334_; uint64_t v___x_2335_; uint64_t v___x_2336_; uint64_t v___x_2337_; size_t v___x_2338_; size_t v___x_2339_; size_t v___x_2340_; size_t v___x_2341_; size_t v___x_2342_; lean_object* v_bkt_2343_; uint8_t v___x_2344_; 
v___x_2330_ = l_Lean_ExprStructEq_hash(v_snd_2326_);
v___x_2331_ = lean_uint64_mix_hash(v___y_2329_, v___x_2330_);
v___x_2332_ = 32ULL;
v___x_2333_ = lean_uint64_shift_right(v___x_2331_, v___x_2332_);
v_fold_2334_ = lean_uint64_xor(v___x_2331_, v___x_2333_);
v___x_2335_ = 16ULL;
v___x_2336_ = lean_uint64_shift_right(v_fold_2334_, v___x_2335_);
v___x_2337_ = lean_uint64_xor(v_fold_2334_, v___x_2336_);
v___x_2338_ = lean_uint64_to_usize(v___x_2337_);
v___x_2339_ = lean_usize_of_nat(v___x_2327_);
v___x_2340_ = ((size_t)1ULL);
v___x_2341_ = lean_usize_sub(v___x_2339_, v___x_2340_);
v___x_2342_ = lean_usize_land(v___x_2338_, v___x_2341_);
v_bkt_2343_ = lean_array_uget_borrowed(v_buckets_2321_, v___x_2342_);
v___x_2344_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_2318_, v_bkt_2343_);
if (v___x_2344_ == 0)
{
lean_object* v___x_2345_; lean_object* v_size_x27_2346_; lean_object* v___x_2347_; lean_object* v_buckets_x27_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; uint8_t v___x_2354_; 
v___x_2345_ = lean_unsigned_to_nat(1u);
v_size_x27_2346_ = lean_nat_add(v_size_2320_, v___x_2345_);
lean_dec(v_size_2320_);
lean_inc(v_bkt_2343_);
v___x_2347_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2347_, 0, v_a_2318_);
lean_ctor_set(v___x_2347_, 1, v_b_2319_);
lean_ctor_set(v___x_2347_, 2, v_bkt_2343_);
v_buckets_x27_2348_ = lean_array_uset(v_buckets_2321_, v___x_2342_, v___x_2347_);
v___x_2349_ = lean_unsigned_to_nat(4u);
v___x_2350_ = lean_nat_mul(v_size_x27_2346_, v___x_2349_);
v___x_2351_ = lean_unsigned_to_nat(3u);
v___x_2352_ = lean_nat_div(v___x_2350_, v___x_2351_);
lean_dec(v___x_2350_);
v___x_2353_ = lean_array_get_size(v_buckets_x27_2348_);
v___x_2354_ = lean_nat_dec_le(v___x_2352_, v___x_2353_);
lean_dec(v___x_2352_);
if (v___x_2354_ == 0)
{
lean_object* v_val_2355_; lean_object* v___x_2357_; 
v_val_2355_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(v_buckets_x27_2348_);
if (v_isShared_2324_ == 0)
{
lean_ctor_set(v___x_2323_, 1, v_val_2355_);
lean_ctor_set(v___x_2323_, 0, v_size_x27_2346_);
v___x_2357_ = v___x_2323_;
goto v_reusejp_2356_;
}
else
{
lean_object* v_reuseFailAlloc_2358_; 
v_reuseFailAlloc_2358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2358_, 0, v_size_x27_2346_);
lean_ctor_set(v_reuseFailAlloc_2358_, 1, v_val_2355_);
v___x_2357_ = v_reuseFailAlloc_2358_;
goto v_reusejp_2356_;
}
v_reusejp_2356_:
{
return v___x_2357_;
}
}
else
{
lean_object* v___x_2360_; 
if (v_isShared_2324_ == 0)
{
lean_ctor_set(v___x_2323_, 1, v_buckets_x27_2348_);
lean_ctor_set(v___x_2323_, 0, v_size_x27_2346_);
v___x_2360_ = v___x_2323_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2361_; 
v_reuseFailAlloc_2361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2361_, 0, v_size_x27_2346_);
lean_ctor_set(v_reuseFailAlloc_2361_, 1, v_buckets_x27_2348_);
v___x_2360_ = v_reuseFailAlloc_2361_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
return v___x_2360_;
}
}
}
else
{
lean_object* v___x_2362_; lean_object* v_buckets_x27_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2367_; 
lean_inc(v_bkt_2343_);
v___x_2362_ = lean_box(0);
v_buckets_x27_2363_ = lean_array_uset(v_buckets_2321_, v___x_2342_, v___x_2362_);
v___x_2364_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_2318_, v_b_2319_, v_bkt_2343_);
v___x_2365_ = lean_array_uset(v_buckets_x27_2363_, v___x_2342_, v___x_2364_);
if (v_isShared_2324_ == 0)
{
lean_ctor_set(v___x_2323_, 1, v___x_2365_);
v___x_2367_ = v___x_2323_;
goto v_reusejp_2366_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v_size_2320_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v___x_2365_);
v___x_2367_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2366_;
}
v_reusejp_2366_:
{
return v___x_2367_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(lean_object* v_a_2373_, lean_object* v_x_2374_){
_start:
{
if (!lean_is_scalar(v_x_2374_))
{
lean_object* v_key_2376_; lean_object* v_value_2377_; lean_object* v_tail_2378_; lean_object* v_fst_2379_; lean_object* v_snd_2380_; lean_object* v_fst_2381_; lean_object* v_snd_2382_; uint8_t v___x_2387_; 
v_key_2376_ = lean_ctor_get(v_x_2374_, 0);
v_value_2377_ = lean_ctor_get(v_x_2374_, 1);
v_tail_2378_ = lean_ctor_get(v_x_2374_, 2);
v_fst_2379_ = lean_ctor_get(v_key_2376_, 0);
v_snd_2380_ = lean_ctor_get(v_key_2376_, 1);
v_fst_2381_ = lean_ctor_get(v_a_2373_, 0);
v_snd_2382_ = lean_ctor_get(v_a_2373_, 1);
v___x_2387_ = lean_unbox(v_fst_2381_);
if (v___x_2387_ == 0)
{
uint8_t v___x_2388_; 
v___x_2388_ = lean_unbox(v_fst_2379_);
if (v___x_2388_ == 0)
{
goto v___jp_2383_;
}
else
{
v_x_2374_ = v_tail_2378_;
goto _start;
}
}
else
{
uint8_t v___x_2390_; 
v___x_2390_ = lean_unbox(v_fst_2379_);
if (v___x_2390_ == 0)
{
v_x_2374_ = v_tail_2378_;
goto _start;
}
else
{
goto v___jp_2383_;
}
}
v___jp_2383_:
{
uint8_t v___x_2384_; 
v___x_2384_ = l_Lean_ExprStructEq_beq(v_snd_2380_, v_snd_2382_);
if (v___x_2384_ == 0)
{
v_x_2374_ = v_tail_2378_;
goto _start;
}
else
{
lean_object* v___x_2386_; 
lean_inc(v_value_2377_);
v___x_2386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2386_, 0, v_value_2377_);
return v___x_2386_;
}
}
}
else
{
lean_object* v___x_2375_; 
v___x_2375_ = lean_box(0);
return v___x_2375_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg___boxed(lean_object* v_a_2392_, lean_object* v_x_2393_){
_start:
{
lean_object* v_res_2394_; 
v_res_2394_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_2392_, v_x_2393_);
lean_dec(v_x_2393_);
lean_dec_ref(v_a_2392_);
return v_res_2394_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(lean_object* v_m_2395_, lean_object* v_a_2396_){
_start:
{
lean_object* v_buckets_2397_; lean_object* v_fst_2398_; lean_object* v_snd_2399_; lean_object* v___x_2400_; uint64_t v___y_2402_; uint8_t v___x_2418_; 
v_buckets_2397_ = lean_ctor_get(v_m_2395_, 1);
v_fst_2398_ = lean_ctor_get(v_a_2396_, 0);
v_snd_2399_ = lean_ctor_get(v_a_2396_, 1);
v___x_2400_ = lean_array_get_size(v_buckets_2397_);
v___x_2418_ = lean_unbox(v_fst_2398_);
if (v___x_2418_ == 0)
{
uint64_t v___x_2419_; 
v___x_2419_ = 13ULL;
v___y_2402_ = v___x_2419_;
goto v___jp_2401_;
}
else
{
uint64_t v___x_2420_; 
v___x_2420_ = 11ULL;
v___y_2402_ = v___x_2420_;
goto v___jp_2401_;
}
v___jp_2401_:
{
uint64_t v___x_2403_; uint64_t v___x_2404_; uint64_t v___x_2405_; uint64_t v___x_2406_; uint64_t v_fold_2407_; uint64_t v___x_2408_; uint64_t v___x_2409_; uint64_t v___x_2410_; size_t v___x_2411_; size_t v___x_2412_; size_t v___x_2413_; size_t v___x_2414_; size_t v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2403_ = l_Lean_ExprStructEq_hash(v_snd_2399_);
v___x_2404_ = lean_uint64_mix_hash(v___y_2402_, v___x_2403_);
v___x_2405_ = 32ULL;
v___x_2406_ = lean_uint64_shift_right(v___x_2404_, v___x_2405_);
v_fold_2407_ = lean_uint64_xor(v___x_2404_, v___x_2406_);
v___x_2408_ = 16ULL;
v___x_2409_ = lean_uint64_shift_right(v_fold_2407_, v___x_2408_);
v___x_2410_ = lean_uint64_xor(v_fold_2407_, v___x_2409_);
v___x_2411_ = lean_uint64_to_usize(v___x_2410_);
v___x_2412_ = lean_usize_of_nat(v___x_2400_);
v___x_2413_ = ((size_t)1ULL);
v___x_2414_ = lean_usize_sub(v___x_2412_, v___x_2413_);
v___x_2415_ = lean_usize_land(v___x_2411_, v___x_2414_);
v___x_2416_ = lean_array_uget_borrowed(v_buckets_2397_, v___x_2415_);
v___x_2417_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_2396_, v___x_2416_);
return v___x_2417_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg___boxed(lean_object* v_m_2421_, lean_object* v_a_2422_){
_start:
{
lean_object* v_res_2423_; 
v_res_2423_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v_m_2421_, v_a_2422_);
lean_dec_ref(v_a_2422_);
lean_dec_ref(v_m_2421_);
return v_res_2423_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(lean_object* v_upperBound_2424_, lean_object* v_fst_2425_, lean_object* v_fvars_2426_, lean_object* v_a_2427_, lean_object* v_b_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_){
_start:
{
lean_object* v_a_2438_; uint8_t v___x_2442_; 
v___x_2442_ = lean_nat_dec_lt(v_a_2427_, v_upperBound_2424_);
if (v___x_2442_ == 0)
{
lean_object* v___x_2443_; 
lean_dec(v_a_2427_);
lean_dec(v_fvars_2426_);
v___x_2443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2443_, 0, v_b_2428_);
return v___x_2443_;
}
else
{
lean_object* v___x_2444_; lean_object* v___x_2445_; uint8_t v_binderInfo_2446_; uint8_t v___x_2447_; 
v___x_2444_ = l_Lean_Meta_instInhabitedExprParamInfo_default;
v___x_2445_ = lean_array_get_borrowed(v___x_2444_, v_fst_2425_, v_a_2427_);
v_binderInfo_2446_ = lean_ctor_get_uint8(v___x_2445_, sizeof(void*)*2);
v___x_2447_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_2446_);
if (v___x_2447_ == 0)
{
v_a_2438_ = v_b_2428_;
goto v___jp_2437_;
}
else
{
lean_object* v___x_2448_; uint8_t v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; 
v___x_2448_ = l_Lean_instInhabitedExpr;
v___x_2449_ = 0;
v___x_2450_ = lean_array_get_borrowed(v___x_2448_, v_b_2428_, v_a_2427_);
lean_inc(v___x_2450_);
lean_inc(v_fvars_2426_);
v___x_2451_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2426_, v___x_2450_, v___x_2449_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_, v___y_2433_, v___y_2434_, v___y_2435_);
if (lean_ptr_tag(v___x_2451_) == 0)
{
lean_object* v_a_2452_; lean_object* v___x_2453_; 
v_a_2452_ = lean_ctor_get(v___x_2451_, 0);
lean_inc(v_a_2452_);
lean_dec_ref_known(v___x_2451_, 1);
v___x_2453_ = lean_array_set(v_b_2428_, v_a_2427_, v_a_2452_);
v_a_2438_ = v___x_2453_;
goto v___jp_2437_;
}
else
{
lean_object* v_a_2454_; lean_object* v___x_2456_; uint8_t v_isShared_2457_; uint8_t v_isSharedCheck_2461_; 
lean_dec_ref(v_b_2428_);
lean_dec(v_a_2427_);
lean_dec(v_fvars_2426_);
v_a_2454_ = lean_ctor_get(v___x_2451_, 0);
v_isSharedCheck_2461_ = !lean_is_exclusive(v___x_2451_);
if (v_isSharedCheck_2461_ == 0)
{
v___x_2456_ = v___x_2451_;
v_isShared_2457_ = v_isSharedCheck_2461_;
goto v_resetjp_2455_;
}
else
{
lean_inc(v_a_2454_);
lean_dec(v___x_2451_);
v___x_2456_ = lean_box(0);
v_isShared_2457_ = v_isSharedCheck_2461_;
goto v_resetjp_2455_;
}
v_resetjp_2455_:
{
lean_object* v___x_2459_; 
if (v_isShared_2457_ == 0)
{
v___x_2459_ = v___x_2456_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v_a_2454_);
v___x_2459_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
return v___x_2459_;
}
}
}
}
}
v___jp_2437_:
{
lean_object* v___x_2439_; lean_object* v___x_2440_; 
v___x_2439_ = lean_unsigned_to_nat(1u);
v___x_2440_ = lean_nat_add(v_a_2427_, v___x_2439_);
lean_dec(v_a_2427_);
v_a_2427_ = v___x_2440_;
v_b_2428_ = v_a_2438_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(lean_object* v_fvars_2462_, size_t v_sz_2463_, size_t v_i_2464_, lean_object* v_bs_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_){
_start:
{
uint8_t v___x_2474_; 
v___x_2474_ = lean_usize_dec_lt(v_i_2464_, v_sz_2463_);
if (v___x_2474_ == 0)
{
lean_object* v___x_2475_; 
lean_dec(v_fvars_2462_);
v___x_2475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2475_, 0, v_bs_2465_);
return v___x_2475_;
}
else
{
uint8_t v___x_2476_; lean_object* v_v_2477_; lean_object* v___x_2478_; lean_object* v_bs_x27_2479_; lean_object* v___x_2480_; 
v___x_2476_ = 0;
v_v_2477_ = lean_array_uget(v_bs_2465_, v_i_2464_);
v___x_2478_ = lean_unsigned_to_nat(0u);
v_bs_x27_2479_ = lean_array_uset(v_bs_2465_, v_i_2464_, v___x_2478_);
lean_inc(v_fvars_2462_);
v___x_2480_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2462_, v_v_2477_, v___x_2476_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_);
if (lean_ptr_tag(v___x_2480_) == 0)
{
lean_object* v_a_2481_; size_t v___x_2482_; size_t v___x_2483_; lean_object* v___x_2484_; 
v_a_2481_ = lean_ctor_get(v___x_2480_, 0);
lean_inc(v_a_2481_);
lean_dec_ref_known(v___x_2480_, 1);
v___x_2482_ = ((size_t)1ULL);
v___x_2483_ = lean_usize_add(v_i_2464_, v___x_2482_);
v___x_2484_ = lean_array_uset(v_bs_x27_2479_, v_i_2464_, v_a_2481_);
v_i_2464_ = v___x_2483_;
v_bs_2465_ = v___x_2484_;
goto _start;
}
else
{
lean_object* v_a_2486_; lean_object* v___x_2488_; uint8_t v_isShared_2489_; uint8_t v_isSharedCheck_2493_; 
lean_dec_ref(v_bs_x27_2479_);
lean_dec(v_fvars_2462_);
v_a_2486_ = lean_ctor_get(v___x_2480_, 0);
v_isSharedCheck_2493_ = !lean_is_exclusive(v___x_2480_);
if (v_isSharedCheck_2493_ == 0)
{
v___x_2488_ = v___x_2480_;
v_isShared_2489_ = v_isSharedCheck_2493_;
goto v_resetjp_2487_;
}
else
{
lean_inc(v_a_2486_);
lean_dec(v___x_2480_);
v___x_2488_ = lean_box(0);
v_isShared_2489_ = v_isSharedCheck_2493_;
goto v_resetjp_2487_;
}
v_resetjp_2487_:
{
lean_object* v___x_2491_; 
if (v_isShared_2489_ == 0)
{
v___x_2491_ = v___x_2488_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2492_; 
v_reuseFailAlloc_2492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2492_, 0, v_a_2486_);
v___x_2491_ = v_reuseFailAlloc_2492_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
return v___x_2491_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp(lean_object* v_fvars_2494_, lean_object* v_f_2495_, lean_object* v_args_2496_, lean_object* v_a_2497_, lean_object* v_a_2498_, lean_object* v_a_2499_, lean_object* v_a_2500_, lean_object* v_a_2501_, lean_object* v_a_2502_, lean_object* v_a_2503_){
_start:
{
uint8_t v___x_2505_; lean_object* v___x_2506_; 
v___x_2505_ = 0;
lean_inc_ref(v_f_2495_);
lean_inc(v_fvars_2494_);
v___x_2506_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2494_, v_f_2495_, v___x_2505_, v_a_2497_, v_a_2498_, v_a_2499_, v_a_2500_, v_a_2501_, v_a_2502_, v_a_2503_);
if (lean_ptr_tag(v___x_2506_) == 0)
{
uint8_t v_implicits_2507_; 
v_implicits_2507_ = lean_ctor_get_uint8(v_a_2497_, 2);
if (v_implicits_2507_ == 0)
{
lean_object* v_a_2508_; lean_object* v___x_2509_; 
v_a_2508_ = lean_ctor_get(v___x_2506_, 0);
lean_inc(v_a_2508_);
lean_dec_ref_known(v___x_2506_, 1);
v___x_2509_ = lean_infer_type(v_f_2495_, v_a_2500_, v_a_2501_, v_a_2502_, v_a_2503_);
if (lean_ptr_tag(v___x_2509_) == 0)
{
lean_object* v_a_2510_; lean_object* v___x_2511_; 
v_a_2510_ = lean_ctor_get(v___x_2509_, 0);
lean_inc(v_a_2510_);
lean_dec_ref_known(v___x_2509_, 1);
v___x_2511_ = l_Lean_Meta_instantiateForallWithParamInfos(v_a_2510_, v_args_2496_, v___x_2505_, v_a_2500_, v_a_2501_, v_a_2502_, v_a_2503_);
if (lean_ptr_tag(v___x_2511_) == 0)
{
lean_object* v_a_2512_; lean_object* v_fst_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; 
v_a_2512_ = lean_ctor_get(v___x_2511_, 0);
lean_inc(v_a_2512_);
lean_dec_ref_known(v___x_2511_, 1);
v_fst_2513_ = lean_ctor_get(v_a_2512_, 0);
lean_inc(v_fst_2513_);
lean_dec(v_a_2512_);
v___x_2514_ = lean_array_get_size(v_args_2496_);
v___x_2515_ = lean_unsigned_to_nat(0u);
v___x_2516_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(v___x_2514_, v_fst_2513_, v_fvars_2494_, v___x_2515_, v_args_2496_, v_a_2497_, v_a_2498_, v_a_2499_, v_a_2500_, v_a_2501_, v_a_2502_, v_a_2503_);
lean_dec(v_fst_2513_);
if (lean_ptr_tag(v___x_2516_) == 0)
{
lean_object* v_a_2517_; lean_object* v___x_2519_; uint8_t v_isShared_2520_; uint8_t v_isSharedCheck_2525_; 
v_a_2517_ = lean_ctor_get(v___x_2516_, 0);
v_isSharedCheck_2525_ = !lean_is_exclusive(v___x_2516_);
if (v_isSharedCheck_2525_ == 0)
{
v___x_2519_ = v___x_2516_;
v_isShared_2520_ = v_isSharedCheck_2525_;
goto v_resetjp_2518_;
}
else
{
lean_inc(v_a_2517_);
lean_dec(v___x_2516_);
v___x_2519_ = lean_box(0);
v_isShared_2520_ = v_isSharedCheck_2525_;
goto v_resetjp_2518_;
}
v_resetjp_2518_:
{
lean_object* v___x_2521_; lean_object* v___x_2523_; 
v___x_2521_ = l_Lean_mkAppN(v_a_2508_, v_a_2517_);
lean_dec(v_a_2517_);
if (v_isShared_2520_ == 0)
{
lean_ctor_set(v___x_2519_, 0, v___x_2521_);
v___x_2523_ = v___x_2519_;
goto v_reusejp_2522_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v___x_2521_);
v___x_2523_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2522_;
}
v_reusejp_2522_:
{
return v___x_2523_;
}
}
}
else
{
lean_object* v_a_2526_; lean_object* v___x_2528_; uint8_t v_isShared_2529_; uint8_t v_isSharedCheck_2533_; 
lean_dec(v_a_2508_);
v_a_2526_ = lean_ctor_get(v___x_2516_, 0);
v_isSharedCheck_2533_ = !lean_is_exclusive(v___x_2516_);
if (v_isSharedCheck_2533_ == 0)
{
v___x_2528_ = v___x_2516_;
v_isShared_2529_ = v_isSharedCheck_2533_;
goto v_resetjp_2527_;
}
else
{
lean_inc(v_a_2526_);
lean_dec(v___x_2516_);
v___x_2528_ = lean_box(0);
v_isShared_2529_ = v_isSharedCheck_2533_;
goto v_resetjp_2527_;
}
v_resetjp_2527_:
{
lean_object* v___x_2531_; 
if (v_isShared_2529_ == 0)
{
v___x_2531_ = v___x_2528_;
goto v_reusejp_2530_;
}
else
{
lean_object* v_reuseFailAlloc_2532_; 
v_reuseFailAlloc_2532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2532_, 0, v_a_2526_);
v___x_2531_ = v_reuseFailAlloc_2532_;
goto v_reusejp_2530_;
}
v_reusejp_2530_:
{
return v___x_2531_;
}
}
}
}
else
{
lean_object* v_a_2534_; lean_object* v___x_2536_; uint8_t v_isShared_2537_; uint8_t v_isSharedCheck_2541_; 
lean_dec(v_a_2508_);
lean_dec_ref(v_args_2496_);
lean_dec(v_fvars_2494_);
v_a_2534_ = lean_ctor_get(v___x_2511_, 0);
v_isSharedCheck_2541_ = !lean_is_exclusive(v___x_2511_);
if (v_isSharedCheck_2541_ == 0)
{
v___x_2536_ = v___x_2511_;
v_isShared_2537_ = v_isSharedCheck_2541_;
goto v_resetjp_2535_;
}
else
{
lean_inc(v_a_2534_);
lean_dec(v___x_2511_);
v___x_2536_ = lean_box(0);
v_isShared_2537_ = v_isSharedCheck_2541_;
goto v_resetjp_2535_;
}
v_resetjp_2535_:
{
lean_object* v___x_2539_; 
if (v_isShared_2537_ == 0)
{
v___x_2539_ = v___x_2536_;
goto v_reusejp_2538_;
}
else
{
lean_object* v_reuseFailAlloc_2540_; 
v_reuseFailAlloc_2540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2540_, 0, v_a_2534_);
v___x_2539_ = v_reuseFailAlloc_2540_;
goto v_reusejp_2538_;
}
v_reusejp_2538_:
{
return v___x_2539_;
}
}
}
}
else
{
lean_dec(v_a_2508_);
lean_dec_ref(v_args_2496_);
lean_dec(v_fvars_2494_);
return v___x_2509_;
}
}
else
{
lean_object* v_a_2542_; size_t v_sz_2543_; size_t v___x_2544_; lean_object* v___x_2545_; 
lean_dec_ref(v_f_2495_);
v_a_2542_ = lean_ctor_get(v___x_2506_, 0);
lean_inc(v_a_2542_);
lean_dec_ref_known(v___x_2506_, 1);
v_sz_2543_ = lean_array_size(v_args_2496_);
v___x_2544_ = ((size_t)0ULL);
v___x_2545_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(v_fvars_2494_, v_sz_2543_, v___x_2544_, v_args_2496_, v_a_2497_, v_a_2498_, v_a_2499_, v_a_2500_, v_a_2501_, v_a_2502_, v_a_2503_);
if (lean_ptr_tag(v___x_2545_) == 0)
{
lean_object* v_a_2546_; lean_object* v___x_2548_; uint8_t v_isShared_2549_; uint8_t v_isSharedCheck_2554_; 
v_a_2546_ = lean_ctor_get(v___x_2545_, 0);
v_isSharedCheck_2554_ = !lean_is_exclusive(v___x_2545_);
if (v_isSharedCheck_2554_ == 0)
{
v___x_2548_ = v___x_2545_;
v_isShared_2549_ = v_isSharedCheck_2554_;
goto v_resetjp_2547_;
}
else
{
lean_inc(v_a_2546_);
lean_dec(v___x_2545_);
v___x_2548_ = lean_box(0);
v_isShared_2549_ = v_isSharedCheck_2554_;
goto v_resetjp_2547_;
}
v_resetjp_2547_:
{
lean_object* v___x_2550_; lean_object* v___x_2552_; 
v___x_2550_ = l_Lean_mkAppN(v_a_2542_, v_a_2546_);
lean_dec(v_a_2546_);
if (v_isShared_2549_ == 0)
{
lean_ctor_set(v___x_2548_, 0, v___x_2550_);
v___x_2552_ = v___x_2548_;
goto v_reusejp_2551_;
}
else
{
lean_object* v_reuseFailAlloc_2553_; 
v_reuseFailAlloc_2553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2553_, 0, v___x_2550_);
v___x_2552_ = v_reuseFailAlloc_2553_;
goto v_reusejp_2551_;
}
v_reusejp_2551_:
{
return v___x_2552_;
}
}
}
else
{
lean_object* v_a_2555_; lean_object* v___x_2557_; uint8_t v_isShared_2558_; uint8_t v_isSharedCheck_2562_; 
lean_dec(v_a_2542_);
v_a_2555_ = lean_ctor_get(v___x_2545_, 0);
v_isSharedCheck_2562_ = !lean_is_exclusive(v___x_2545_);
if (v_isSharedCheck_2562_ == 0)
{
v___x_2557_ = v___x_2545_;
v_isShared_2558_ = v_isSharedCheck_2562_;
goto v_resetjp_2556_;
}
else
{
lean_inc(v_a_2555_);
lean_dec(v___x_2545_);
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
lean_dec_ref(v_args_2496_);
lean_dec_ref(v_f_2495_);
lean_dec(v_fvars_2494_);
return v___x_2506_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp___boxed(lean_object* v_fvars_2563_, lean_object* v_f_2564_, lean_object* v_args_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_){
_start:
{
lean_object* v_res_2574_; 
v_res_2574_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp(v_fvars_2563_, v_f_2564_, v_args_2565_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_, v_a_2570_, v_a_2571_, v_a_2572_);
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2571_);
lean_dec(v_a_2570_);
lean_dec_ref(v_a_2569_);
lean_dec(v_a_2568_);
lean_dec(v_a_2567_);
lean_dec_ref(v_a_2566_);
return v_res_2574_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0(lean_object* v_fvars_2577_, lean_object* v_b_2578_, uint8_t v___x_2579_, lean_object* v_mk_2580_, lean_object* v_a_2581_, lean_object* v_x_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_){
_start:
{
lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; 
lean_inc_ref(v_x_2582_);
v___x_2591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2591_, 0, v_x_2582_);
lean_ctor_set(v___x_2591_, 1, v_fvars_2577_);
v___x_2592_ = lean_expr_instantiate1(v_b_2578_, v_x_2582_);
v___x_2593_ = l_Lean_Meta_ExtractLets_extractCore(v___x_2591_, v___x_2592_, v___x_2579_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_);
if (lean_ptr_tag(v___x_2593_) == 0)
{
uint8_t v_lift_2594_; 
v_lift_2594_ = lean_ctor_get_uint8(v___y_2583_, 10);
if (v_lift_2594_ == 0)
{
lean_object* v_a_2595_; lean_object* v___x_2597_; uint8_t v_isShared_2598_; uint8_t v_isSharedCheck_2607_; 
v_a_2595_ = lean_ctor_get(v___x_2593_, 0);
v_isSharedCheck_2607_ = !lean_is_exclusive(v___x_2593_);
if (v_isSharedCheck_2607_ == 0)
{
v___x_2597_ = v___x_2593_;
v_isShared_2598_ = v_isSharedCheck_2607_;
goto v_resetjp_2596_;
}
else
{
lean_inc(v_a_2595_);
lean_dec(v___x_2593_);
v___x_2597_ = lean_box(0);
v_isShared_2598_ = v_isSharedCheck_2607_;
goto v_resetjp_2596_;
}
v_resetjp_2596_:
{
lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2605_; 
v___x_2599_ = lean_unsigned_to_nat(1u);
v___x_2600_ = lean_mk_empty_array_with_capacity(v___x_2599_);
v___x_2601_ = lean_array_push(v___x_2600_, v_x_2582_);
v___x_2602_ = lean_expr_abstract(v_a_2595_, v___x_2601_);
lean_dec_ref(v___x_2601_);
lean_dec(v_a_2595_);
v___x_2603_ = lean_apply_2(v_mk_2580_, v_a_2581_, v___x_2602_);
if (v_isShared_2598_ == 0)
{
lean_ctor_set(v___x_2597_, 0, v___x_2603_);
v___x_2605_ = v___x_2597_;
goto v_reusejp_2604_;
}
else
{
lean_object* v_reuseFailAlloc_2606_; 
v_reuseFailAlloc_2606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2606_, 0, v___x_2603_);
v___x_2605_ = v_reuseFailAlloc_2606_;
goto v_reusejp_2604_;
}
v_reusejp_2604_:
{
return v___x_2605_;
}
}
}
else
{
lean_object* v_a_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; 
v_a_2608_ = lean_ctor_get(v___x_2593_, 0);
lean_inc(v_a_2608_);
lean_dec_ref_known(v___x_2593_, 1);
v___x_2609_ = l_Lean_Expr_fvarId_x21(v_x_2582_);
v___x_2610_ = l_Lean_Meta_ExtractLets_flushDecls(v___x_2609_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_);
if (lean_ptr_tag(v___x_2610_) == 0)
{
lean_object* v_a_2611_; lean_object* v___x_2613_; uint8_t v_isShared_2614_; uint8_t v_isSharedCheck_2624_; 
v_a_2611_ = lean_ctor_get(v___x_2610_, 0);
v_isSharedCheck_2624_ = !lean_is_exclusive(v___x_2610_);
if (v_isSharedCheck_2624_ == 0)
{
v___x_2613_ = v___x_2610_;
v_isShared_2614_ = v_isSharedCheck_2624_;
goto v_resetjp_2612_;
}
else
{
lean_inc(v_a_2611_);
lean_dec(v___x_2610_);
v___x_2613_ = lean_box(0);
v_isShared_2614_ = v_isSharedCheck_2624_;
goto v_resetjp_2612_;
}
v_resetjp_2612_:
{
lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2622_; 
v___x_2615_ = l_Lean_Meta_ExtractLets_mkLetDecls(v_a_2611_, v_a_2608_);
lean_dec(v_a_2611_);
v___x_2616_ = lean_unsigned_to_nat(1u);
v___x_2617_ = lean_mk_empty_array_with_capacity(v___x_2616_);
v___x_2618_ = lean_array_push(v___x_2617_, v_x_2582_);
v___x_2619_ = lean_expr_abstract(v___x_2615_, v___x_2618_);
lean_dec_ref(v___x_2618_);
lean_dec_ref(v___x_2615_);
v___x_2620_ = lean_apply_2(v_mk_2580_, v_a_2581_, v___x_2619_);
if (v_isShared_2614_ == 0)
{
lean_ctor_set(v___x_2613_, 0, v___x_2620_);
v___x_2622_ = v___x_2613_;
goto v_reusejp_2621_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v___x_2620_);
v___x_2622_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2621_;
}
v_reusejp_2621_:
{
return v___x_2622_;
}
}
}
else
{
lean_object* v_a_2625_; lean_object* v___x_2627_; uint8_t v_isShared_2628_; uint8_t v_isSharedCheck_2632_; 
lean_dec(v_a_2608_);
lean_dec_ref(v_x_2582_);
lean_dec_ref(v_a_2581_);
lean_dec_ref(v_mk_2580_);
v_a_2625_ = lean_ctor_get(v___x_2610_, 0);
v_isSharedCheck_2632_ = !lean_is_exclusive(v___x_2610_);
if (v_isSharedCheck_2632_ == 0)
{
v___x_2627_ = v___x_2610_;
v_isShared_2628_ = v_isSharedCheck_2632_;
goto v_resetjp_2626_;
}
else
{
lean_inc(v_a_2625_);
lean_dec(v___x_2610_);
v___x_2627_ = lean_box(0);
v_isShared_2628_ = v_isSharedCheck_2632_;
goto v_resetjp_2626_;
}
v_resetjp_2626_:
{
lean_object* v___x_2630_; 
if (v_isShared_2628_ == 0)
{
v___x_2630_ = v___x_2627_;
goto v_reusejp_2629_;
}
else
{
lean_object* v_reuseFailAlloc_2631_; 
v_reuseFailAlloc_2631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2631_, 0, v_a_2625_);
v___x_2630_ = v_reuseFailAlloc_2631_;
goto v_reusejp_2629_;
}
v_reusejp_2629_:
{
return v___x_2630_;
}
}
}
}
}
else
{
lean_dec_ref(v_x_2582_);
lean_dec_ref(v_a_2581_);
lean_dec_ref(v_mk_2580_);
return v___x_2593_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0___boxed(lean_object* v_fvars_2633_, lean_object* v_b_2634_, lean_object* v___x_2635_, lean_object* v_mk_2636_, lean_object* v_a_2637_, lean_object* v_x_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_){
_start:
{
uint8_t v___x_38220__boxed_2647_; lean_object* v_res_2648_; 
v___x_38220__boxed_2647_ = lean_unbox(v___x_2635_);
v_res_2648_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0(v_fvars_2633_, v_b_2634_, v___x_38220__boxed_2647_, v_mk_2636_, v_a_2637_, v_x_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_, v___y_2643_, v___y_2644_, v___y_2645_);
lean_dec(v___y_2645_);
lean_dec_ref(v___y_2644_);
lean_dec(v___y_2643_);
lean_dec_ref(v___y_2642_);
lean_dec(v___y_2641_);
lean_dec(v___y_2640_);
lean_dec_ref(v___y_2639_);
lean_dec_ref(v_b_2634_);
return v_res_2648_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder(lean_object* v_fvars_2649_, lean_object* v_n_2650_, lean_object* v_t_2651_, lean_object* v_b_2652_, uint8_t v_i_2653_, lean_object* v_mk_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_){
_start:
{
uint8_t v___x_2663_; lean_object* v___x_2664_; 
v___x_2663_ = 0;
lean_inc(v_fvars_2649_);
v___x_2664_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2649_, v_t_2651_, v___x_2663_, v_a_2655_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_, v_a_2660_, v_a_2661_);
if (lean_ptr_tag(v___x_2664_) == 0)
{
uint8_t v_underBinder_2665_; 
v_underBinder_2665_ = lean_ctor_get_uint8(v_a_2655_, 4);
if (v_underBinder_2665_ == 0)
{
lean_object* v_a_2666_; lean_object* v___x_2668_; uint8_t v_isShared_2669_; uint8_t v_isSharedCheck_2674_; 
lean_dec(v_n_2650_);
lean_dec(v_fvars_2649_);
v_a_2666_ = lean_ctor_get(v___x_2664_, 0);
v_isSharedCheck_2674_ = !lean_is_exclusive(v___x_2664_);
if (v_isSharedCheck_2674_ == 0)
{
v___x_2668_ = v___x_2664_;
v_isShared_2669_ = v_isSharedCheck_2674_;
goto v_resetjp_2667_;
}
else
{
lean_inc(v_a_2666_);
lean_dec(v___x_2664_);
v___x_2668_ = lean_box(0);
v_isShared_2669_ = v_isSharedCheck_2674_;
goto v_resetjp_2667_;
}
v_resetjp_2667_:
{
lean_object* v___x_2670_; lean_object* v___x_2672_; 
v___x_2670_ = lean_apply_2(v_mk_2654_, v_a_2666_, v_b_2652_);
if (v_isShared_2669_ == 0)
{
lean_ctor_set(v___x_2668_, 0, v___x_2670_);
v___x_2672_ = v___x_2668_;
goto v_reusejp_2671_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v___x_2670_);
v___x_2672_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2671_;
}
v_reusejp_2671_:
{
return v___x_2672_;
}
}
}
else
{
lean_object* v_a_2675_; lean_object* v___x_2676_; lean_object* v___f_2677_; uint8_t v___x_2678_; lean_object* v___x_2679_; 
v_a_2675_ = lean_ctor_get(v___x_2664_, 0);
lean_inc_n(v_a_2675_, 2);
lean_dec_ref_known(v___x_2664_, 1);
v___x_2676_ = lean_box(v___x_2663_);
v___f_2677_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0___boxed), 14, 5);
lean_closure_set(v___f_2677_, 0, v_fvars_2649_);
lean_closure_set(v___f_2677_, 1, v_b_2652_);
lean_closure_set(v___f_2677_, 2, v___x_2676_);
lean_closure_set(v___f_2677_, 3, v_mk_2654_);
lean_closure_set(v___f_2677_, 4, v_a_2675_);
v___x_2678_ = 0;
v___x_2679_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_n_2650_, v_i_2653_, v_a_2675_, v___f_2677_, v___x_2678_, v_a_2655_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_, v_a_2660_, v_a_2661_);
return v___x_2679_;
}
}
else
{
lean_dec_ref(v_mk_2654_);
lean_dec_ref(v_b_2652_);
lean_dec(v_n_2650_);
lean_dec(v_fvars_2649_);
return v___x_2664_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed(lean_object* v_fvars_2680_, lean_object* v_n_2681_, lean_object* v_t_2682_, lean_object* v_b_2683_, lean_object* v_i_2684_, lean_object* v_mk_2685_, lean_object* v_a_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_, lean_object* v_a_2692_, lean_object* v_a_2693_){
_start:
{
uint8_t v_i_boxed_2694_; lean_object* v_res_2695_; 
v_i_boxed_2694_ = lean_unbox(v_i_2684_);
v_res_2695_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder(v_fvars_2680_, v_n_2681_, v_t_2682_, v_b_2683_, v_i_boxed_2694_, v_mk_2685_, v_a_2686_, v_a_2687_, v_a_2688_, v_a_2689_, v_a_2690_, v_a_2691_, v_a_2692_);
lean_dec(v_a_2692_);
lean_dec_ref(v_a_2691_);
lean_dec(v_a_2690_);
lean_dec_ref(v_a_2689_);
lean_dec(v_a_2688_);
lean_dec(v_a_2687_);
lean_dec_ref(v_a_2686_);
return v_res_2695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___boxed(lean_object* v_fvars_2696_, lean_object* v_e_2697_, lean_object* v_topLevel_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_, lean_object* v_a_2701_, lean_object* v_a_2702_, lean_object* v_a_2703_, lean_object* v_a_2704_, lean_object* v_a_2705_, lean_object* v_a_2706_){
_start:
{
uint8_t v_topLevel_boxed_2707_; lean_object* v_res_2708_; 
v_topLevel_boxed_2707_ = lean_unbox(v_topLevel_2698_);
v_res_2708_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2696_, v_e_2697_, v_topLevel_boxed_2707_, v_a_2699_, v_a_2700_, v_a_2701_, v_a_2702_, v_a_2703_, v_a_2704_, v_a_2705_);
lean_dec(v_a_2705_);
lean_dec_ref(v_a_2704_);
lean_dec(v_a_2703_);
lean_dec_ref(v_a_2702_);
lean_dec(v_a_2701_);
lean_dec(v_a_2700_);
lean_dec_ref(v_a_2699_);
return v_res_2708_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; 
v___x_2712_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__2));
v___x_2713_ = lean_unsigned_to_nat(27u);
v___x_2714_ = lean_unsigned_to_nat(2085u);
v___x_2715_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__1));
v___x_2716_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__0));
v___x_2717_ = l_mkPanicMessageWithDecl(v___x_2716_, v___x_2715_, v___x_2714_, v___x_2713_, v___x_2712_);
return v___x_2717_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0(uint8_t v_fst_2718_, lean_object* v_fvars_2719_, lean_object* v_b_2720_, uint8_t v___x_2721_, lean_object* v_e_2722_, lean_object* v_a_2723_, lean_object* v_a_2724_, uint8_t v_isLet_2725_, uint8_t v_topLevel_2726_, lean_object* v_x_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_){
_start:
{
if (v_fst_2718_ == 0)
{
lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; 
lean_inc_ref(v_x_2727_);
v___x_2736_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2736_, 0, v_x_2727_);
lean_ctor_set(v___x_2736_, 1, v_fvars_2719_);
v___x_2737_ = lean_expr_instantiate1(v_b_2720_, v_x_2727_);
v___x_2738_ = l_Lean_Meta_ExtractLets_extractCore(v___x_2736_, v___x_2737_, v___x_2721_, v___y_2728_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
if (lean_ptr_tag(v___x_2738_) == 0)
{
if (lean_ptr_tag(v_e_2722_) == 8)
{
lean_object* v_a_2739_; lean_object* v___x_2741_; uint8_t v_isShared_2742_; uint8_t v_isSharedCheck_2776_; 
v_a_2739_ = lean_ctor_get(v___x_2738_, 0);
v_isSharedCheck_2776_ = !lean_is_exclusive(v___x_2738_);
if (v_isSharedCheck_2776_ == 0)
{
v___x_2741_ = v___x_2738_;
v_isShared_2742_ = v_isSharedCheck_2776_;
goto v_resetjp_2740_;
}
else
{
lean_inc(v_a_2739_);
lean_dec(v___x_2738_);
v___x_2741_ = lean_box(0);
v_isShared_2742_ = v_isSharedCheck_2776_;
goto v_resetjp_2740_;
}
v_resetjp_2740_:
{
lean_object* v_declName_2743_; lean_object* v_type_2744_; lean_object* v_value_2745_; lean_object* v_body_2746_; uint8_t v_nondep_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; size_t v___x_2752_; size_t v___x_2753_; uint8_t v___x_2754_; 
v_declName_2743_ = lean_ctor_get(v_e_2722_, 0);
v_type_2744_ = lean_ctor_get(v_e_2722_, 1);
v_value_2745_ = lean_ctor_get(v_e_2722_, 2);
v_body_2746_ = lean_ctor_get(v_e_2722_, 3);
v_nondep_2747_ = lean_ctor_get_uint8(v_e_2722_, sizeof(void*)*4 + 8);
v___x_2748_ = lean_unsigned_to_nat(1u);
v___x_2749_ = lean_mk_empty_array_with_capacity(v___x_2748_);
v___x_2750_ = lean_array_push(v___x_2749_, v_x_2727_);
v___x_2751_ = lean_expr_abstract(v_a_2739_, v___x_2750_);
lean_dec_ref(v___x_2750_);
lean_dec(v_a_2739_);
v___x_2752_ = lean_ptr_addr(v_type_2744_);
v___x_2753_ = lean_ptr_addr(v_a_2723_);
v___x_2754_ = lean_usize_dec_eq(v___x_2752_, v___x_2753_);
if (v___x_2754_ == 0)
{
lean_object* v___x_2755_; lean_object* v___x_2757_; 
lean_inc(v_declName_2743_);
lean_dec_ref_known(v_e_2722_, 4);
v___x_2755_ = l_Lean_Expr_letE___override(v_declName_2743_, v_a_2723_, v_a_2724_, v___x_2751_, v_nondep_2747_);
if (v_isShared_2742_ == 0)
{
lean_ctor_set(v___x_2741_, 0, v___x_2755_);
v___x_2757_ = v___x_2741_;
goto v_reusejp_2756_;
}
else
{
lean_object* v_reuseFailAlloc_2758_; 
v_reuseFailAlloc_2758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2758_, 0, v___x_2755_);
v___x_2757_ = v_reuseFailAlloc_2758_;
goto v_reusejp_2756_;
}
v_reusejp_2756_:
{
return v___x_2757_;
}
}
else
{
size_t v___x_2759_; size_t v___x_2760_; uint8_t v___x_2761_; 
v___x_2759_ = lean_ptr_addr(v_value_2745_);
v___x_2760_ = lean_ptr_addr(v_a_2724_);
v___x_2761_ = lean_usize_dec_eq(v___x_2759_, v___x_2760_);
if (v___x_2761_ == 0)
{
lean_object* v___x_2762_; lean_object* v___x_2764_; 
lean_inc(v_declName_2743_);
lean_dec_ref_known(v_e_2722_, 4);
v___x_2762_ = l_Lean_Expr_letE___override(v_declName_2743_, v_a_2723_, v_a_2724_, v___x_2751_, v_nondep_2747_);
if (v_isShared_2742_ == 0)
{
lean_ctor_set(v___x_2741_, 0, v___x_2762_);
v___x_2764_ = v___x_2741_;
goto v_reusejp_2763_;
}
else
{
lean_object* v_reuseFailAlloc_2765_; 
v_reuseFailAlloc_2765_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2765_, 0, v___x_2762_);
v___x_2764_ = v_reuseFailAlloc_2765_;
goto v_reusejp_2763_;
}
v_reusejp_2763_:
{
return v___x_2764_;
}
}
else
{
size_t v___x_2766_; size_t v___x_2767_; uint8_t v___x_2768_; 
v___x_2766_ = lean_ptr_addr(v_body_2746_);
v___x_2767_ = lean_ptr_addr(v___x_2751_);
v___x_2768_ = lean_usize_dec_eq(v___x_2766_, v___x_2767_);
if (v___x_2768_ == 0)
{
lean_object* v___x_2769_; lean_object* v___x_2771_; 
lean_inc(v_declName_2743_);
lean_dec_ref_known(v_e_2722_, 4);
v___x_2769_ = l_Lean_Expr_letE___override(v_declName_2743_, v_a_2723_, v_a_2724_, v___x_2751_, v_nondep_2747_);
if (v_isShared_2742_ == 0)
{
lean_ctor_set(v___x_2741_, 0, v___x_2769_);
v___x_2771_ = v___x_2741_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2772_; 
v_reuseFailAlloc_2772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2772_, 0, v___x_2769_);
v___x_2771_ = v_reuseFailAlloc_2772_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
return v___x_2771_;
}
}
else
{
lean_object* v___x_2774_; 
lean_dec_ref(v___x_2751_);
lean_dec_ref(v_a_2724_);
lean_dec_ref(v_a_2723_);
if (v_isShared_2742_ == 0)
{
lean_ctor_set(v___x_2741_, 0, v_e_2722_);
v___x_2774_ = v___x_2741_;
goto v_reusejp_2773_;
}
else
{
lean_object* v_reuseFailAlloc_2775_; 
v_reuseFailAlloc_2775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2775_, 0, v_e_2722_);
v___x_2774_ = v_reuseFailAlloc_2775_;
goto v_reusejp_2773_;
}
v_reusejp_2773_:
{
return v___x_2774_;
}
}
}
}
}
}
else
{
lean_object* v___x_2778_; uint8_t v_isShared_2779_; uint8_t v_isSharedCheck_2785_; 
lean_dec_ref(v_x_2727_);
lean_dec_ref(v_a_2724_);
lean_dec_ref(v_a_2723_);
lean_dec_ref(v_e_2722_);
v_isSharedCheck_2785_ = !lean_is_exclusive(v___x_2738_);
if (v_isSharedCheck_2785_ == 0)
{
lean_object* v_unused_2786_; 
v_unused_2786_ = lean_ctor_get(v___x_2738_, 0);
lean_dec(v_unused_2786_);
v___x_2778_ = v___x_2738_;
v_isShared_2779_ = v_isSharedCheck_2785_;
goto v_resetjp_2777_;
}
else
{
lean_dec(v___x_2738_);
v___x_2778_ = lean_box(0);
v_isShared_2779_ = v_isSharedCheck_2785_;
goto v_resetjp_2777_;
}
v_resetjp_2777_:
{
lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2783_; 
v___x_2780_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3);
v___x_2781_ = l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(v___x_2780_);
if (v_isShared_2779_ == 0)
{
lean_ctor_set(v___x_2778_, 0, v___x_2781_);
v___x_2783_ = v___x_2778_;
goto v_reusejp_2782_;
}
else
{
lean_object* v_reuseFailAlloc_2784_; 
v_reuseFailAlloc_2784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2784_, 0, v___x_2781_);
v___x_2783_ = v_reuseFailAlloc_2784_;
goto v_reusejp_2782_;
}
v_reusejp_2782_:
{
return v___x_2783_;
}
}
}
}
else
{
lean_dec_ref(v_x_2727_);
lean_dec_ref(v_a_2724_);
lean_dec_ref(v_a_2723_);
lean_dec_ref(v_e_2722_);
return v___x_2738_;
}
}
else
{
lean_object* v___x_2787_; lean_object* v___x_2788_; 
lean_dec_ref(v_a_2724_);
lean_dec_ref(v_a_2723_);
lean_dec_ref(v_e_2722_);
v___x_2787_ = l_Lean_Expr_fvarId_x21(v_x_2727_);
v___x_2788_ = l_Lean_FVarId_getDecl___redArg(v___x_2787_, v___y_2731_, v___y_2733_, v___y_2734_);
if (lean_ptr_tag(v___x_2788_) == 0)
{
lean_object* v_a_2789_; lean_object* v___x_2790_; 
v_a_2789_ = lean_ctor_get(v___x_2788_, 0);
lean_inc(v_a_2789_);
lean_dec_ref_known(v___x_2788_, 1);
v___x_2790_ = l_Lean_Meta_ExtractLets_addDecl___redArg(v_a_2789_, v_isLet_2725_, v___y_2728_, v___y_2730_);
if (lean_ptr_tag(v___x_2790_) == 0)
{
lean_object* v___x_2791_; lean_object* v___x_2792_; 
lean_dec_ref_known(v___x_2790_, 1);
v___x_2791_ = lean_expr_instantiate1(v_b_2720_, v_x_2727_);
lean_dec_ref(v_x_2727_);
v___x_2792_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2719_, v___x_2791_, v_topLevel_2726_, v___y_2728_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
return v___x_2792_;
}
else
{
lean_object* v_a_2793_; lean_object* v___x_2795_; uint8_t v_isShared_2796_; uint8_t v_isSharedCheck_2800_; 
lean_dec_ref(v_x_2727_);
lean_dec(v_fvars_2719_);
v_a_2793_ = lean_ctor_get(v___x_2790_, 0);
v_isSharedCheck_2800_ = !lean_is_exclusive(v___x_2790_);
if (v_isSharedCheck_2800_ == 0)
{
v___x_2795_ = v___x_2790_;
v_isShared_2796_ = v_isSharedCheck_2800_;
goto v_resetjp_2794_;
}
else
{
lean_inc(v_a_2793_);
lean_dec(v___x_2790_);
v___x_2795_ = lean_box(0);
v_isShared_2796_ = v_isSharedCheck_2800_;
goto v_resetjp_2794_;
}
v_resetjp_2794_:
{
lean_object* v___x_2798_; 
if (v_isShared_2796_ == 0)
{
v___x_2798_ = v___x_2795_;
goto v_reusejp_2797_;
}
else
{
lean_object* v_reuseFailAlloc_2799_; 
v_reuseFailAlloc_2799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2799_, 0, v_a_2793_);
v___x_2798_ = v_reuseFailAlloc_2799_;
goto v_reusejp_2797_;
}
v_reusejp_2797_:
{
return v___x_2798_;
}
}
}
}
else
{
lean_object* v_a_2801_; lean_object* v___x_2803_; uint8_t v_isShared_2804_; uint8_t v_isSharedCheck_2808_; 
lean_dec_ref(v_x_2727_);
lean_dec(v_fvars_2719_);
v_a_2801_ = lean_ctor_get(v___x_2788_, 0);
v_isSharedCheck_2808_ = !lean_is_exclusive(v___x_2788_);
if (v_isSharedCheck_2808_ == 0)
{
v___x_2803_ = v___x_2788_;
v_isShared_2804_ = v_isSharedCheck_2808_;
goto v_resetjp_2802_;
}
else
{
lean_inc(v_a_2801_);
lean_dec(v___x_2788_);
v___x_2803_ = lean_box(0);
v_isShared_2804_ = v_isSharedCheck_2808_;
goto v_resetjp_2802_;
}
v_resetjp_2802_:
{
lean_object* v___x_2806_; 
if (v_isShared_2804_ == 0)
{
v___x_2806_ = v___x_2803_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2807_; 
v_reuseFailAlloc_2807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2807_, 0, v_a_2801_);
v___x_2806_ = v_reuseFailAlloc_2807_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
return v___x_2806_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___boxed(lean_object** _args){
lean_object* v_fst_2809_ = _args[0];
lean_object* v_fvars_2810_ = _args[1];
lean_object* v_b_2811_ = _args[2];
lean_object* v___x_2812_ = _args[3];
lean_object* v_e_2813_ = _args[4];
lean_object* v_a_2814_ = _args[5];
lean_object* v_a_2815_ = _args[6];
lean_object* v_isLet_2816_ = _args[7];
lean_object* v_topLevel_2817_ = _args[8];
lean_object* v_x_2818_ = _args[9];
lean_object* v___y_2819_ = _args[10];
lean_object* v___y_2820_ = _args[11];
lean_object* v___y_2821_ = _args[12];
lean_object* v___y_2822_ = _args[13];
lean_object* v___y_2823_ = _args[14];
lean_object* v___y_2824_ = _args[15];
lean_object* v___y_2825_ = _args[16];
lean_object* v___y_2826_ = _args[17];
_start:
{
uint8_t v_fst_38368__boxed_2827_; uint8_t v___x_38369__boxed_2828_; uint8_t v_isLet_boxed_2829_; uint8_t v_topLevel_boxed_2830_; lean_object* v_res_2831_; 
v_fst_38368__boxed_2827_ = lean_unbox(v_fst_2809_);
v___x_38369__boxed_2828_ = lean_unbox(v___x_2812_);
v_isLet_boxed_2829_ = lean_unbox(v_isLet_2816_);
v_topLevel_boxed_2830_ = lean_unbox(v_topLevel_2817_);
v_res_2831_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0(v_fst_38368__boxed_2827_, v_fvars_2810_, v_b_2811_, v___x_38369__boxed_2828_, v_e_2813_, v_a_2814_, v_a_2815_, v_isLet_boxed_2829_, v_topLevel_boxed_2830_, v_x_2818_, v___y_2819_, v___y_2820_, v___y_2821_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_);
lean_dec(v___y_2825_);
lean_dec_ref(v___y_2824_);
lean_dec(v___y_2823_);
lean_dec_ref(v___y_2822_);
lean_dec(v___y_2821_);
lean_dec(v___y_2820_);
lean_dec_ref(v___y_2819_);
lean_dec_ref(v_b_2811_);
return v_res_2831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(lean_object* v_fvars_2832_, lean_object* v_e_2833_, uint8_t v_isLet_2834_, lean_object* v_n_2835_, lean_object* v_t_2836_, lean_object* v_v_2837_, lean_object* v_b_2838_, uint8_t v_topLevel_2839_, lean_object* v_a_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_, lean_object* v_a_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_, lean_object* v_a_2846_){
_start:
{
lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; lean_object* v___y_2852_; lean_object* v___y_2853_; lean_object* v___y_2854_; lean_object* v___y_2855_; lean_object* v___y_2856_; uint8_t v___x_2862_; lean_object* v___x_2863_; 
v___x_2862_ = 0;
lean_inc(v_fvars_2832_);
v___x_2863_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2832_, v_t_2836_, v___x_2862_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_, v_a_2844_, v_a_2845_, v_a_2846_);
if (lean_ptr_tag(v___x_2863_) == 0)
{
lean_object* v_a_2864_; lean_object* v___x_2865_; 
v_a_2864_ = lean_ctor_get(v___x_2863_, 0);
lean_inc(v_a_2864_);
lean_dec_ref_known(v___x_2863_, 1);
lean_inc(v_fvars_2832_);
v___x_2865_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2832_, v_v_2837_, v___x_2862_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_, v_a_2844_, v_a_2845_, v_a_2846_);
if (lean_ptr_tag(v___x_2865_) == 0)
{
lean_object* v_a_2866_; lean_object* v___x_2868_; uint8_t v_isShared_2869_; uint8_t v_isSharedCheck_2977_; 
v_a_2866_ = lean_ctor_get(v___x_2865_, 0);
v_isSharedCheck_2977_ = !lean_is_exclusive(v___x_2865_);
if (v_isSharedCheck_2977_ == 0)
{
v___x_2868_ = v___x_2865_;
v_isShared_2869_ = v_isSharedCheck_2977_;
goto v_resetjp_2867_;
}
else
{
lean_inc(v_a_2866_);
lean_dec(v___x_2865_);
v___x_2868_ = lean_box(0);
v_isShared_2869_ = v_isSharedCheck_2977_;
goto v_resetjp_2867_;
}
v_resetjp_2867_:
{
lean_object* v___y_2906_; lean_object* v___y_2907_; lean_object* v___y_2908_; lean_object* v___y_2909_; lean_object* v___y_2910_; lean_object* v___y_2911_; lean_object* v___y_2912_; lean_object* v___y_2913_; lean_object* v___y_2914_; uint8_t v_descend_2917_; uint8_t v_underBinder_2918_; uint8_t v_usedOnly_2919_; uint8_t v_merge_2920_; uint8_t v_lift_2921_; lean_object* v___y_2923_; lean_object* v___y_2924_; lean_object* v___y_2925_; lean_object* v___y_2926_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; uint8_t v___y_2933_; lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; uint8_t v___y_2959_; 
v_descend_2917_ = lean_ctor_get_uint8(v_a_2840_, 3);
v_underBinder_2918_ = lean_ctor_get_uint8(v_a_2840_, 4);
v_usedOnly_2919_ = lean_ctor_get_uint8(v_a_2840_, 5);
v_merge_2920_ = lean_ctor_get_uint8(v_a_2840_, 6);
v_lift_2921_ = lean_ctor_get_uint8(v_a_2840_, 10);
if (v_usedOnly_2919_ == 0)
{
v___y_2959_ = v___x_2862_;
goto v___jp_2958_;
}
else
{
uint8_t v___x_2975_; 
v___x_2975_ = l_Lean_Expr_hasLooseBVars(v_b_2838_);
if (v___x_2975_ == 0)
{
lean_object* v___x_2976_; 
lean_del_object(v___x_2868_);
lean_dec(v_a_2866_);
lean_dec(v_a_2864_);
lean_dec(v_n_2835_);
lean_dec_ref(v_e_2833_);
v___x_2976_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2832_, v_b_2838_, v_topLevel_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_, v_a_2844_, v_a_2845_, v_a_2846_);
return v___x_2976_;
}
else
{
v___y_2959_ = v___x_2862_;
goto v___jp_2958_;
}
}
v___jp_2870_:
{
if (lean_ptr_tag(v_e_2833_) == 8)
{
lean_object* v_declName_2871_; lean_object* v_type_2872_; lean_object* v_value_2873_; lean_object* v_body_2874_; uint8_t v_nondep_2875_; size_t v___x_2876_; size_t v___x_2877_; uint8_t v___x_2878_; 
v_declName_2871_ = lean_ctor_get(v_e_2833_, 0);
v_type_2872_ = lean_ctor_get(v_e_2833_, 1);
v_value_2873_ = lean_ctor_get(v_e_2833_, 2);
v_body_2874_ = lean_ctor_get(v_e_2833_, 3);
v_nondep_2875_ = lean_ctor_get_uint8(v_e_2833_, sizeof(void*)*4 + 8);
v___x_2876_ = lean_ptr_addr(v_type_2872_);
v___x_2877_ = lean_ptr_addr(v_a_2864_);
v___x_2878_ = lean_usize_dec_eq(v___x_2876_, v___x_2877_);
if (v___x_2878_ == 0)
{
lean_object* v___x_2879_; lean_object* v___x_2881_; 
lean_inc(v_declName_2871_);
lean_dec_ref_known(v_e_2833_, 4);
v___x_2879_ = l_Lean_Expr_letE___override(v_declName_2871_, v_a_2864_, v_a_2866_, v_b_2838_, v_nondep_2875_);
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 0, v___x_2879_);
v___x_2881_ = v___x_2868_;
goto v_reusejp_2880_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v___x_2879_);
v___x_2881_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2880_;
}
v_reusejp_2880_:
{
return v___x_2881_;
}
}
else
{
size_t v___x_2883_; size_t v___x_2884_; uint8_t v___x_2885_; 
v___x_2883_ = lean_ptr_addr(v_value_2873_);
v___x_2884_ = lean_ptr_addr(v_a_2866_);
v___x_2885_ = lean_usize_dec_eq(v___x_2883_, v___x_2884_);
if (v___x_2885_ == 0)
{
lean_object* v___x_2886_; lean_object* v___x_2888_; 
lean_inc(v_declName_2871_);
lean_dec_ref_known(v_e_2833_, 4);
v___x_2886_ = l_Lean_Expr_letE___override(v_declName_2871_, v_a_2864_, v_a_2866_, v_b_2838_, v_nondep_2875_);
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 0, v___x_2886_);
v___x_2888_ = v___x_2868_;
goto v_reusejp_2887_;
}
else
{
lean_object* v_reuseFailAlloc_2889_; 
v_reuseFailAlloc_2889_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2889_, 0, v___x_2886_);
v___x_2888_ = v_reuseFailAlloc_2889_;
goto v_reusejp_2887_;
}
v_reusejp_2887_:
{
return v___x_2888_;
}
}
else
{
size_t v___x_2890_; size_t v___x_2891_; uint8_t v___x_2892_; 
v___x_2890_ = lean_ptr_addr(v_body_2874_);
v___x_2891_ = lean_ptr_addr(v_b_2838_);
v___x_2892_ = lean_usize_dec_eq(v___x_2890_, v___x_2891_);
if (v___x_2892_ == 0)
{
lean_object* v___x_2893_; lean_object* v___x_2895_; 
lean_inc(v_declName_2871_);
lean_dec_ref_known(v_e_2833_, 4);
v___x_2893_ = l_Lean_Expr_letE___override(v_declName_2871_, v_a_2864_, v_a_2866_, v_b_2838_, v_nondep_2875_);
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 0, v___x_2893_);
v___x_2895_ = v___x_2868_;
goto v_reusejp_2894_;
}
else
{
lean_object* v_reuseFailAlloc_2896_; 
v_reuseFailAlloc_2896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2896_, 0, v___x_2893_);
v___x_2895_ = v_reuseFailAlloc_2896_;
goto v_reusejp_2894_;
}
v_reusejp_2894_:
{
return v___x_2895_;
}
}
else
{
lean_object* v___x_2898_; 
lean_dec(v_a_2866_);
lean_dec(v_a_2864_);
lean_dec_ref(v_b_2838_);
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 0, v_e_2833_);
v___x_2898_ = v___x_2868_;
goto v_reusejp_2897_;
}
else
{
lean_object* v_reuseFailAlloc_2899_; 
v_reuseFailAlloc_2899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2899_, 0, v_e_2833_);
v___x_2898_ = v_reuseFailAlloc_2899_;
goto v_reusejp_2897_;
}
v_reusejp_2897_:
{
return v___x_2898_;
}
}
}
}
}
else
{
lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2903_; 
lean_dec(v_a_2866_);
lean_dec(v_a_2864_);
lean_dec_ref(v_b_2838_);
lean_dec_ref(v_e_2833_);
v___x_2900_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3);
v___x_2901_ = l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(v___x_2900_);
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 0, v___x_2901_);
v___x_2903_ = v___x_2868_;
goto v_reusejp_2902_;
}
else
{
lean_object* v_reuseFailAlloc_2904_; 
v_reuseFailAlloc_2904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2904_, 0, v___x_2901_);
v___x_2903_ = v_reuseFailAlloc_2904_;
goto v_reusejp_2902_;
}
v_reusejp_2902_:
{
return v___x_2903_;
}
}
}
v___jp_2905_:
{
uint8_t v___x_2915_; lean_object* v___x_2916_; 
v___x_2915_ = 0;
v___x_2916_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v___y_2907_, v_a_2864_, v_a_2866_, v___y_2914_, v___x_2862_, v___x_2915_, v___y_2912_, v___y_2910_, v___y_2906_, v___y_2911_, v___y_2913_, v___y_2909_, v___y_2908_);
return v___x_2916_;
}
v___jp_2922_:
{
if (v_underBinder_2918_ == 0)
{
lean_dec_ref(v___y_2931_);
lean_dec(v___y_2923_);
goto v___jp_2870_;
}
else
{
if (v_descend_2917_ == 0)
{
lean_dec_ref(v___y_2931_);
lean_dec(v___y_2923_);
goto v___jp_2870_;
}
else
{
lean_del_object(v___x_2868_);
lean_dec_ref(v_b_2838_);
lean_dec_ref(v_e_2833_);
v___y_2906_ = v___y_2924_;
v___y_2907_ = v___y_2923_;
v___y_2908_ = v___y_2925_;
v___y_2909_ = v___y_2926_;
v___y_2910_ = v___y_2927_;
v___y_2911_ = v___y_2928_;
v___y_2912_ = v___y_2929_;
v___y_2913_ = v___y_2930_;
v___y_2914_ = v___y_2931_;
goto v___jp_2905_;
}
}
}
v___jp_2932_:
{
lean_object* v___x_2941_; 
lean_inc(v_fvars_2832_);
v___x_2941_ = l_Lean_Meta_ExtractLets_isExtractableLet___redArg(v_fvars_2832_, v_n_2835_, v_a_2864_, v_a_2866_, v___y_2934_, v___y_2936_, v___y_2939_, v___y_2940_);
if (lean_ptr_tag(v___x_2941_) == 0)
{
lean_object* v_a_2942_; lean_object* v_fst_2943_; lean_object* v_snd_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___f_2948_; uint8_t v___x_2949_; 
v_a_2942_ = lean_ctor_get(v___x_2941_, 0);
lean_inc(v_a_2942_);
lean_dec_ref_known(v___x_2941_, 1);
v_fst_2943_ = lean_ctor_get(v_a_2942_, 0);
lean_inc_n(v_fst_2943_, 2);
v_snd_2944_ = lean_ctor_get(v_a_2942_, 1);
lean_inc(v_snd_2944_);
lean_dec(v_a_2942_);
v___x_2945_ = lean_box(v___x_2862_);
v___x_2946_ = lean_box(v_isLet_2834_);
v___x_2947_ = lean_box(v_topLevel_2839_);
lean_inc(v_a_2866_);
lean_inc(v_a_2864_);
lean_inc_ref(v_e_2833_);
lean_inc_ref(v_b_2838_);
v___f_2948_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___boxed), 18, 9);
lean_closure_set(v___f_2948_, 0, v_fst_2943_);
lean_closure_set(v___f_2948_, 1, v_fvars_2832_);
lean_closure_set(v___f_2948_, 2, v_b_2838_);
lean_closure_set(v___f_2948_, 3, v___x_2945_);
lean_closure_set(v___f_2948_, 4, v_e_2833_);
lean_closure_set(v___f_2948_, 5, v_a_2864_);
lean_closure_set(v___f_2948_, 6, v_a_2866_);
lean_closure_set(v___f_2948_, 7, v___x_2946_);
lean_closure_set(v___f_2948_, 8, v___x_2947_);
v___x_2949_ = lean_unbox(v_fst_2943_);
lean_dec(v_fst_2943_);
if (v___x_2949_ == 0)
{
v___y_2923_ = v_snd_2944_;
v___y_2924_ = v___y_2936_;
v___y_2925_ = v___y_2940_;
v___y_2926_ = v___y_2939_;
v___y_2927_ = v___y_2935_;
v___y_2928_ = v___y_2937_;
v___y_2929_ = v___y_2934_;
v___y_2930_ = v___y_2938_;
v___y_2931_ = v___f_2948_;
goto v___jp_2922_;
}
else
{
if (v___y_2933_ == 0)
{
lean_del_object(v___x_2868_);
lean_dec_ref(v_b_2838_);
lean_dec_ref(v_e_2833_);
v___y_2906_ = v___y_2936_;
v___y_2907_ = v_snd_2944_;
v___y_2908_ = v___y_2940_;
v___y_2909_ = v___y_2939_;
v___y_2910_ = v___y_2935_;
v___y_2911_ = v___y_2937_;
v___y_2912_ = v___y_2934_;
v___y_2913_ = v___y_2938_;
v___y_2914_ = v___f_2948_;
goto v___jp_2905_;
}
else
{
v___y_2923_ = v_snd_2944_;
v___y_2924_ = v___y_2936_;
v___y_2925_ = v___y_2940_;
v___y_2926_ = v___y_2939_;
v___y_2927_ = v___y_2935_;
v___y_2928_ = v___y_2937_;
v___y_2929_ = v___y_2934_;
v___y_2930_ = v___y_2938_;
v___y_2931_ = v___f_2948_;
goto v___jp_2922_;
}
}
}
else
{
lean_object* v_a_2950_; lean_object* v___x_2952_; uint8_t v_isShared_2953_; uint8_t v_isSharedCheck_2957_; 
lean_del_object(v___x_2868_);
lean_dec(v_a_2866_);
lean_dec(v_a_2864_);
lean_dec_ref(v_b_2838_);
lean_dec_ref(v_e_2833_);
lean_dec(v_fvars_2832_);
v_a_2950_ = lean_ctor_get(v___x_2941_, 0);
v_isSharedCheck_2957_ = !lean_is_exclusive(v___x_2941_);
if (v_isSharedCheck_2957_ == 0)
{
v___x_2952_ = v___x_2941_;
v_isShared_2953_ = v_isSharedCheck_2957_;
goto v_resetjp_2951_;
}
else
{
lean_inc(v_a_2950_);
lean_dec(v___x_2941_);
v___x_2952_ = lean_box(0);
v_isShared_2953_ = v_isSharedCheck_2957_;
goto v_resetjp_2951_;
}
v_resetjp_2951_:
{
lean_object* v___x_2955_; 
if (v_isShared_2953_ == 0)
{
v___x_2955_ = v___x_2952_;
goto v_reusejp_2954_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v_a_2950_);
v___x_2955_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2954_;
}
v_reusejp_2954_:
{
return v___x_2955_;
}
}
}
}
v___jp_2958_:
{
if (v_merge_2920_ == 0)
{
v___y_2933_ = v___y_2959_;
v___y_2934_ = v_a_2840_;
v___y_2935_ = v_a_2841_;
v___y_2936_ = v_a_2842_;
v___y_2937_ = v_a_2843_;
v___y_2938_ = v_a_2844_;
v___y_2939_ = v_a_2845_;
v___y_2940_ = v_a_2846_;
goto v___jp_2932_;
}
else
{
lean_object* v___x_2960_; lean_object* v_valueMap_2961_; lean_object* v___x_2962_; 
v___x_2960_ = lean_st_ref_get(v_a_2842_);
v_valueMap_2961_ = lean_ctor_get(v___x_2960_, 2);
lean_inc_ref(v_valueMap_2961_);
lean_dec(v___x_2960_);
v___x_2962_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_valueMap_2961_, v_a_2866_);
lean_dec_ref(v_valueMap_2961_);
if (lean_obj_tag(v___x_2962_) == 1)
{
lean_del_object(v___x_2868_);
lean_dec(v_a_2866_);
lean_dec(v_a_2864_);
lean_dec(v_n_2835_);
lean_dec_ref(v_e_2833_);
if (v_isLet_2834_ == 0)
{
lean_object* v_val_2963_; 
v_val_2963_ = lean_ctor_get(v___x_2962_, 0);
lean_inc(v_val_2963_);
lean_dec_ref_known(v___x_2962_, 1);
v___y_2849_ = v_val_2963_;
v___y_2850_ = v_a_2840_;
v___y_2851_ = v_a_2841_;
v___y_2852_ = v_a_2842_;
v___y_2853_ = v_a_2843_;
v___y_2854_ = v_a_2844_;
v___y_2855_ = v_a_2845_;
v___y_2856_ = v_a_2846_;
goto v___jp_2848_;
}
else
{
if (v_lift_2921_ == 0)
{
lean_object* v_val_2964_; 
v_val_2964_ = lean_ctor_get(v___x_2962_, 0);
lean_inc(v_val_2964_);
lean_dec_ref_known(v___x_2962_, 1);
v___y_2849_ = v_val_2964_;
v___y_2850_ = v_a_2840_;
v___y_2851_ = v_a_2841_;
v___y_2852_ = v_a_2842_;
v___y_2853_ = v_a_2843_;
v___y_2854_ = v_a_2844_;
v___y_2855_ = v_a_2845_;
v___y_2856_ = v_a_2846_;
goto v___jp_2848_;
}
else
{
lean_object* v_val_2965_; lean_object* v___x_2966_; 
v_val_2965_ = lean_ctor_get(v___x_2962_, 0);
lean_inc(v_val_2965_);
lean_dec_ref_known(v___x_2962_, 1);
v___x_2966_ = l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_val_2965_, v_a_2842_);
if (lean_ptr_tag(v___x_2966_) == 0)
{
lean_dec_ref_known(v___x_2966_, 1);
v___y_2849_ = v_val_2965_;
v___y_2850_ = v_a_2840_;
v___y_2851_ = v_a_2841_;
v___y_2852_ = v_a_2842_;
v___y_2853_ = v_a_2843_;
v___y_2854_ = v_a_2844_;
v___y_2855_ = v_a_2845_;
v___y_2856_ = v_a_2846_;
goto v___jp_2848_;
}
else
{
lean_object* v_a_2967_; lean_object* v___x_2969_; uint8_t v_isShared_2970_; uint8_t v_isSharedCheck_2974_; 
lean_dec(v_val_2965_);
lean_dec_ref(v_b_2838_);
lean_dec(v_fvars_2832_);
v_a_2967_ = lean_ctor_get(v___x_2966_, 0);
v_isSharedCheck_2974_ = !lean_is_exclusive(v___x_2966_);
if (v_isSharedCheck_2974_ == 0)
{
v___x_2969_ = v___x_2966_;
v_isShared_2970_ = v_isSharedCheck_2974_;
goto v_resetjp_2968_;
}
else
{
lean_inc(v_a_2967_);
lean_dec(v___x_2966_);
v___x_2969_ = lean_box(0);
v_isShared_2970_ = v_isSharedCheck_2974_;
goto v_resetjp_2968_;
}
v_resetjp_2968_:
{
lean_object* v___x_2972_; 
if (v_isShared_2970_ == 0)
{
v___x_2972_ = v___x_2969_;
goto v_reusejp_2971_;
}
else
{
lean_object* v_reuseFailAlloc_2973_; 
v_reuseFailAlloc_2973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2973_, 0, v_a_2967_);
v___x_2972_ = v_reuseFailAlloc_2973_;
goto v_reusejp_2971_;
}
v_reusejp_2971_:
{
return v___x_2972_;
}
}
}
}
}
}
else
{
lean_dec(v___x_2962_);
v___y_2933_ = v___y_2959_;
v___y_2934_ = v_a_2840_;
v___y_2935_ = v_a_2841_;
v___y_2936_ = v_a_2842_;
v___y_2937_ = v_a_2843_;
v___y_2938_ = v_a_2844_;
v___y_2939_ = v_a_2845_;
v___y_2940_ = v_a_2846_;
goto v___jp_2932_;
}
}
}
}
}
else
{
lean_dec(v_a_2864_);
lean_dec_ref(v_b_2838_);
lean_dec(v_n_2835_);
lean_dec_ref(v_e_2833_);
lean_dec(v_fvars_2832_);
return v___x_2865_;
}
}
else
{
lean_dec_ref(v_b_2838_);
lean_dec_ref(v_v_2837_);
lean_dec(v_n_2835_);
lean_dec_ref(v_e_2833_);
lean_dec(v_fvars_2832_);
return v___x_2863_;
}
v___jp_2848_:
{
lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; 
lean_inc(v___y_2849_);
v___x_2857_ = l_Lean_Expr_fvar___override(v___y_2849_);
v___x_2858_ = lean_expr_instantiate1(v_b_2838_, v___x_2857_);
lean_dec_ref(v___x_2857_);
lean_dec_ref(v_b_2838_);
v___x_2859_ = lean_box(v_topLevel_2839_);
v___x_2860_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___boxed), 11, 3);
lean_closure_set(v___x_2860_, 0, v_fvars_2832_);
lean_closure_set(v___x_2860_, 1, v___x_2858_);
lean_closure_set(v___x_2860_, 2, v___x_2859_);
v___x_2861_ = l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v___y_2849_, v___x_2860_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_, v___y_2854_, v___y_2855_, v___y_2856_);
lean_dec(v___y_2849_);
return v___x_2861_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__2___boxed(lean_object* v_fvars_2978_, lean_object* v_struct_2979_, lean_object* v___y_2980_, lean_object* v_typeName_2981_, lean_object* v_idx_2982_, lean_object* v_e_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_){
_start:
{
uint8_t v___y_38141__boxed_2992_; lean_object* v_res_2993_; 
v___y_38141__boxed_2992_ = lean_unbox(v___y_2980_);
v_res_2993_ = l_Lean_Meta_ExtractLets_extractCore___lam__2(v_fvars_2978_, v_struct_2979_, v___y_38141__boxed_2992_, v_typeName_2981_, v_idx_2982_, v_e_2983_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_);
lean_dec(v___y_2990_);
lean_dec_ref(v___y_2989_);
lean_dec(v___y_2988_);
lean_dec_ref(v___y_2987_);
lean_dec(v___y_2986_);
lean_dec(v___y_2985_);
lean_dec_ref(v___y_2984_);
return v_res_2993_;
}
}
static lean_object* _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4(void){
_start:
{
lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; 
v___x_2997_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__3));
v___x_2998_ = lean_unsigned_to_nat(75u);
v___x_2999_ = lean_unsigned_to_nat(229u);
v___x_3000_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__2));
v___x_3001_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__1));
v___x_3002_ = l_mkPanicMessageWithDecl(v___x_3001_, v___x_3000_, v___x_2999_, v___x_2998_, v___x_2997_);
return v___x_3002_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3(uint8_t v_descend_3003_, lean_object* v_e_3004_, lean_object* v_fvars_3005_, uint8_t v___x_3006_, uint8_t v_topLevel_3007_, uint8_t v___y_3008_, lean_object* v_____r_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_){
_start:
{
lean_object* v_k_3019_; 
switch(lean_ptr_tag(v_e_3004_))
{
case 5:
{
lean_object* v___x_3022_; lean_object* v___y_3024_; uint8_t v___x_3026_; 
v___x_3022_ = l_Lean_Expr_getAppFn(v_e_3004_);
v___x_3026_ = l_Lean_Expr_isApp(v_e_3004_);
if (v___x_3026_ == 0)
{
lean_object* v___x_3027_; 
v___x_3027_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0));
v___y_3024_ = v___x_3027_;
goto v___jp_3023_;
}
else
{
lean_object* v___x_3028_; lean_object* v___x_3029_; 
v___x_3028_ = l_Lean_Expr_getAppNumArgs(v_e_3004_);
v___x_3029_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3028_, v_e_3004_);
lean_dec(v___x_3028_);
v___y_3024_ = v___x_3029_;
goto v___jp_3023_;
}
v___jp_3023_:
{
lean_object* v___x_3025_; 
v___x_3025_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp___boxed), 11, 3);
lean_closure_set(v___x_3025_, 0, v_fvars_3005_);
lean_closure_set(v___x_3025_, 1, v___x_3022_);
lean_closure_set(v___x_3025_, 2, v___y_3024_);
v_k_3019_ = v___x_3025_;
goto v___jp_3018_;
}
}
case 6:
{
lean_object* v_binderName_3030_; lean_object* v_binderType_3031_; lean_object* v_body_3032_; uint8_t v_binderInfo_3033_; lean_object* v___x_3034_; lean_object* v___f_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; 
v_binderName_3030_ = lean_ctor_get(v_e_3004_, 0);
v_binderType_3031_ = lean_ctor_get(v_e_3004_, 1);
v_body_3032_ = lean_ctor_get(v_e_3004_, 2);
v_binderInfo_3033_ = lean_ctor_get_uint8(v_e_3004_, sizeof(void*)*3 + 8);
v___x_3034_ = lean_box(v_binderInfo_3033_);
lean_inc_ref(v_e_3004_);
lean_inc_ref_n(v_body_3032_, 2);
lean_inc_n(v_binderName_3030_, 2);
lean_inc_ref_n(v_binderType_3031_, 2);
v___f_3035_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__0___boxed), 7, 5);
lean_closure_set(v___f_3035_, 0, v_binderType_3031_);
lean_closure_set(v___f_3035_, 1, v_binderName_3030_);
lean_closure_set(v___f_3035_, 2, v___x_3034_);
lean_closure_set(v___f_3035_, 3, v_body_3032_);
lean_closure_set(v___f_3035_, 4, v_e_3004_);
v___x_3036_ = lean_box(v_binderInfo_3033_);
v___x_3037_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed), 14, 6);
lean_closure_set(v___x_3037_, 0, v_fvars_3005_);
lean_closure_set(v___x_3037_, 1, v_binderName_3030_);
lean_closure_set(v___x_3037_, 2, v_binderType_3031_);
lean_closure_set(v___x_3037_, 3, v_body_3032_);
lean_closure_set(v___x_3037_, 4, v___x_3036_);
lean_closure_set(v___x_3037_, 5, v___f_3035_);
v_k_3019_ = v___x_3037_;
goto v___jp_3018_;
}
case 7:
{
lean_object* v_binderName_3038_; lean_object* v_binderType_3039_; lean_object* v_body_3040_; uint8_t v_binderInfo_3041_; lean_object* v___x_3042_; lean_object* v___f_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; 
v_binderName_3038_ = lean_ctor_get(v_e_3004_, 0);
v_binderType_3039_ = lean_ctor_get(v_e_3004_, 1);
v_body_3040_ = lean_ctor_get(v_e_3004_, 2);
v_binderInfo_3041_ = lean_ctor_get_uint8(v_e_3004_, sizeof(void*)*3 + 8);
v___x_3042_ = lean_box(v_binderInfo_3041_);
lean_inc_ref(v_e_3004_);
lean_inc_ref_n(v_body_3040_, 2);
lean_inc_n(v_binderName_3038_, 2);
lean_inc_ref_n(v_binderType_3039_, 2);
v___f_3043_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__1___boxed), 7, 5);
lean_closure_set(v___f_3043_, 0, v_binderType_3039_);
lean_closure_set(v___f_3043_, 1, v_binderName_3038_);
lean_closure_set(v___f_3043_, 2, v___x_3042_);
lean_closure_set(v___f_3043_, 3, v_body_3040_);
lean_closure_set(v___f_3043_, 4, v_e_3004_);
v___x_3044_ = lean_box(v_binderInfo_3041_);
v___x_3045_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed), 14, 6);
lean_closure_set(v___x_3045_, 0, v_fvars_3005_);
lean_closure_set(v___x_3045_, 1, v_binderName_3038_);
lean_closure_set(v___x_3045_, 2, v_binderType_3039_);
lean_closure_set(v___x_3045_, 3, v_body_3040_);
lean_closure_set(v___x_3045_, 4, v___x_3044_);
lean_closure_set(v___x_3045_, 5, v___f_3043_);
v_k_3019_ = v___x_3045_;
goto v___jp_3018_;
}
case 8:
{
uint8_t v_nondep_3046_; 
v_nondep_3046_ = lean_ctor_get_uint8(v_e_3004_, sizeof(void*)*4 + 8);
if (v_nondep_3046_ == 0)
{
lean_object* v_declName_3047_; lean_object* v_type_3048_; lean_object* v_value_3049_; lean_object* v_body_3050_; lean_object* v___x_3051_; 
v_declName_3047_ = lean_ctor_get(v_e_3004_, 0);
lean_inc(v_declName_3047_);
v_type_3048_ = lean_ctor_get(v_e_3004_, 1);
lean_inc_ref(v_type_3048_);
v_value_3049_ = lean_ctor_get(v_e_3004_, 2);
lean_inc_ref(v_value_3049_);
v_body_3050_ = lean_ctor_get(v_e_3004_, 3);
lean_inc_ref(v_body_3050_);
v___x_3051_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_3005_, v_e_3004_, v___x_3006_, v_declName_3047_, v_type_3048_, v_value_3049_, v_body_3050_, v_topLevel_3007_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_);
return v___x_3051_;
}
else
{
lean_object* v_declName_3052_; lean_object* v_type_3053_; lean_object* v_value_3054_; lean_object* v_body_3055_; lean_object* v___x_3056_; 
v_declName_3052_ = lean_ctor_get(v_e_3004_, 0);
lean_inc(v_declName_3052_);
v_type_3053_ = lean_ctor_get(v_e_3004_, 1);
lean_inc_ref(v_type_3053_);
v_value_3054_ = lean_ctor_get(v_e_3004_, 2);
lean_inc_ref(v_value_3054_);
v_body_3055_ = lean_ctor_get(v_e_3004_, 3);
lean_inc_ref(v_body_3055_);
v___x_3056_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_3005_, v_e_3004_, v___y_3008_, v_declName_3052_, v_type_3053_, v_value_3054_, v_body_3055_, v_topLevel_3007_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_);
return v___x_3056_;
}
}
case 10:
{
lean_object* v_data_3057_; lean_object* v_expr_3058_; lean_object* v___x_3059_; 
v_data_3057_ = lean_ctor_get(v_e_3004_, 0);
v_expr_3058_ = lean_ctor_get(v_e_3004_, 1);
lean_inc_ref(v_expr_3058_);
v___x_3059_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_3005_, v_expr_3058_, v_topLevel_3007_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_);
if (lean_ptr_tag(v___x_3059_) == 0)
{
lean_object* v_a_3060_; lean_object* v___x_3062_; uint8_t v_isShared_3063_; uint8_t v_isSharedCheck_3074_; 
v_a_3060_ = lean_ctor_get(v___x_3059_, 0);
v_isSharedCheck_3074_ = !lean_is_exclusive(v___x_3059_);
if (v_isSharedCheck_3074_ == 0)
{
v___x_3062_ = v___x_3059_;
v_isShared_3063_ = v_isSharedCheck_3074_;
goto v_resetjp_3061_;
}
else
{
lean_inc(v_a_3060_);
lean_dec(v___x_3059_);
v___x_3062_ = lean_box(0);
v_isShared_3063_ = v_isSharedCheck_3074_;
goto v_resetjp_3061_;
}
v_resetjp_3061_:
{
size_t v___x_3064_; size_t v___x_3065_; uint8_t v___x_3066_; 
v___x_3064_ = lean_ptr_addr(v_expr_3058_);
v___x_3065_ = lean_ptr_addr(v_a_3060_);
v___x_3066_ = lean_usize_dec_eq(v___x_3064_, v___x_3065_);
if (v___x_3066_ == 0)
{
lean_object* v___x_3067_; lean_object* v___x_3069_; 
lean_inc(v_data_3057_);
lean_dec_ref_known(v_e_3004_, 2);
v___x_3067_ = l_Lean_Expr_mdata___override(v_data_3057_, v_a_3060_);
if (v_isShared_3063_ == 0)
{
lean_ctor_set(v___x_3062_, 0, v___x_3067_);
v___x_3069_ = v___x_3062_;
goto v_reusejp_3068_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v___x_3067_);
v___x_3069_ = v_reuseFailAlloc_3070_;
goto v_reusejp_3068_;
}
v_reusejp_3068_:
{
return v___x_3069_;
}
}
else
{
lean_object* v___x_3072_; 
lean_dec(v_a_3060_);
if (v_isShared_3063_ == 0)
{
lean_ctor_set(v___x_3062_, 0, v_e_3004_);
v___x_3072_ = v___x_3062_;
goto v_reusejp_3071_;
}
else
{
lean_object* v_reuseFailAlloc_3073_; 
v_reuseFailAlloc_3073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3073_, 0, v_e_3004_);
v___x_3072_ = v_reuseFailAlloc_3073_;
goto v_reusejp_3071_;
}
v_reusejp_3071_:
{
return v___x_3072_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3004_, 2);
return v___x_3059_;
}
}
case 11:
{
lean_object* v_typeName_3075_; lean_object* v_idx_3076_; lean_object* v_struct_3077_; lean_object* v___x_3078_; lean_object* v___f_3079_; 
v_typeName_3075_ = lean_ctor_get(v_e_3004_, 0);
v_idx_3076_ = lean_ctor_get(v_e_3004_, 1);
v_struct_3077_ = lean_ctor_get(v_e_3004_, 2);
v___x_3078_ = lean_box(v___y_3008_);
lean_inc_ref(v_e_3004_);
lean_inc(v_idx_3076_);
lean_inc(v_typeName_3075_);
lean_inc_ref(v_struct_3077_);
v___f_3079_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__2___boxed), 14, 6);
lean_closure_set(v___f_3079_, 0, v_fvars_3005_);
lean_closure_set(v___f_3079_, 1, v_struct_3077_);
lean_closure_set(v___f_3079_, 2, v___x_3078_);
lean_closure_set(v___f_3079_, 3, v_typeName_3075_);
lean_closure_set(v___f_3079_, 4, v_idx_3076_);
lean_closure_set(v___f_3079_, 5, v_e_3004_);
v_k_3019_ = v___f_3079_;
goto v___jp_3018_;
}
default: 
{
lean_object* v___x_3080_; lean_object* v___x_3081_; 
lean_dec(v_fvars_3005_);
lean_dec_ref(v_e_3004_);
v___x_3080_ = lean_obj_once(&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4, &l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4_once, _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4);
v___x_3081_ = l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(v___x_3080_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_);
return v___x_3081_;
}
}
v___jp_3018_:
{
if (v_descend_3003_ == 0)
{
lean_object* v___x_3020_; 
lean_dec_ref(v_k_3019_);
v___x_3020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3020_, 0, v_e_3004_);
return v___x_3020_;
}
else
{
lean_object* v___x_3021_; 
lean_dec_ref(v_e_3004_);
lean_inc(v___y_3016_);
lean_inc_ref(v___y_3015_);
lean_inc(v___y_3014_);
lean_inc_ref(v___y_3013_);
lean_inc(v___y_3012_);
lean_inc(v___y_3011_);
lean_inc_ref(v___y_3010_);
v___x_3021_ = lean_apply_8(v_k_3019_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_, lean_box(0));
return v___x_3021_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___boxed(lean_object* v_descend_3082_, lean_object* v_e_3083_, lean_object* v_fvars_3084_, lean_object* v___x_3085_, lean_object* v_topLevel_3086_, lean_object* v___y_3087_, lean_object* v_____r_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_, lean_object* v___y_3096_){
_start:
{
uint8_t v_descend_boxed_3097_; uint8_t v___x_38295__boxed_3098_; uint8_t v_topLevel_boxed_3099_; uint8_t v___y_38296__boxed_3100_; lean_object* v_res_3101_; 
v_descend_boxed_3097_ = lean_unbox(v_descend_3082_);
v___x_38295__boxed_3098_ = lean_unbox(v___x_3085_);
v_topLevel_boxed_3099_ = lean_unbox(v_topLevel_3086_);
v___y_38296__boxed_3100_ = lean_unbox(v___y_3087_);
v_res_3101_ = l_Lean_Meta_ExtractLets_extractCore___lam__3(v_descend_boxed_3097_, v_e_3083_, v_fvars_3084_, v___x_38295__boxed_3098_, v_topLevel_boxed_3099_, v___y_38296__boxed_3100_, v_____r_3088_, v___y_3089_, v___y_3090_, v___y_3091_, v___y_3092_, v___y_3093_, v___y_3094_, v___y_3095_);
lean_dec(v___y_3095_);
lean_dec_ref(v___y_3094_);
lean_dec(v___y_3093_);
lean_dec_ref(v___y_3092_);
lean_dec(v___y_3091_);
lean_dec(v___y_3090_);
lean_dec_ref(v___y_3089_);
return v_res_3101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore(lean_object* v_fvars_3102_, lean_object* v_e_3103_, uint8_t v_topLevel_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_, lean_object* v_a_3110_, lean_object* v_a_3111_){
_start:
{
lean_object* v___y_3114_; lean_object* v_a_3115_; lean_object* v___y_3121_; lean_object* v___y_3122_; lean_object* v___y_3125_; lean_object* v___y_3126_; uint8_t v___x_3129_; 
v___x_3129_ = l_Lean_Expr_isAtomic(v_e_3103_);
if (v___x_3129_ == 0)
{
uint8_t v_proofs_3130_; uint8_t v_types_3131_; uint8_t v_descend_3132_; lean_object* v___y_3134_; lean_object* v___y_3135_; uint8_t v___y_3152_; 
v_proofs_3130_ = lean_ctor_get_uint8(v_a_3105_, 0);
v_types_3131_ = lean_ctor_get_uint8(v_a_3105_, 1);
v_descend_3132_ = lean_ctor_get_uint8(v_a_3105_, 3);
if (v_descend_3132_ == 0)
{
if (v_topLevel_3104_ == 0)
{
lean_object* v___x_3175_; 
lean_dec(v_fvars_3102_);
v___x_3175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3175_, 0, v_e_3103_);
return v___x_3175_;
}
else
{
v___y_3152_ = v___x_3129_;
goto v___jp_3151_;
}
}
else
{
v___y_3152_ = v___x_3129_;
goto v___jp_3151_;
}
v___jp_3133_:
{
if (v_proofs_3130_ == 0)
{
lean_object* v___x_3136_; 
lean_inc_ref(v_e_3103_);
v___x_3136_ = l_Lean_Meta_isProof(v_e_3103_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
if (lean_ptr_tag(v___x_3136_) == 0)
{
lean_object* v_a_3137_; uint8_t v___x_3138_; 
v_a_3137_ = lean_ctor_get(v___x_3136_, 0);
lean_inc(v_a_3137_);
lean_dec_ref_known(v___x_3136_, 1);
v___x_3138_ = lean_unbox(v_a_3137_);
lean_dec(v_a_3137_);
if (v___x_3138_ == 0)
{
lean_object* v___x_3139_; lean_object* v___x_3140_; 
lean_dec_ref(v_e_3103_);
v___x_3139_ = lean_box(0);
lean_inc(v_a_3111_);
lean_inc_ref(v_a_3110_);
lean_inc(v_a_3109_);
lean_inc_ref(v_a_3108_);
lean_inc(v_a_3107_);
lean_inc(v_a_3106_);
lean_inc_ref(v_a_3105_);
v___x_3140_ = lean_apply_9(v___y_3134_, v___x_3139_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_, lean_box(0));
v___y_3121_ = v___y_3135_;
v___y_3122_ = v___x_3140_;
goto v___jp_3120_;
}
else
{
lean_dec_ref(v___y_3134_);
v___y_3114_ = v___y_3135_;
v_a_3115_ = v_e_3103_;
goto v___jp_3113_;
}
}
else
{
lean_object* v_a_3141_; lean_object* v___x_3143_; uint8_t v_isShared_3144_; uint8_t v_isSharedCheck_3148_; 
lean_dec_ref(v___y_3135_);
lean_dec_ref(v___y_3134_);
lean_dec_ref(v_e_3103_);
v_a_3141_ = lean_ctor_get(v___x_3136_, 0);
v_isSharedCheck_3148_ = !lean_is_exclusive(v___x_3136_);
if (v_isSharedCheck_3148_ == 0)
{
v___x_3143_ = v___x_3136_;
v_isShared_3144_ = v_isSharedCheck_3148_;
goto v_resetjp_3142_;
}
else
{
lean_inc(v_a_3141_);
lean_dec(v___x_3136_);
v___x_3143_ = lean_box(0);
v_isShared_3144_ = v_isSharedCheck_3148_;
goto v_resetjp_3142_;
}
v_resetjp_3142_:
{
lean_object* v___x_3146_; 
if (v_isShared_3144_ == 0)
{
v___x_3146_ = v___x_3143_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3147_; 
v_reuseFailAlloc_3147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3147_, 0, v_a_3141_);
v___x_3146_ = v_reuseFailAlloc_3147_;
goto v_reusejp_3145_;
}
v_reusejp_3145_:
{
return v___x_3146_;
}
}
}
}
else
{
lean_object* v___x_3149_; lean_object* v___x_3150_; 
lean_dec_ref(v_e_3103_);
v___x_3149_ = lean_box(0);
lean_inc(v_a_3111_);
lean_inc_ref(v_a_3110_);
lean_inc(v_a_3109_);
lean_inc_ref(v_a_3108_);
lean_inc(v_a_3107_);
lean_inc(v_a_3106_);
lean_inc_ref(v_a_3105_);
v___x_3150_ = lean_apply_9(v___y_3134_, v___x_3149_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_, lean_box(0));
v___y_3121_ = v___y_3135_;
v___y_3122_ = v___x_3150_;
goto v___jp_3120_;
}
}
v___jp_3151_:
{
lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; 
v___x_3153_ = lean_box(v_topLevel_3104_);
lean_inc_ref(v_e_3103_);
v___x_3154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3154_, 0, v___x_3153_);
lean_ctor_set(v___x_3154_, 1, v_e_3103_);
v___x_3155_ = lean_st_ref_get(v_a_3106_);
v___x_3156_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v___x_3155_, v___x_3154_);
lean_dec(v___x_3155_);
if (!lean_is_scalar(v___x_3156_))
{
lean_object* v_val_3167_; lean_object* v___x_3169_; uint8_t v_isShared_3170_; uint8_t v_isSharedCheck_3174_; 
lean_dec_ref_known(v___x_3154_, 2);
lean_dec_ref(v_e_3103_);
lean_dec(v_fvars_3102_);
v_val_3167_ = lean_ctor_get(v___x_3156_, 0);
v_isSharedCheck_3174_ = !lean_is_exclusive(v___x_3156_);
if (v_isSharedCheck_3174_ == 0)
{
v___x_3169_ = v___x_3156_;
v_isShared_3170_ = v_isSharedCheck_3174_;
goto v_resetjp_3168_;
}
else
{
lean_inc(v_val_3167_);
lean_dec(v___x_3156_);
v___x_3169_ = lean_box(0);
v_isShared_3170_ = v_isSharedCheck_3174_;
goto v_resetjp_3168_;
}
v_resetjp_3168_:
{
lean_object* v___x_3172_; 
if (v_isShared_3170_ == 0)
{
lean_ctor_set_tag(v___x_3169_, 0);
v___x_3172_ = v___x_3169_;
goto v_reusejp_3171_;
}
else
{
lean_object* v_reuseFailAlloc_3173_; 
v_reuseFailAlloc_3173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3173_, 0, v_val_3167_);
v___x_3172_ = v_reuseFailAlloc_3173_;
goto v_reusejp_3171_;
}
v_reusejp_3171_:
{
return v___x_3172_;
}
}
}
else
{
uint8_t v___x_3157_; 
v___x_3157_ = l_Lean_Meta_ExtractLets_containsLet(v_e_3103_);
if (v___x_3157_ == 0)
{
lean_dec(v_fvars_3102_);
v___y_3114_ = v___x_3154_;
v_a_3115_ = v_e_3103_;
goto v___jp_3113_;
}
else
{
lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___f_3162_; lean_object* v___x_3163_; lean_object* v___f_3164_; 
v___x_3158_ = lean_box(v_descend_3132_);
v___x_3159_ = lean_box(v___x_3157_);
v___x_3160_ = lean_box(v_topLevel_3104_);
v___x_3161_ = lean_box(v___y_3152_);
lean_inc_ref_n(v_e_3103_, 2);
v___f_3162_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___boxed), 15, 6);
lean_closure_set(v___f_3162_, 0, v___x_3158_);
lean_closure_set(v___f_3162_, 1, v_e_3103_);
lean_closure_set(v___f_3162_, 2, v_fvars_3102_);
lean_closure_set(v___f_3162_, 3, v___x_3159_);
lean_closure_set(v___f_3162_, 4, v___x_3160_);
lean_closure_set(v___f_3162_, 5, v___x_3161_);
v___x_3163_ = lean_box(v_types_3131_);
lean_inc_ref(v___f_3162_);
v___f_3164_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__4___boxed), 12, 3);
lean_closure_set(v___f_3164_, 0, v___x_3163_);
lean_closure_set(v___f_3164_, 1, v_e_3103_);
lean_closure_set(v___f_3164_, 2, v___f_3162_);
if (v_topLevel_3104_ == 0)
{
lean_dec_ref(v___f_3162_);
v___y_3134_ = v___f_3164_;
v___y_3135_ = v___x_3154_;
goto v___jp_3133_;
}
else
{
uint8_t v___x_3165_; 
v___x_3165_ = l_Lean_Expr_isLet(v_e_3103_);
if (v___x_3165_ == 0)
{
uint8_t v___x_3166_; 
v___x_3166_ = l_Lean_Expr_isMData(v_e_3103_);
if (v___x_3166_ == 0)
{
lean_dec_ref(v___f_3162_);
v___y_3134_ = v___f_3164_;
v___y_3135_ = v___x_3154_;
goto v___jp_3133_;
}
else
{
lean_dec_ref(v___f_3164_);
lean_dec_ref(v_e_3103_);
v___y_3125_ = v___x_3154_;
v___y_3126_ = v___f_3162_;
goto v___jp_3124_;
}
}
else
{
lean_dec_ref(v___f_3164_);
lean_dec_ref(v_e_3103_);
v___y_3125_ = v___x_3154_;
v___y_3126_ = v___f_3162_;
goto v___jp_3124_;
}
}
}
}
}
}
else
{
lean_object* v___x_3176_; 
lean_dec(v_fvars_3102_);
v___x_3176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3176_, 0, v_e_3103_);
return v___x_3176_;
}
v___jp_3113_:
{
lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; 
v___x_3116_ = lean_st_ref_take(v_a_3106_);
lean_inc_ref(v_a_3115_);
v___x_3117_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(v___x_3116_, v___y_3114_, v_a_3115_);
v___x_3118_ = lean_st_ref_put(v_a_3106_, v___x_3117_);
v___x_3119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3119_, 0, v_a_3115_);
return v___x_3119_;
}
v___jp_3120_:
{
if (lean_ptr_tag(v___y_3122_) == 0)
{
lean_object* v_a_3123_; 
v_a_3123_ = lean_ctor_get(v___y_3122_, 0);
lean_inc(v_a_3123_);
lean_dec_ref_known(v___y_3122_, 1);
v___y_3114_ = v___y_3121_;
v_a_3115_ = v_a_3123_;
goto v___jp_3113_;
}
else
{
lean_dec_ref(v___y_3121_);
return v___y_3122_;
}
}
v___jp_3124_:
{
lean_object* v___x_3127_; lean_object* v___x_3128_; 
v___x_3127_ = lean_box(0);
lean_inc(v_a_3111_);
lean_inc_ref(v_a_3110_);
lean_inc(v_a_3109_);
lean_inc_ref(v_a_3108_);
lean_inc(v_a_3107_);
lean_inc(v_a_3106_);
lean_inc_ref(v_a_3105_);
v___x_3128_ = lean_apply_9(v___y_3126_, v___x_3127_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_, lean_box(0));
v___y_3121_ = v___y_3125_;
v___y_3122_ = v___x_3128_;
goto v___jp_3120_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__2(lean_object* v_fvars_3177_, lean_object* v_struct_3178_, uint8_t v___y_3179_, lean_object* v_typeName_3180_, lean_object* v_idx_3181_, lean_object* v_e_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_){
_start:
{
lean_object* v___x_3191_; 
lean_inc_ref(v_struct_3178_);
v___x_3191_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_3177_, v_struct_3178_, v___y_3179_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_);
if (lean_ptr_tag(v___x_3191_) == 0)
{
lean_object* v_a_3192_; lean_object* v___x_3194_; uint8_t v_isShared_3195_; uint8_t v_isSharedCheck_3206_; 
v_a_3192_ = lean_ctor_get(v___x_3191_, 0);
v_isSharedCheck_3206_ = !lean_is_exclusive(v___x_3191_);
if (v_isSharedCheck_3206_ == 0)
{
v___x_3194_ = v___x_3191_;
v_isShared_3195_ = v_isSharedCheck_3206_;
goto v_resetjp_3193_;
}
else
{
lean_inc(v_a_3192_);
lean_dec(v___x_3191_);
v___x_3194_ = lean_box(0);
v_isShared_3195_ = v_isSharedCheck_3206_;
goto v_resetjp_3193_;
}
v_resetjp_3193_:
{
size_t v___x_3196_; size_t v___x_3197_; uint8_t v___x_3198_; 
v___x_3196_ = lean_ptr_addr(v_struct_3178_);
lean_dec_ref(v_struct_3178_);
v___x_3197_ = lean_ptr_addr(v_a_3192_);
v___x_3198_ = lean_usize_dec_eq(v___x_3196_, v___x_3197_);
if (v___x_3198_ == 0)
{
lean_object* v___x_3199_; lean_object* v___x_3201_; 
lean_dec_ref(v_e_3182_);
v___x_3199_ = l_Lean_Expr_proj___override(v_typeName_3180_, v_idx_3181_, v_a_3192_);
if (v_isShared_3195_ == 0)
{
lean_ctor_set(v___x_3194_, 0, v___x_3199_);
v___x_3201_ = v___x_3194_;
goto v_reusejp_3200_;
}
else
{
lean_object* v_reuseFailAlloc_3202_; 
v_reuseFailAlloc_3202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3202_, 0, v___x_3199_);
v___x_3201_ = v_reuseFailAlloc_3202_;
goto v_reusejp_3200_;
}
v_reusejp_3200_:
{
return v___x_3201_;
}
}
else
{
lean_object* v___x_3204_; 
lean_dec(v_a_3192_);
lean_dec(v_idx_3181_);
lean_dec(v_typeName_3180_);
if (v_isShared_3195_ == 0)
{
lean_ctor_set(v___x_3194_, 0, v_e_3182_);
v___x_3204_ = v___x_3194_;
goto v_reusejp_3203_;
}
else
{
lean_object* v_reuseFailAlloc_3205_; 
v_reuseFailAlloc_3205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3205_, 0, v_e_3182_);
v___x_3204_ = v_reuseFailAlloc_3205_;
goto v_reusejp_3203_;
}
v_reusejp_3203_:
{
return v___x_3204_;
}
}
}
}
else
{
lean_dec_ref(v_e_3182_);
lean_dec(v_idx_3181_);
lean_dec(v_typeName_3180_);
lean_dec_ref(v_struct_3178_);
return v___x_3191_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7___boxed(lean_object* v_fvars_3207_, lean_object* v_sz_3208_, lean_object* v_i_3209_, lean_object* v_bs_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_){
_start:
{
size_t v_sz_boxed_3219_; size_t v_i_boxed_3220_; lean_object* v_res_3221_; 
v_sz_boxed_3219_ = lean_unbox_usize(v_sz_3208_);
lean_dec(v_sz_3208_);
v_i_boxed_3220_ = lean_unbox_usize(v_i_3209_);
lean_dec(v_i_3209_);
v_res_3221_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(v_fvars_3207_, v_sz_boxed_3219_, v_i_boxed_3220_, v_bs_3210_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_);
lean_dec(v___y_3217_);
lean_dec_ref(v___y_3216_);
lean_dec(v___y_3215_);
lean_dec_ref(v___y_3214_);
lean_dec(v___y_3213_);
lean_dec(v___y_3212_);
lean_dec_ref(v___y_3211_);
return v_res_3221_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg___boxed(lean_object* v_upperBound_3222_, lean_object* v_fst_3223_, lean_object* v_fvars_3224_, lean_object* v_a_3225_, lean_object* v_b_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_){
_start:
{
lean_object* v_res_3235_; 
v_res_3235_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(v_upperBound_3222_, v_fst_3223_, v_fvars_3224_, v_a_3225_, v_b_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_, v___y_3233_);
lean_dec(v___y_3233_);
lean_dec_ref(v___y_3232_);
lean_dec(v___y_3231_);
lean_dec_ref(v___y_3230_);
lean_dec(v___y_3229_);
lean_dec(v___y_3228_);
lean_dec_ref(v___y_3227_);
lean_dec_ref(v_fst_3223_);
lean_dec(v_upperBound_3222_);
return v_res_3235_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___boxed(lean_object* v_fvars_3236_, lean_object* v_e_3237_, lean_object* v_isLet_3238_, lean_object* v_n_3239_, lean_object* v_t_3240_, lean_object* v_v_3241_, lean_object* v_b_3242_, lean_object* v_topLevel_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_, lean_object* v_a_3247_, lean_object* v_a_3248_, lean_object* v_a_3249_, lean_object* v_a_3250_, lean_object* v_a_3251_){
_start:
{
uint8_t v_isLet_boxed_3252_; uint8_t v_topLevel_boxed_3253_; lean_object* v_res_3254_; 
v_isLet_boxed_3252_ = lean_unbox(v_isLet_3238_);
v_topLevel_boxed_3253_ = lean_unbox(v_topLevel_3243_);
v_res_3254_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_3236_, v_e_3237_, v_isLet_boxed_3252_, v_n_3239_, v_t_3240_, v_v_3241_, v_b_3242_, v_topLevel_boxed_3253_, v_a_3244_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_);
lean_dec(v_a_3250_);
lean_dec_ref(v_a_3249_);
lean_dec(v_a_3248_);
lean_dec_ref(v_a_3247_);
lean_dec(v_a_3246_);
lean_dec(v_a_3245_);
lean_dec_ref(v_a_3244_);
return v_res_3254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10(lean_object* v_00_u03b1_3255_, lean_object* v_name_3256_, lean_object* v_type_3257_, lean_object* v_val_3258_, lean_object* v_k_3259_, uint8_t v_nondep_3260_, uint8_t v_kind_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_){
_start:
{
lean_object* v___x_3270_; 
v___x_3270_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v_name_3256_, v_type_3257_, v_val_3258_, v_k_3259_, v_nondep_3260_, v_kind_3261_, v___y_3262_, v___y_3263_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_);
return v___x_3270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___boxed(lean_object* v_00_u03b1_3271_, lean_object* v_name_3272_, lean_object* v_type_3273_, lean_object* v_val_3274_, lean_object* v_k_3275_, lean_object* v_nondep_3276_, lean_object* v_kind_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_){
_start:
{
uint8_t v_nondep_boxed_3286_; uint8_t v_kind_boxed_3287_; lean_object* v_res_3288_; 
v_nondep_boxed_3286_ = lean_unbox(v_nondep_3276_);
v_kind_boxed_3287_ = lean_unbox(v_kind_3277_);
v_res_3288_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10(v_00_u03b1_3271_, v_name_3272_, v_type_3273_, v_val_3274_, v_k_3275_, v_nondep_boxed_3286_, v_kind_boxed_3287_, v___y_3278_, v___y_3279_, v___y_3280_, v___y_3281_, v___y_3282_, v___y_3283_, v___y_3284_);
lean_dec(v___y_3284_);
lean_dec_ref(v___y_3283_);
lean_dec(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec(v___y_3279_);
lean_dec_ref(v___y_3278_);
return v_res_3288_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2(lean_object* v_00_u03b2_3289_, lean_object* v_m_3290_, lean_object* v_a_3291_, lean_object* v_b_3292_){
_start:
{
lean_object* v___x_3293_; 
v___x_3293_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(v_m_3290_, v_a_3291_, v_b_3292_);
return v___x_3293_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3(lean_object* v_00_u03b2_3294_, lean_object* v_m_3295_, lean_object* v_a_3296_){
_start:
{
lean_object* v___x_3297_; 
v___x_3297_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v_m_3295_, v_a_3296_);
return v___x_3297_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___boxed(lean_object* v_00_u03b2_3298_, lean_object* v_m_3299_, lean_object* v_a_3300_){
_start:
{
lean_object* v_res_3301_; 
v_res_3301_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3(v_00_u03b2_3298_, v_m_3299_, v_a_3300_);
lean_dec_ref(v_a_3300_);
lean_dec_ref(v_m_3299_);
return v_res_3301_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6(lean_object* v_upperBound_3302_, lean_object* v_fst_3303_, lean_object* v_fvars_3304_, lean_object* v_inst_3305_, lean_object* v_R_3306_, lean_object* v_a_3307_, lean_object* v_b_3308_, lean_object* v_c_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_){
_start:
{
lean_object* v___x_3318_; 
v___x_3318_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(v_upperBound_3302_, v_fst_3303_, v_fvars_3304_, v_a_3307_, v_b_3308_, v___y_3310_, v___y_3311_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_);
return v___x_3318_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___boxed(lean_object* v_upperBound_3319_, lean_object* v_fst_3320_, lean_object* v_fvars_3321_, lean_object* v_inst_3322_, lean_object* v_R_3323_, lean_object* v_a_3324_, lean_object* v_b_3325_, lean_object* v_c_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_){
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6(v_upperBound_3319_, v_fst_3320_, v_fvars_3321_, v_inst_3322_, v_R_3323_, v_a_3324_, v_b_3325_, v_c_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_);
lean_dec(v___y_3333_);
lean_dec_ref(v___y_3332_);
lean_dec(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec(v___y_3328_);
lean_dec_ref(v___y_3327_);
lean_dec_ref(v_fst_3320_);
lean_dec(v_upperBound_3319_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11(lean_object* v_00_u03b2_3336_, lean_object* v_m_3337_, lean_object* v_a_3338_){
_start:
{
lean_object* v___x_3339_; 
v___x_3339_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_m_3337_, v_a_3338_);
return v___x_3339_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___boxed(lean_object* v_00_u03b2_3340_, lean_object* v_m_3341_, lean_object* v_a_3342_){
_start:
{
lean_object* v_res_3343_; 
v_res_3343_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11(v_00_u03b2_3340_, v_m_3341_, v_a_3342_);
lean_dec_ref(v_a_3342_);
lean_dec_ref(v_m_3341_);
return v_res_3343_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2(lean_object* v_00_u03b2_3344_, lean_object* v_a_3345_, lean_object* v_x_3346_){
_start:
{
uint8_t v___x_3347_; 
v___x_3347_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_3345_, v_x_3346_);
return v___x_3347_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___boxed(lean_object* v_00_u03b2_3348_, lean_object* v_a_3349_, lean_object* v_x_3350_){
_start:
{
uint8_t v_res_3351_; lean_object* v_r_3352_; 
v_res_3351_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2(v_00_u03b2_3348_, v_a_3349_, v_x_3350_);
lean_dec(v_x_3350_);
lean_dec_ref(v_a_3349_);
v_r_3352_ = lean_box(v_res_3351_);
return v_r_3352_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3(lean_object* v_00_u03b2_3353_, lean_object* v_data_3354_){
_start:
{
lean_object* v___x_3355_; 
v___x_3355_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(v_data_3354_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4(lean_object* v_00_u03b2_3356_, lean_object* v_a_3357_, lean_object* v_b_3358_, lean_object* v_x_3359_){
_start:
{
lean_object* v___x_3360_; 
v___x_3360_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_3357_, v_b_3358_, v_x_3359_);
return v___x_3360_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6(lean_object* v_00_u03b2_3361_, lean_object* v_a_3362_, lean_object* v_x_3363_){
_start:
{
lean_object* v___x_3364_; 
v___x_3364_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_3362_, v_x_3363_);
return v___x_3364_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___boxed(lean_object* v_00_u03b2_3365_, lean_object* v_a_3366_, lean_object* v_x_3367_){
_start:
{
lean_object* v_res_3368_; 
v_res_3368_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6(v_00_u03b2_3365_, v_a_3366_, v_x_3367_);
lean_dec(v_x_3367_);
lean_dec_ref(v_a_3366_);
return v_res_3368_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15(lean_object* v_00_u03b2_3369_, lean_object* v_a_3370_, lean_object* v_x_3371_){
_start:
{
lean_object* v___x_3372_; 
v___x_3372_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_3370_, v_x_3371_);
return v___x_3372_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___boxed(lean_object* v_00_u03b2_3373_, lean_object* v_a_3374_, lean_object* v_x_3375_){
_start:
{
lean_object* v_res_3376_; 
v_res_3376_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15(v_00_u03b2_3373_, v_a_3374_, v_x_3375_);
lean_dec(v_x_3375_);
lean_dec_ref(v_a_3374_);
return v_res_3376_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9(lean_object* v_00_u03b2_3377_, lean_object* v_i_3378_, lean_object* v_source_3379_, lean_object* v_target_3380_){
_start:
{
lean_object* v___x_3381_; 
v___x_3381_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(v_i_3378_, v_source_3379_, v_target_3380_);
return v___x_3381_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14(lean_object* v_00_u03b2_3382_, lean_object* v_x_3383_, lean_object* v_x_3384_){
_start:
{
lean_object* v___x_3385_; 
v___x_3385_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(v_x_3383_, v_x_3384_);
return v___x_3385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractTopLevel(lean_object* v_e_3386_, lean_object* v_a_3387_, lean_object* v_a_3388_, lean_object* v_a_3389_, lean_object* v_a_3390_, lean_object* v_a_3391_, lean_object* v_a_3392_, lean_object* v_a_3393_){
_start:
{
lean_object* v___x_3395_; lean_object* v_a_3396_; lean_object* v___x_3397_; uint8_t v___x_3398_; lean_object* v___x_3399_; 
v___x_3395_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_3386_, v_a_3391_);
v_a_3396_ = lean_ctor_get(v___x_3395_, 0);
lean_inc(v_a_3396_);
lean_dec_ref(v___x_3395_);
v___x_3397_ = lean_box(0);
v___x_3398_ = 1;
v___x_3399_ = l_Lean_Meta_ExtractLets_extractCore(v___x_3397_, v_a_3396_, v___x_3398_, v_a_3387_, v_a_3388_, v_a_3389_, v_a_3390_, v_a_3391_, v_a_3392_, v_a_3393_);
return v___x_3399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractTopLevel___boxed(lean_object* v_e_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_, lean_object* v_a_3407_, lean_object* v_a_3408_){
_start:
{
lean_object* v_res_3409_; 
v_res_3409_ = l_Lean_Meta_ExtractLets_extractTopLevel(v_e_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_, v_a_3407_);
lean_dec(v_a_3407_);
lean_dec_ref(v_a_3406_);
lean_dec(v_a_3405_);
lean_dec_ref(v_a_3404_);
lean_dec(v_a_3403_);
lean_dec(v_a_3402_);
lean_dec_ref(v_a_3401_);
return v_res_3409_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(size_t v_sz_3410_, size_t v_i_3411_, lean_object* v_bs_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_){
_start:
{
uint8_t v___x_3421_; 
v___x_3421_ = lean_usize_dec_lt(v_i_3411_, v_sz_3410_);
if (v___x_3421_ == 0)
{
lean_object* v___x_3422_; 
v___x_3422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3422_, 0, v_bs_3412_);
return v___x_3422_;
}
else
{
lean_object* v_v_3423_; lean_object* v___x_3424_; lean_object* v_bs_x27_3425_; lean_object* v___x_3426_; 
v_v_3423_ = lean_array_uget(v_bs_3412_, v_i_3411_);
v___x_3424_ = lean_unsigned_to_nat(0u);
v_bs_x27_3425_ = lean_array_uset(v_bs_3412_, v_i_3411_, v___x_3424_);
v___x_3426_ = l_Lean_Meta_ExtractLets_extractTopLevel(v_v_3423_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_);
if (lean_ptr_tag(v___x_3426_) == 0)
{
lean_object* v_a_3427_; size_t v___x_3428_; size_t v___x_3429_; lean_object* v___x_3430_; 
v_a_3427_ = lean_ctor_get(v___x_3426_, 0);
lean_inc(v_a_3427_);
lean_dec_ref_known(v___x_3426_, 1);
v___x_3428_ = ((size_t)1ULL);
v___x_3429_ = lean_usize_add(v_i_3411_, v___x_3428_);
v___x_3430_ = lean_array_uset(v_bs_x27_3425_, v_i_3411_, v_a_3427_);
v_i_3411_ = v___x_3429_;
v_bs_3412_ = v___x_3430_;
goto _start;
}
else
{
lean_object* v_a_3432_; lean_object* v___x_3434_; uint8_t v_isShared_3435_; uint8_t v_isSharedCheck_3439_; 
lean_dec_ref(v_bs_x27_3425_);
v_a_3432_ = lean_ctor_get(v___x_3426_, 0);
v_isSharedCheck_3439_ = !lean_is_exclusive(v___x_3426_);
if (v_isSharedCheck_3439_ == 0)
{
v___x_3434_ = v___x_3426_;
v_isShared_3435_ = v_isSharedCheck_3439_;
goto v_resetjp_3433_;
}
else
{
lean_inc(v_a_3432_);
lean_dec(v___x_3426_);
v___x_3434_ = lean_box(0);
v_isShared_3435_ = v_isSharedCheck_3439_;
goto v_resetjp_3433_;
}
v_resetjp_3433_:
{
lean_object* v___x_3437_; 
if (v_isShared_3435_ == 0)
{
v___x_3437_ = v___x_3434_;
goto v_reusejp_3436_;
}
else
{
lean_object* v_reuseFailAlloc_3438_; 
v_reuseFailAlloc_3438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3438_, 0, v_a_3432_);
v___x_3437_ = v_reuseFailAlloc_3438_;
goto v_reusejp_3436_;
}
v_reusejp_3436_:
{
return v___x_3437_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0___boxed(lean_object* v_sz_3440_, lean_object* v_i_3441_, lean_object* v_bs_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_){
_start:
{
size_t v_sz_boxed_3451_; size_t v_i_boxed_3452_; lean_object* v_res_3453_; 
v_sz_boxed_3451_ = lean_unbox_usize(v_sz_3440_);
lean_dec(v_sz_3440_);
v_i_boxed_3452_ = lean_unbox_usize(v_i_3441_);
lean_dec(v_i_3441_);
v_res_3453_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(v_sz_boxed_3451_, v_i_boxed_3452_, v_bs_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_);
lean_dec(v___y_3449_);
lean_dec_ref(v___y_3448_);
lean_dec(v___y_3447_);
lean_dec_ref(v___y_3446_);
lean_dec(v___y_3445_);
lean_dec(v___y_3444_);
lean_dec_ref(v___y_3443_);
return v_res_3453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extract(lean_object* v_es_3454_, lean_object* v_a_3455_, lean_object* v_a_3456_, lean_object* v_a_3457_, lean_object* v_a_3458_, lean_object* v_a_3459_, lean_object* v_a_3460_, lean_object* v_a_3461_){
_start:
{
lean_object* v___y_3464_; lean_object* v___y_3465_; lean_object* v___y_3466_; lean_object* v___y_3467_; lean_object* v___y_3468_; lean_object* v___y_3469_; lean_object* v___y_3470_; uint8_t v_merge_3474_; 
v_merge_3474_ = lean_ctor_get_uint8(v_a_3455_, 6);
if (v_merge_3474_ == 0)
{
v___y_3464_ = v_a_3455_;
v___y_3465_ = v_a_3456_;
v___y_3466_ = v_a_3457_;
v___y_3467_ = v_a_3458_;
v___y_3468_ = v_a_3459_;
v___y_3469_ = v_a_3460_;
v___y_3470_ = v_a_3461_;
goto v___jp_3463_;
}
else
{
uint8_t v_useContext_3475_; 
v_useContext_3475_ = lean_ctor_get_uint8(v_a_3455_, 7);
if (v_useContext_3475_ == 0)
{
v___y_3464_ = v_a_3455_;
v___y_3465_ = v_a_3456_;
v___y_3466_ = v_a_3457_;
v___y_3467_ = v_a_3458_;
v___y_3468_ = v_a_3459_;
v___y_3469_ = v_a_3460_;
v___y_3470_ = v_a_3461_;
goto v___jp_3463_;
}
else
{
lean_object* v___x_3476_; 
v___x_3476_ = l_Lean_Meta_ExtractLets_initializeValueMap(v_a_3455_, v_a_3456_, v_a_3457_, v_a_3458_, v_a_3459_, v_a_3460_, v_a_3461_);
if (lean_ptr_tag(v___x_3476_) == 0)
{
lean_dec_ref_known(v___x_3476_, 1);
v___y_3464_ = v_a_3455_;
v___y_3465_ = v_a_3456_;
v___y_3466_ = v_a_3457_;
v___y_3467_ = v_a_3458_;
v___y_3468_ = v_a_3459_;
v___y_3469_ = v_a_3460_;
v___y_3470_ = v_a_3461_;
goto v___jp_3463_;
}
else
{
lean_object* v_a_3477_; lean_object* v___x_3479_; uint8_t v_isShared_3480_; uint8_t v_isSharedCheck_3484_; 
lean_dec_ref(v_es_3454_);
v_a_3477_ = lean_ctor_get(v___x_3476_, 0);
v_isSharedCheck_3484_ = !lean_is_exclusive(v___x_3476_);
if (v_isSharedCheck_3484_ == 0)
{
v___x_3479_ = v___x_3476_;
v_isShared_3480_ = v_isSharedCheck_3484_;
goto v_resetjp_3478_;
}
else
{
lean_inc(v_a_3477_);
lean_dec(v___x_3476_);
v___x_3479_ = lean_box(0);
v_isShared_3480_ = v_isSharedCheck_3484_;
goto v_resetjp_3478_;
}
v_resetjp_3478_:
{
lean_object* v___x_3482_; 
if (v_isShared_3480_ == 0)
{
v___x_3482_ = v___x_3479_;
goto v_reusejp_3481_;
}
else
{
lean_object* v_reuseFailAlloc_3483_; 
v_reuseFailAlloc_3483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3483_, 0, v_a_3477_);
v___x_3482_ = v_reuseFailAlloc_3483_;
goto v_reusejp_3481_;
}
v_reusejp_3481_:
{
return v___x_3482_;
}
}
}
}
}
v___jp_3463_:
{
size_t v_sz_3471_; size_t v___x_3472_; lean_object* v___x_3473_; 
v_sz_3471_ = lean_array_size(v_es_3454_);
v___x_3472_ = ((size_t)0ULL);
v___x_3473_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(v_sz_3471_, v___x_3472_, v_es_3454_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_);
return v___x_3473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extract___boxed(lean_object* v_es_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_, lean_object* v_a_3489_, lean_object* v_a_3490_, lean_object* v_a_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_){
_start:
{
lean_object* v_res_3494_; 
v_res_3494_ = l_Lean_Meta_ExtractLets_extract(v_es_3485_, v_a_3486_, v_a_3487_, v_a_3488_, v_a_3489_, v_a_3490_, v_a_3491_, v_a_3492_);
lean_dec(v_a_3492_);
lean_dec_ref(v_a_3491_);
lean_dec(v_a_3490_);
lean_dec_ref(v_a_3489_);
lean_dec(v_a_3488_);
lean_dec(v_a_3487_);
lean_dec_ref(v_a_3486_);
return v_res_3494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(lean_object* v_decls_3495_, lean_object* v_x_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_){
_start:
{
lean_object* v___x_3502_; 
v___x_3502_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_3495_, v_x_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_);
if (lean_ptr_tag(v___x_3502_) == 0)
{
lean_object* v_a_3503_; lean_object* v___x_3505_; uint8_t v_isShared_3506_; uint8_t v_isSharedCheck_3510_; 
v_a_3503_ = lean_ctor_get(v___x_3502_, 0);
v_isSharedCheck_3510_ = !lean_is_exclusive(v___x_3502_);
if (v_isSharedCheck_3510_ == 0)
{
v___x_3505_ = v___x_3502_;
v_isShared_3506_ = v_isSharedCheck_3510_;
goto v_resetjp_3504_;
}
else
{
lean_inc(v_a_3503_);
lean_dec(v___x_3502_);
v___x_3505_ = lean_box(0);
v_isShared_3506_ = v_isSharedCheck_3510_;
goto v_resetjp_3504_;
}
v_resetjp_3504_:
{
lean_object* v___x_3508_; 
if (v_isShared_3506_ == 0)
{
v___x_3508_ = v___x_3505_;
goto v_reusejp_3507_;
}
else
{
lean_object* v_reuseFailAlloc_3509_; 
v_reuseFailAlloc_3509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3509_, 0, v_a_3503_);
v___x_3508_ = v_reuseFailAlloc_3509_;
goto v_reusejp_3507_;
}
v_reusejp_3507_:
{
return v___x_3508_;
}
}
}
else
{
lean_object* v_a_3511_; lean_object* v___x_3513_; uint8_t v_isShared_3514_; uint8_t v_isSharedCheck_3518_; 
v_a_3511_ = lean_ctor_get(v___x_3502_, 0);
v_isSharedCheck_3518_ = !lean_is_exclusive(v___x_3502_);
if (v_isSharedCheck_3518_ == 0)
{
v___x_3513_ = v___x_3502_;
v_isShared_3514_ = v_isSharedCheck_3518_;
goto v_resetjp_3512_;
}
else
{
lean_inc(v_a_3511_);
lean_dec(v___x_3502_);
v___x_3513_ = lean_box(0);
v_isShared_3514_ = v_isSharedCheck_3518_;
goto v_resetjp_3512_;
}
v_resetjp_3512_:
{
lean_object* v___x_3516_; 
if (v_isShared_3514_ == 0)
{
v___x_3516_ = v___x_3513_;
goto v_reusejp_3515_;
}
else
{
lean_object* v_reuseFailAlloc_3517_; 
v_reuseFailAlloc_3517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3517_, 0, v_a_3511_);
v___x_3516_ = v_reuseFailAlloc_3517_;
goto v_reusejp_3515_;
}
v_reusejp_3515_:
{
return v___x_3516_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg___boxed(lean_object* v_decls_3519_, lean_object* v_x_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_){
_start:
{
lean_object* v_res_3526_; 
v_res_3526_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v_decls_3519_, v_x_3520_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_);
lean_dec(v___y_3524_);
lean_dec_ref(v___y_3523_);
lean_dec(v___y_3522_);
lean_dec_ref(v___y_3521_);
return v_res_3526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1(lean_object* v_00_u03b1_3527_, lean_object* v_decls_3528_, lean_object* v_x_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_){
_start:
{
lean_object* v___x_3535_; 
v___x_3535_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v_decls_3528_, v_x_3529_, v___y_3530_, v___y_3531_, v___y_3532_, v___y_3533_);
return v___x_3535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___boxed(lean_object* v_00_u03b1_3536_, lean_object* v_decls_3537_, lean_object* v_x_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_){
_start:
{
lean_object* v_res_3544_; 
v_res_3544_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1(v_00_u03b1_3536_, v_decls_3537_, v_x_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_);
lean_dec(v___y_3542_);
lean_dec_ref(v___y_3541_);
lean_dec(v___y_3540_);
lean_dec_ref(v___y_3539_);
return v_res_3544_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(size_t v_sz_3545_, size_t v_i_3546_, lean_object* v_bs_3547_){
_start:
{
uint8_t v___x_3548_; 
v___x_3548_ = lean_usize_dec_lt(v_i_3546_, v_sz_3545_);
if (v___x_3548_ == 0)
{
return v_bs_3547_;
}
else
{
lean_object* v_v_3549_; lean_object* v___x_3550_; lean_object* v_bs_x27_3551_; lean_object* v___x_3552_; size_t v___x_3553_; size_t v___x_3554_; lean_object* v___x_3555_; 
v_v_3549_ = lean_array_uget(v_bs_3547_, v_i_3546_);
v___x_3550_ = lean_unsigned_to_nat(0u);
v_bs_x27_3551_ = lean_array_uset(v_bs_3547_, v_i_3546_, v___x_3550_);
v___x_3552_ = l_Lean_LocalDecl_fvarId(v_v_3549_);
lean_dec(v_v_3549_);
v___x_3553_ = ((size_t)1ULL);
v___x_3554_ = lean_usize_add(v_i_3546_, v___x_3553_);
v___x_3555_ = lean_array_uset(v_bs_x27_3551_, v_i_3546_, v___x_3552_);
v_i_3546_ = v___x_3554_;
v_bs_3547_ = v___x_3555_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0___boxed(lean_object* v_sz_3557_, lean_object* v_i_3558_, lean_object* v_bs_3559_){
_start:
{
size_t v_sz_boxed_3560_; size_t v_i_boxed_3561_; lean_object* v_res_3562_; 
v_sz_boxed_3560_ = lean_unbox_usize(v_sz_3557_);
lean_dec(v_sz_3557_);
v_i_boxed_3561_ = lean_unbox_usize(v_i_3558_);
lean_dec(v_i_3558_);
v_res_3562_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(v_sz_boxed_3560_, v_i_boxed_3561_, v_bs_3559_);
return v_res_3562_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0(void){
_start:
{
lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; 
v___x_3563_ = lean_box(0);
v___x_3564_ = lean_unsigned_to_nat(16u);
v___x_3565_ = lean_mk_array(v___x_3564_, v___x_3563_);
return v___x_3565_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1(void){
_start:
{
lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; 
v___x_3566_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0);
v___x_3567_ = lean_unsigned_to_nat(0u);
v___x_3568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3568_, 0, v___x_3567_);
lean_ctor_set(v___x_3568_, 1, v___x_3566_);
return v___x_3568_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(lean_object* v_es_3569_, lean_object* v_givenNames_3570_, lean_object* v_k_3571_, lean_object* v_config_3572_, lean_object* v_a_3573_, lean_object* v_a_3574_, lean_object* v_a_3575_, lean_object* v_a_3576_){
_start:
{
lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; 
v___x_3578_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3579_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_3580_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3580_, 0, v_givenNames_3570_);
lean_ctor_set(v___x_3580_, 1, v___x_3579_);
lean_ctor_set(v___x_3580_, 2, v___x_3578_);
v___x_3581_ = lean_st_mk_ref(v___x_3580_);
v___x_3582_ = lean_st_mk_ref(v___x_3578_);
v___x_3583_ = l_Lean_Meta_ExtractLets_extract(v_es_3569_, v_config_3572_, v___x_3582_, v___x_3581_, v_a_3573_, v_a_3574_, v_a_3575_, v_a_3576_);
if (lean_ptr_tag(v___x_3583_) == 0)
{
lean_object* v_a_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v_givenNames_3587_; lean_object* v_decls_3588_; size_t v_sz_3589_; size_t v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; size_t v_sz_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; 
v_a_3584_ = lean_ctor_get(v___x_3583_, 0);
lean_inc(v_a_3584_);
lean_dec_ref_known(v___x_3583_, 1);
v___x_3585_ = lean_st_ref_get(v___x_3582_);
lean_dec(v___x_3582_);
lean_dec(v___x_3585_);
v___x_3586_ = lean_st_ref_get(v___x_3581_);
lean_dec(v___x_3581_);
v_givenNames_3587_ = lean_ctor_get(v___x_3586_, 0);
lean_inc(v_givenNames_3587_);
v_decls_3588_ = lean_ctor_get(v___x_3586_, 1);
lean_inc_ref(v_decls_3588_);
lean_dec(v___x_3586_);
v_sz_3589_ = lean_array_size(v_decls_3588_);
v___x_3590_ = ((size_t)0ULL);
v___x_3591_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_3589_, v___x_3590_, v_decls_3588_);
lean_inc_ref(v___x_3591_);
v___x_3592_ = lean_array_to_list(v___x_3591_);
v_sz_3593_ = lean_array_size(v___x_3591_);
v___x_3594_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(v_sz_3593_, v___x_3590_, v___x_3591_);
v___x_3595_ = lean_apply_3(v_k_3571_, v___x_3594_, v_a_3584_, v_givenNames_3587_);
v___x_3596_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v___x_3592_, v___x_3595_, v_a_3573_, v_a_3574_, v_a_3575_, v_a_3576_);
return v___x_3596_;
}
else
{
lean_object* v_a_3597_; lean_object* v___x_3599_; uint8_t v_isShared_3600_; uint8_t v_isSharedCheck_3604_; 
lean_dec(v___x_3582_);
lean_dec(v___x_3581_);
lean_dec_ref(v_k_3571_);
v_a_3597_ = lean_ctor_get(v___x_3583_, 0);
v_isSharedCheck_3604_ = !lean_is_exclusive(v___x_3583_);
if (v_isSharedCheck_3604_ == 0)
{
v___x_3599_ = v___x_3583_;
v_isShared_3600_ = v_isSharedCheck_3604_;
goto v_resetjp_3598_;
}
else
{
lean_inc(v_a_3597_);
lean_dec(v___x_3583_);
v___x_3599_ = lean_box(0);
v_isShared_3600_ = v_isSharedCheck_3604_;
goto v_resetjp_3598_;
}
v_resetjp_3598_:
{
lean_object* v___x_3602_; 
if (v_isShared_3600_ == 0)
{
v___x_3602_ = v___x_3599_;
goto v_reusejp_3601_;
}
else
{
lean_object* v_reuseFailAlloc_3603_; 
v_reuseFailAlloc_3603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3603_, 0, v_a_3597_);
v___x_3602_ = v_reuseFailAlloc_3603_;
goto v_reusejp_3601_;
}
v_reusejp_3601_:
{
return v___x_3602_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___boxed(lean_object* v_es_3605_, lean_object* v_givenNames_3606_, lean_object* v_k_3607_, lean_object* v_config_3608_, lean_object* v_a_3609_, lean_object* v_a_3610_, lean_object* v_a_3611_, lean_object* v_a_3612_, lean_object* v_a_3613_){
_start:
{
lean_object* v_res_3614_; 
v_res_3614_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3605_, v_givenNames_3606_, v_k_3607_, v_config_3608_, v_a_3609_, v_a_3610_, v_a_3611_, v_a_3612_);
lean_dec(v_a_3612_);
lean_dec_ref(v_a_3611_);
lean_dec(v_a_3610_);
lean_dec_ref(v_a_3609_);
lean_dec_ref(v_config_3608_);
return v_res_3614_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp(lean_object* v_00_u03b1_3615_, lean_object* v_es_3616_, lean_object* v_givenNames_3617_, lean_object* v_k_3618_, lean_object* v_config_3619_, lean_object* v_a_3620_, lean_object* v_a_3621_, lean_object* v_a_3622_, lean_object* v_a_3623_){
_start:
{
lean_object* v___x_3625_; 
v___x_3625_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3616_, v_givenNames_3617_, v_k_3618_, v_config_3619_, v_a_3620_, v_a_3621_, v_a_3622_, v_a_3623_);
return v___x_3625_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___boxed(lean_object* v_00_u03b1_3626_, lean_object* v_es_3627_, lean_object* v_givenNames_3628_, lean_object* v_k_3629_, lean_object* v_config_3630_, lean_object* v_a_3631_, lean_object* v_a_3632_, lean_object* v_a_3633_, lean_object* v_a_3634_, lean_object* v_a_3635_){
_start:
{
lean_object* v_res_3636_; 
v_res_3636_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp(v_00_u03b1_3626_, v_es_3627_, v_givenNames_3628_, v_k_3629_, v_config_3630_, v_a_3631_, v_a_3632_, v_a_3633_, v_a_3634_);
lean_dec(v_a_3634_);
lean_dec_ref(v_a_3633_);
lean_dec(v_a_3632_);
lean_dec_ref(v_a_3631_);
lean_dec_ref(v_config_3630_);
return v_res_3636_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__0(lean_object* v_k_3637_, lean_object* v_runInBase_3638_, lean_object* v_b_3639_, lean_object* v_c_3640_, lean_object* v_d_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_){
_start:
{
lean_object* v___x_3647_; lean_object* v___x_3648_; 
v___x_3647_ = lean_apply_3(v_k_3637_, v_b_3639_, v_c_3640_, v_d_3641_);
lean_inc(v___y_3645_);
lean_inc_ref(v___y_3644_);
lean_inc(v___y_3643_);
lean_inc_ref(v___y_3642_);
v___x_3648_ = lean_apply_7(v_runInBase_3638_, lean_box(0), v___x_3647_, v___y_3642_, v___y_3643_, v___y_3644_, v___y_3645_, lean_box(0));
return v___x_3648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__0___boxed(lean_object* v_k_3649_, lean_object* v_runInBase_3650_, lean_object* v_b_3651_, lean_object* v_c_3652_, lean_object* v_d_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_){
_start:
{
lean_object* v_res_3659_; 
v_res_3659_ = l_Lean_Meta_extractLets___redArg___lam__0(v_k_3649_, v_runInBase_3650_, v_b_3651_, v_c_3652_, v_d_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_);
lean_dec(v___y_3657_);
lean_dec_ref(v___y_3656_);
lean_dec(v___y_3655_);
lean_dec_ref(v___y_3654_);
return v_res_3659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__1(lean_object* v_k_3660_, lean_object* v_es_3661_, lean_object* v_givenNames_3662_, lean_object* v_config_3663_, lean_object* v_runInBase_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_){
_start:
{
lean_object* v___f_3670_; lean_object* v___x_3671_; 
v___f_3670_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___redArg___lam__0___boxed), 10, 2);
lean_closure_set(v___f_3670_, 0, v_k_3660_);
lean_closure_set(v___f_3670_, 1, v_runInBase_3664_);
v___x_3671_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3661_, v_givenNames_3662_, v___f_3670_, v_config_3663_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_);
return v___x_3671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__1___boxed(lean_object* v_k_3672_, lean_object* v_es_3673_, lean_object* v_givenNames_3674_, lean_object* v_config_3675_, lean_object* v_runInBase_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_){
_start:
{
lean_object* v_res_3682_; 
v_res_3682_ = l_Lean_Meta_extractLets___redArg___lam__1(v_k_3672_, v_es_3673_, v_givenNames_3674_, v_config_3675_, v_runInBase_3676_, v___y_3677_, v___y_3678_, v___y_3679_, v___y_3680_);
lean_dec(v___y_3680_);
lean_dec_ref(v___y_3679_);
lean_dec(v___y_3678_);
lean_dec_ref(v___y_3677_);
lean_dec_ref(v_config_3675_);
return v_res_3682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg(lean_object* v_inst_3683_, lean_object* v_inst_3684_, lean_object* v_es_3685_, lean_object* v_givenNames_3686_, lean_object* v_k_3687_, lean_object* v_config_3688_){
_start:
{
lean_object* v_toBind_3689_; lean_object* v_liftWith_3690_; lean_object* v_restoreM_3691_; lean_object* v___f_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; 
v_toBind_3689_ = lean_ctor_get(v_inst_3683_, 1);
lean_inc(v_toBind_3689_);
lean_dec_ref(v_inst_3683_);
v_liftWith_3690_ = lean_ctor_get(v_inst_3684_, 0);
lean_inc(v_liftWith_3690_);
v_restoreM_3691_ = lean_ctor_get(v_inst_3684_, 1);
lean_inc(v_restoreM_3691_);
lean_dec_ref(v_inst_3684_);
v___f_3692_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___redArg___lam__1___boxed), 10, 4);
lean_closure_set(v___f_3692_, 0, v_k_3687_);
lean_closure_set(v___f_3692_, 1, v_es_3685_);
lean_closure_set(v___f_3692_, 2, v_givenNames_3686_);
lean_closure_set(v___f_3692_, 3, v_config_3688_);
v___x_3693_ = lean_apply_2(v_liftWith_3690_, lean_box(0), v___f_3692_);
v___x_3694_ = lean_apply_1(v_restoreM_3691_, lean_box(0));
v___x_3695_ = lean_apply_4(v_toBind_3689_, lean_box(0), lean_box(0), v___x_3693_, v___x_3694_);
return v___x_3695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets(lean_object* v_m_3696_, lean_object* v_00_u03b1_3697_, lean_object* v_inst_3698_, lean_object* v_inst_3699_, lean_object* v_es_3700_, lean_object* v_givenNames_3701_, lean_object* v_k_3702_, lean_object* v_config_3703_){
_start:
{
lean_object* v___x_3704_; 
v___x_3704_ = l_Lean_Meta_extractLets___redArg(v_inst_3698_, v_inst_3699_, v_es_3700_, v_givenNames_3701_, v_k_3702_, v_config_3703_);
return v___x_3704_;
}
}
static lean_object* _init_l_Lean_Meta_liftLets___closed__0(void){
_start:
{
lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; 
v___x_3705_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3706_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_3707_ = lean_box(0);
v___x_3708_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3708_, 0, v___x_3707_);
lean_ctor_set(v___x_3708_, 1, v___x_3706_);
lean_ctor_set(v___x_3708_, 2, v___x_3705_);
return v___x_3708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_liftLets(lean_object* v_e_3709_, lean_object* v_config_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_, lean_object* v_a_3714_){
_start:
{
uint8_t v_proofs_3716_; uint8_t v_types_3717_; uint8_t v_implicits_3718_; uint8_t v_descend_3719_; uint8_t v_underBinder_3720_; uint8_t v_usedOnly_3721_; uint8_t v_merge_3722_; uint8_t v_useContext_3723_; uint8_t v_preserveBinderNames_3724_; uint8_t v_lift_3725_; lean_object* v___x_3727_; uint8_t v_isShared_3728_; uint8_t v_isSharedCheck_3764_; 
v_proofs_3716_ = lean_ctor_get_uint8(v_config_3710_, 0);
v_types_3717_ = lean_ctor_get_uint8(v_config_3710_, 1);
v_implicits_3718_ = lean_ctor_get_uint8(v_config_3710_, 2);
v_descend_3719_ = lean_ctor_get_uint8(v_config_3710_, 3);
v_underBinder_3720_ = lean_ctor_get_uint8(v_config_3710_, 4);
v_usedOnly_3721_ = lean_ctor_get_uint8(v_config_3710_, 5);
v_merge_3722_ = lean_ctor_get_uint8(v_config_3710_, 6);
v_useContext_3723_ = lean_ctor_get_uint8(v_config_3710_, 7);
v_preserveBinderNames_3724_ = lean_ctor_get_uint8(v_config_3710_, 9);
v_lift_3725_ = lean_ctor_get_uint8(v_config_3710_, 10);
v_isSharedCheck_3764_ = !lean_is_exclusive(v_config_3710_);
if (v_isSharedCheck_3764_ == 0)
{
v___x_3727_ = v_config_3710_;
v_isShared_3728_ = v_isSharedCheck_3764_;
goto v_resetjp_3726_;
}
else
{
lean_dec(v_config_3710_);
v___x_3727_ = lean_box(0);
v_isShared_3728_ = v_isSharedCheck_3764_;
goto v_resetjp_3726_;
}
v_resetjp_3726_:
{
lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; uint8_t v___x_3733_; lean_object* v___x_3735_; 
v___x_3729_ = l_Lean_instInhabitedExpr;
v___x_3730_ = lean_unsigned_to_nat(1u);
v___x_3731_ = lean_mk_empty_array_with_capacity(v___x_3730_);
v___x_3732_ = lean_array_push(v___x_3731_, v_e_3709_);
v___x_3733_ = 1;
if (v_isShared_3728_ == 0)
{
v___x_3735_ = v___x_3727_;
goto v_reusejp_3734_;
}
else
{
lean_object* v_reuseFailAlloc_3763_; 
v_reuseFailAlloc_3763_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_3763_, 0, v_proofs_3716_);
lean_ctor_set_uint8(v_reuseFailAlloc_3763_, 1, v_types_3717_);
lean_ctor_set_uint8(v_reuseFailAlloc_3763_, 2, v_implicits_3718_);
lean_ctor_set_uint8(v_reuseFailAlloc_3763_, 3, v_descend_3719_);
lean_ctor_set_uint8(v_reuseFailAlloc_3763_, 4, v_underBinder_3720_);
lean_ctor_set_uint8(v_reuseFailAlloc_3763_, 5, v_usedOnly_3721_);
lean_ctor_set_uint8(v_reuseFailAlloc_3763_, 6, v_merge_3722_);
lean_ctor_set_uint8(v_reuseFailAlloc_3763_, 7, v_useContext_3723_);
lean_ctor_set_uint8(v_reuseFailAlloc_3763_, 9, v_preserveBinderNames_3724_);
lean_ctor_set_uint8(v_reuseFailAlloc_3763_, 10, v_lift_3725_);
v___x_3735_ = v_reuseFailAlloc_3763_;
goto v_reusejp_3734_;
}
v_reusejp_3734_:
{
lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; 
lean_ctor_set_uint8(v___x_3735_, 8, v___x_3733_);
v___x_3736_ = lean_unsigned_to_nat(0u);
v___x_3737_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3738_ = lean_obj_once(&l_Lean_Meta_liftLets___closed__0, &l_Lean_Meta_liftLets___closed__0_once, _init_l_Lean_Meta_liftLets___closed__0);
v___x_3739_ = lean_st_mk_ref(v___x_3738_);
v___x_3740_ = lean_st_mk_ref(v___x_3737_);
v___x_3741_ = l_Lean_Meta_ExtractLets_extract(v___x_3732_, v___x_3735_, v___x_3740_, v___x_3739_, v_a_3711_, v_a_3712_, v_a_3713_, v_a_3714_);
lean_dec_ref(v___x_3735_);
if (lean_ptr_tag(v___x_3741_) == 0)
{
lean_object* v_a_3742_; lean_object* v___x_3744_; uint8_t v_isShared_3745_; uint8_t v_isSharedCheck_3754_; 
v_a_3742_ = lean_ctor_get(v___x_3741_, 0);
v_isSharedCheck_3754_ = !lean_is_exclusive(v___x_3741_);
if (v_isSharedCheck_3754_ == 0)
{
v___x_3744_ = v___x_3741_;
v_isShared_3745_ = v_isSharedCheck_3754_;
goto v_resetjp_3743_;
}
else
{
lean_inc(v_a_3742_);
lean_dec(v___x_3741_);
v___x_3744_ = lean_box(0);
v_isShared_3745_ = v_isSharedCheck_3754_;
goto v_resetjp_3743_;
}
v_resetjp_3743_:
{
lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v_decls_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___x_3752_; 
v___x_3746_ = lean_st_ref_get(v___x_3740_);
lean_dec(v___x_3740_);
lean_dec(v___x_3746_);
v___x_3747_ = lean_st_ref_get(v___x_3739_);
lean_dec(v___x_3739_);
v_decls_3748_ = lean_ctor_get(v___x_3747_, 1);
lean_inc_ref(v_decls_3748_);
lean_dec(v___x_3747_);
v___x_3749_ = lean_array_get(v___x_3729_, v_a_3742_, v___x_3736_);
lean_dec(v_a_3742_);
v___x_3750_ = l_Lean_Meta_ExtractLets_mkLetDecls(v_decls_3748_, v___x_3749_);
lean_dec_ref(v_decls_3748_);
if (v_isShared_3745_ == 0)
{
lean_ctor_set(v___x_3744_, 0, v___x_3750_);
v___x_3752_ = v___x_3744_;
goto v_reusejp_3751_;
}
else
{
lean_object* v_reuseFailAlloc_3753_; 
v_reuseFailAlloc_3753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3753_, 0, v___x_3750_);
v___x_3752_ = v_reuseFailAlloc_3753_;
goto v_reusejp_3751_;
}
v_reusejp_3751_:
{
return v___x_3752_;
}
}
}
else
{
lean_object* v_a_3755_; lean_object* v___x_3757_; uint8_t v_isShared_3758_; uint8_t v_isSharedCheck_3762_; 
lean_dec(v___x_3740_);
lean_dec(v___x_3739_);
v_a_3755_ = lean_ctor_get(v___x_3741_, 0);
v_isSharedCheck_3762_ = !lean_is_exclusive(v___x_3741_);
if (v_isSharedCheck_3762_ == 0)
{
v___x_3757_ = v___x_3741_;
v_isShared_3758_ = v_isSharedCheck_3762_;
goto v_resetjp_3756_;
}
else
{
lean_inc(v_a_3755_);
lean_dec(v___x_3741_);
v___x_3757_ = lean_box(0);
v_isShared_3758_ = v_isSharedCheck_3762_;
goto v_resetjp_3756_;
}
v_resetjp_3756_:
{
lean_object* v___x_3760_; 
if (v_isShared_3758_ == 0)
{
v___x_3760_ = v___x_3757_;
goto v_reusejp_3759_;
}
else
{
lean_object* v_reuseFailAlloc_3761_; 
v_reuseFailAlloc_3761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3761_, 0, v_a_3755_);
v___x_3760_ = v_reuseFailAlloc_3761_;
goto v_reusejp_3759_;
}
v_reusejp_3759_:
{
return v___x_3760_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_liftLets___boxed(lean_object* v_e_3765_, lean_object* v_config_3766_, lean_object* v_a_3767_, lean_object* v_a_3768_, lean_object* v_a_3769_, lean_object* v_a_3770_, lean_object* v_a_3771_){
_start:
{
lean_object* v_res_3772_; 
v_res_3772_ = l_Lean_Meta_liftLets(v_e_3765_, v_config_3766_, v_a_3767_, v_a_3768_, v_a_3769_, v_a_3770_);
lean_dec(v_a_3770_);
lean_dec_ref(v_a_3769_);
lean_dec(v_a_3768_);
lean_dec_ref(v_a_3767_);
return v_res_3772_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1(void){
_start:
{
lean_object* v___x_3774_; lean_object* v___x_3775_; 
v___x_3774_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__0));
v___x_3775_ = l_Lean_stringToMessageData(v___x_3774_);
return v___x_3775_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2(void){
_start:
{
lean_object* v___x_3776_; lean_object* v___x_3777_; 
v___x_3776_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1);
v___x_3777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3777_, 0, v___x_3776_);
return v___x_3777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(lean_object* v_tactic_3778_, lean_object* v_mvarId_3779_, lean_object* v_a_3780_, lean_object* v_a_3781_, lean_object* v_a_3782_, lean_object* v_a_3783_){
_start:
{
lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; 
v___x_3785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3785_, 0, v_mvarId_3779_);
v___x_3786_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2, &l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2);
v___x_3787_ = l_Lean_Meta_throwTacticEx___redArg(v_tactic_3778_, v___x_3785_, v___x_3786_, v_a_3780_, v_a_3781_, v_a_3782_, v_a_3783_);
return v___x_3787_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___boxed(lean_object* v_tactic_3788_, lean_object* v_mvarId_3789_, lean_object* v_a_3790_, lean_object* v_a_3791_, lean_object* v_a_3792_, lean_object* v_a_3793_, lean_object* v_a_3794_){
_start:
{
lean_object* v_res_3795_; 
v_res_3795_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v_tactic_3788_, v_mvarId_3789_, v_a_3790_, v_a_3791_, v_a_3792_, v_a_3793_);
lean_dec(v_a_3793_);
lean_dec_ref(v_a_3792_);
lean_dec(v_a_3791_);
lean_dec_ref(v_a_3790_);
return v_res_3795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress(lean_object* v_00_u03b1_3796_, lean_object* v_tactic_3797_, lean_object* v_mvarId_3798_, lean_object* v_a_3799_, lean_object* v_a_3800_, lean_object* v_a_3801_, lean_object* v_a_3802_){
_start:
{
lean_object* v___x_3804_; 
v___x_3804_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v_tactic_3797_, v_mvarId_3798_, v_a_3799_, v_a_3800_, v_a_3801_, v_a_3802_);
return v___x_3804_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___boxed(lean_object* v_00_u03b1_3805_, lean_object* v_tactic_3806_, lean_object* v_mvarId_3807_, lean_object* v_a_3808_, lean_object* v_a_3809_, lean_object* v_a_3810_, lean_object* v_a_3811_, lean_object* v_a_3812_){
_start:
{
lean_object* v_res_3813_; 
v_res_3813_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress(v_00_u03b1_3805_, v_tactic_3806_, v_mvarId_3807_, v_a_3808_, v_a_3809_, v_a_3810_, v_a_3811_);
lean_dec(v_a_3811_);
lean_dec_ref(v_a_3810_);
lean_dec(v_a_3809_);
lean_dec_ref(v_a_3808_);
return v_res_3813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0(lean_object* v_k_3814_, lean_object* v_b_3815_, lean_object* v_c_3816_, lean_object* v_d_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_){
_start:
{
lean_object* v___x_3823_; 
lean_inc(v___y_3821_);
lean_inc_ref(v___y_3820_);
lean_inc(v___y_3819_);
lean_inc_ref(v___y_3818_);
v___x_3823_ = lean_apply_8(v_k_3814_, v_b_3815_, v_c_3816_, v_d_3817_, v___y_3818_, v___y_3819_, v___y_3820_, v___y_3821_, lean_box(0));
return v___x_3823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0___boxed(lean_object* v_k_3824_, lean_object* v_b_3825_, lean_object* v_c_3826_, lean_object* v_d_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_){
_start:
{
lean_object* v_res_3833_; 
v_res_3833_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0(v_k_3824_, v_b_3825_, v_c_3826_, v_d_3827_, v___y_3828_, v___y_3829_, v___y_3830_, v___y_3831_);
lean_dec(v___y_3831_);
lean_dec_ref(v___y_3830_);
lean_dec(v___y_3829_);
lean_dec_ref(v___y_3828_);
return v_res_3833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(lean_object* v_es_3834_, lean_object* v_givenNames_3835_, lean_object* v_k_3836_, lean_object* v_config_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_, lean_object* v___y_3841_){
_start:
{
lean_object* v___f_3843_; lean_object* v___x_3844_; 
v___f_3843_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_3843_, 0, v_k_3836_);
v___x_3844_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3834_, v_givenNames_3835_, v___f_3843_, v_config_3837_, v___y_3838_, v___y_3839_, v___y_3840_, v___y_3841_);
if (lean_ptr_tag(v___x_3844_) == 0)
{
lean_object* v_a_3845_; lean_object* v___x_3847_; uint8_t v_isShared_3848_; uint8_t v_isSharedCheck_3852_; 
v_a_3845_ = lean_ctor_get(v___x_3844_, 0);
v_isSharedCheck_3852_ = !lean_is_exclusive(v___x_3844_);
if (v_isSharedCheck_3852_ == 0)
{
v___x_3847_ = v___x_3844_;
v_isShared_3848_ = v_isSharedCheck_3852_;
goto v_resetjp_3846_;
}
else
{
lean_inc(v_a_3845_);
lean_dec(v___x_3844_);
v___x_3847_ = lean_box(0);
v_isShared_3848_ = v_isSharedCheck_3852_;
goto v_resetjp_3846_;
}
v_resetjp_3846_:
{
lean_object* v___x_3850_; 
if (v_isShared_3848_ == 0)
{
v___x_3850_ = v___x_3847_;
goto v_reusejp_3849_;
}
else
{
lean_object* v_reuseFailAlloc_3851_; 
v_reuseFailAlloc_3851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3851_, 0, v_a_3845_);
v___x_3850_ = v_reuseFailAlloc_3851_;
goto v_reusejp_3849_;
}
v_reusejp_3849_:
{
return v___x_3850_;
}
}
}
else
{
lean_object* v_a_3853_; lean_object* v___x_3855_; uint8_t v_isShared_3856_; uint8_t v_isSharedCheck_3860_; 
v_a_3853_ = lean_ctor_get(v___x_3844_, 0);
v_isSharedCheck_3860_ = !lean_is_exclusive(v___x_3844_);
if (v_isSharedCheck_3860_ == 0)
{
v___x_3855_ = v___x_3844_;
v_isShared_3856_ = v_isSharedCheck_3860_;
goto v_resetjp_3854_;
}
else
{
lean_inc(v_a_3853_);
lean_dec(v___x_3844_);
v___x_3855_ = lean_box(0);
v_isShared_3856_ = v_isSharedCheck_3860_;
goto v_resetjp_3854_;
}
v_resetjp_3854_:
{
lean_object* v___x_3858_; 
if (v_isShared_3856_ == 0)
{
v___x_3858_ = v___x_3855_;
goto v_reusejp_3857_;
}
else
{
lean_object* v_reuseFailAlloc_3859_; 
v_reuseFailAlloc_3859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3859_, 0, v_a_3853_);
v___x_3858_ = v_reuseFailAlloc_3859_;
goto v_reusejp_3857_;
}
v_reusejp_3857_:
{
return v___x_3858_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___boxed(lean_object* v_es_3861_, lean_object* v_givenNames_3862_, lean_object* v_k_3863_, lean_object* v_config_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_){
_start:
{
lean_object* v_res_3870_; 
v_res_3870_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v_es_3861_, v_givenNames_3862_, v_k_3863_, v_config_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_);
lean_dec(v___y_3868_);
lean_dec_ref(v___y_3867_);
lean_dec(v___y_3866_);
lean_dec_ref(v___y_3865_);
lean_dec_ref(v_config_3864_);
return v_res_3870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2(lean_object* v_00_u03b1_3871_, lean_object* v_es_3872_, lean_object* v_givenNames_3873_, lean_object* v_k_3874_, lean_object* v_config_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_){
_start:
{
lean_object* v___x_3881_; 
v___x_3881_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v_es_3872_, v_givenNames_3873_, v_k_3874_, v_config_3875_, v___y_3876_, v___y_3877_, v___y_3878_, v___y_3879_);
return v___x_3881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___boxed(lean_object* v_00_u03b1_3882_, lean_object* v_es_3883_, lean_object* v_givenNames_3884_, lean_object* v_k_3885_, lean_object* v_config_3886_, lean_object* v___y_3887_, lean_object* v___y_3888_, lean_object* v___y_3889_, lean_object* v___y_3890_, lean_object* v___y_3891_){
_start:
{
lean_object* v_res_3892_; 
v_res_3892_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2(v_00_u03b1_3882_, v_es_3883_, v_givenNames_3884_, v_k_3885_, v_config_3886_, v___y_3887_, v___y_3888_, v___y_3889_, v___y_3890_);
lean_dec(v___y_3890_);
lean_dec_ref(v___y_3889_);
lean_dec(v___y_3888_);
lean_dec_ref(v___y_3887_);
lean_dec_ref(v_config_3886_);
return v_res_3892_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(lean_object* v_mvarId_3893_, lean_object* v_x_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_){
_start:
{
lean_object* v___x_3900_; 
v___x_3900_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3893_, v_x_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_);
if (lean_ptr_tag(v___x_3900_) == 0)
{
lean_object* v_a_3901_; lean_object* v___x_3903_; uint8_t v_isShared_3904_; uint8_t v_isSharedCheck_3908_; 
v_a_3901_ = lean_ctor_get(v___x_3900_, 0);
v_isSharedCheck_3908_ = !lean_is_exclusive(v___x_3900_);
if (v_isSharedCheck_3908_ == 0)
{
v___x_3903_ = v___x_3900_;
v_isShared_3904_ = v_isSharedCheck_3908_;
goto v_resetjp_3902_;
}
else
{
lean_inc(v_a_3901_);
lean_dec(v___x_3900_);
v___x_3903_ = lean_box(0);
v_isShared_3904_ = v_isSharedCheck_3908_;
goto v_resetjp_3902_;
}
v_resetjp_3902_:
{
lean_object* v___x_3906_; 
if (v_isShared_3904_ == 0)
{
v___x_3906_ = v___x_3903_;
goto v_reusejp_3905_;
}
else
{
lean_object* v_reuseFailAlloc_3907_; 
v_reuseFailAlloc_3907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3907_, 0, v_a_3901_);
v___x_3906_ = v_reuseFailAlloc_3907_;
goto v_reusejp_3905_;
}
v_reusejp_3905_:
{
return v___x_3906_;
}
}
}
else
{
lean_object* v_a_3909_; lean_object* v___x_3911_; uint8_t v_isShared_3912_; uint8_t v_isSharedCheck_3916_; 
v_a_3909_ = lean_ctor_get(v___x_3900_, 0);
v_isSharedCheck_3916_ = !lean_is_exclusive(v___x_3900_);
if (v_isSharedCheck_3916_ == 0)
{
v___x_3911_ = v___x_3900_;
v_isShared_3912_ = v_isSharedCheck_3916_;
goto v_resetjp_3910_;
}
else
{
lean_inc(v_a_3909_);
lean_dec(v___x_3900_);
v___x_3911_ = lean_box(0);
v_isShared_3912_ = v_isSharedCheck_3916_;
goto v_resetjp_3910_;
}
v_resetjp_3910_:
{
lean_object* v___x_3914_; 
if (v_isShared_3912_ == 0)
{
v___x_3914_ = v___x_3911_;
goto v_reusejp_3913_;
}
else
{
lean_object* v_reuseFailAlloc_3915_; 
v_reuseFailAlloc_3915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3915_, 0, v_a_3909_);
v___x_3914_ = v_reuseFailAlloc_3915_;
goto v_reusejp_3913_;
}
v_reusejp_3913_:
{
return v___x_3914_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg___boxed(lean_object* v_mvarId_3917_, lean_object* v_x_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_, lean_object* v___y_3923_){
_start:
{
lean_object* v_res_3924_; 
v_res_3924_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_3917_, v_x_3918_, v___y_3919_, v___y_3920_, v___y_3921_, v___y_3922_);
lean_dec(v___y_3922_);
lean_dec_ref(v___y_3921_);
lean_dec(v___y_3920_);
lean_dec_ref(v___y_3919_);
return v_res_3924_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3(lean_object* v_00_u03b1_3925_, lean_object* v_mvarId_3926_, lean_object* v_x_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_){
_start:
{
lean_object* v___x_3933_; 
v___x_3933_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_3926_, v_x_3927_, v___y_3928_, v___y_3929_, v___y_3930_, v___y_3931_);
return v___x_3933_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___boxed(lean_object* v_00_u03b1_3934_, lean_object* v_mvarId_3935_, lean_object* v_x_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_){
_start:
{
lean_object* v_res_3942_; 
v_res_3942_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3(v_00_u03b1_3934_, v_mvarId_3935_, v_x_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_);
lean_dec(v___y_3940_);
lean_dec_ref(v___y_3939_);
lean_dec(v___y_3938_);
lean_dec_ref(v___y_3937_);
return v_res_3942_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_x_3943_, lean_object* v_x_3944_, lean_object* v_x_3945_, lean_object* v_x_3946_){
_start:
{
lean_object* v_ks_3947_; lean_object* v_vs_3948_; lean_object* v___x_3950_; uint8_t v_isShared_3951_; uint8_t v_isSharedCheck_3972_; 
v_ks_3947_ = lean_ctor_get(v_x_3943_, 0);
v_vs_3948_ = lean_ctor_get(v_x_3943_, 1);
v_isSharedCheck_3972_ = !lean_is_exclusive(v_x_3943_);
if (v_isSharedCheck_3972_ == 0)
{
v___x_3950_ = v_x_3943_;
v_isShared_3951_ = v_isSharedCheck_3972_;
goto v_resetjp_3949_;
}
else
{
lean_inc(v_vs_3948_);
lean_inc(v_ks_3947_);
lean_dec(v_x_3943_);
v___x_3950_ = lean_box(0);
v_isShared_3951_ = v_isSharedCheck_3972_;
goto v_resetjp_3949_;
}
v_resetjp_3949_:
{
lean_object* v___x_3952_; uint8_t v___x_3953_; 
v___x_3952_ = lean_array_get_size(v_ks_3947_);
v___x_3953_ = lean_nat_dec_lt(v_x_3944_, v___x_3952_);
if (v___x_3953_ == 0)
{
lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3957_; 
lean_dec(v_x_3944_);
v___x_3954_ = lean_array_push(v_ks_3947_, v_x_3945_);
v___x_3955_ = lean_array_push(v_vs_3948_, v_x_3946_);
if (v_isShared_3951_ == 0)
{
lean_ctor_set(v___x_3950_, 1, v___x_3955_);
lean_ctor_set(v___x_3950_, 0, v___x_3954_);
v___x_3957_ = v___x_3950_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3958_; 
v_reuseFailAlloc_3958_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3958_, 0, v___x_3954_);
lean_ctor_set(v_reuseFailAlloc_3958_, 1, v___x_3955_);
v___x_3957_ = v_reuseFailAlloc_3958_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
return v___x_3957_;
}
}
else
{
lean_object* v_k_x27_3959_; uint8_t v___x_3960_; 
v_k_x27_3959_ = lean_array_fget_borrowed(v_ks_3947_, v_x_3944_);
v___x_3960_ = l_Lean_instBEqMVarId_beq(v_x_3945_, v_k_x27_3959_);
if (v___x_3960_ == 0)
{
lean_object* v___x_3962_; 
if (v_isShared_3951_ == 0)
{
v___x_3962_ = v___x_3950_;
goto v_reusejp_3961_;
}
else
{
lean_object* v_reuseFailAlloc_3966_; 
v_reuseFailAlloc_3966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3966_, 0, v_ks_3947_);
lean_ctor_set(v_reuseFailAlloc_3966_, 1, v_vs_3948_);
v___x_3962_ = v_reuseFailAlloc_3966_;
goto v_reusejp_3961_;
}
v_reusejp_3961_:
{
lean_object* v___x_3963_; lean_object* v___x_3964_; 
v___x_3963_ = lean_unsigned_to_nat(1u);
v___x_3964_ = lean_nat_add(v_x_3944_, v___x_3963_);
lean_dec(v_x_3944_);
v_x_3943_ = v___x_3962_;
v_x_3944_ = v___x_3964_;
goto _start;
}
}
else
{
lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3970_; 
v___x_3967_ = lean_array_fset(v_ks_3947_, v_x_3944_, v_x_3945_);
v___x_3968_ = lean_array_fset(v_vs_3948_, v_x_3944_, v_x_3946_);
lean_dec(v_x_3944_);
if (v_isShared_3951_ == 0)
{
lean_ctor_set(v___x_3950_, 1, v___x_3968_);
lean_ctor_set(v___x_3950_, 0, v___x_3967_);
v___x_3970_ = v___x_3950_;
goto v_reusejp_3969_;
}
else
{
lean_object* v_reuseFailAlloc_3971_; 
v_reuseFailAlloc_3971_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3971_, 0, v___x_3967_);
lean_ctor_set(v_reuseFailAlloc_3971_, 1, v___x_3968_);
v___x_3970_ = v_reuseFailAlloc_3971_;
goto v_reusejp_3969_;
}
v_reusejp_3969_:
{
return v___x_3970_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(lean_object* v_n_3973_, lean_object* v_k_3974_, lean_object* v_v_3975_){
_start:
{
lean_object* v___x_3976_; lean_object* v___x_3977_; 
v___x_3976_ = lean_unsigned_to_nat(0u);
v___x_3977_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(v_n_3973_, v___x_3976_, v_k_3974_, v_v_3975_);
return v___x_3977_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_3978_; 
v___x_3978_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_3978_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(lean_object* v_x_3979_, size_t v_x_3980_, size_t v_x_3981_, lean_object* v_x_3982_, lean_object* v_x_3983_){
_start:
{
if (lean_ptr_tag(v_x_3979_) == 0)
{
lean_object* v_es_3984_; size_t v___x_3985_; size_t v___x_3986_; lean_object* v_j_3987_; lean_object* v___x_3988_; uint8_t v___x_3989_; 
v_es_3984_ = lean_ctor_get(v_x_3979_, 0);
v___x_3985_ = ((size_t)31ULL);
v___x_3986_ = lean_usize_land(v_x_3980_, v___x_3985_);
v_j_3987_ = lean_usize_to_nat(v___x_3986_);
v___x_3988_ = lean_array_get_size(v_es_3984_);
v___x_3989_ = lean_nat_dec_lt(v_j_3987_, v___x_3988_);
if (v___x_3989_ == 0)
{
lean_dec(v_j_3987_);
lean_dec(v_x_3983_);
lean_dec(v_x_3982_);
return v_x_3979_;
}
else
{
lean_object* v___x_3991_; uint8_t v_isShared_3992_; uint8_t v_isSharedCheck_4029_; 
lean_inc_ref(v_es_3984_);
v_isSharedCheck_4029_ = !lean_is_exclusive(v_x_3979_);
if (v_isSharedCheck_4029_ == 0)
{
lean_object* v_unused_4030_; 
v_unused_4030_ = lean_ctor_get(v_x_3979_, 0);
lean_dec(v_unused_4030_);
v___x_3991_ = v_x_3979_;
v_isShared_3992_ = v_isSharedCheck_4029_;
goto v_resetjp_3990_;
}
else
{
lean_dec(v_x_3979_);
v___x_3991_ = lean_box(0);
v_isShared_3992_ = v_isSharedCheck_4029_;
goto v_resetjp_3990_;
}
v_resetjp_3990_:
{
lean_object* v_xs_3993_; lean_object* v_v_3994_; lean_object* v___x_3995_; lean_object* v_xs_x27_3996_; lean_object* v___y_3998_; 
v_xs_3993_ = lean_ensure_exclusive_array(v_es_3984_);
v_v_3994_ = lean_array_fget_borrowed(v_xs_3993_, v_j_3987_);
v___x_3995_ = lean_box(0);
v_xs_x27_3996_ = lean_array_fset_exclusive_no_dec(v_xs_3993_, v_j_3987_, v___x_3995_);
switch(lean_obj_tag(v_v_3994_))
{
case 0:
{
lean_object* v_key_4003_; lean_object* v_val_4004_; lean_object* v___x_4006_; uint8_t v_isShared_4007_; uint8_t v_isSharedCheck_4014_; 
v_key_4003_ = lean_ctor_get(v_v_3994_, 0);
v_val_4004_ = lean_ctor_get(v_v_3994_, 1);
v_isSharedCheck_4014_ = !lean_is_exclusive(v_v_3994_);
if (v_isSharedCheck_4014_ == 0)
{
v___x_4006_ = v_v_3994_;
v_isShared_4007_ = v_isSharedCheck_4014_;
goto v_resetjp_4005_;
}
else
{
lean_inc(v_val_4004_);
lean_inc(v_key_4003_);
lean_dec(v_v_3994_);
v___x_4006_ = lean_box(0);
v_isShared_4007_ = v_isSharedCheck_4014_;
goto v_resetjp_4005_;
}
v_resetjp_4005_:
{
uint8_t v___x_4008_; 
v___x_4008_ = l_Lean_instBEqMVarId_beq(v_x_3982_, v_key_4003_);
if (v___x_4008_ == 0)
{
lean_object* v___x_4009_; lean_object* v___x_4010_; 
lean_del_object(v___x_4006_);
v___x_4009_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_4003_, v_val_4004_, v_x_3982_, v_x_3983_);
v___x_4010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4010_, 0, v___x_4009_);
v___y_3998_ = v___x_4010_;
goto v___jp_3997_;
}
else
{
lean_object* v___x_4012_; 
lean_dec(v_val_4004_);
lean_dec(v_key_4003_);
if (v_isShared_4007_ == 0)
{
lean_ctor_set(v___x_4006_, 1, v_x_3983_);
lean_ctor_set(v___x_4006_, 0, v_x_3982_);
v___x_4012_ = v___x_4006_;
goto v_reusejp_4011_;
}
else
{
lean_object* v_reuseFailAlloc_4013_; 
v_reuseFailAlloc_4013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4013_, 0, v_x_3982_);
lean_ctor_set(v_reuseFailAlloc_4013_, 1, v_x_3983_);
v___x_4012_ = v_reuseFailAlloc_4013_;
goto v_reusejp_4011_;
}
v_reusejp_4011_:
{
v___y_3998_ = v___x_4012_;
goto v___jp_3997_;
}
}
}
}
case 1:
{
lean_object* v_node_4015_; lean_object* v___x_4017_; uint8_t v_isShared_4018_; uint8_t v_isSharedCheck_4027_; 
v_node_4015_ = lean_ctor_get(v_v_3994_, 0);
v_isSharedCheck_4027_ = !lean_is_exclusive(v_v_3994_);
if (v_isSharedCheck_4027_ == 0)
{
v___x_4017_ = v_v_3994_;
v_isShared_4018_ = v_isSharedCheck_4027_;
goto v_resetjp_4016_;
}
else
{
lean_inc(v_node_4015_);
lean_dec(v_v_3994_);
v___x_4017_ = lean_box(0);
v_isShared_4018_ = v_isSharedCheck_4027_;
goto v_resetjp_4016_;
}
v_resetjp_4016_:
{
size_t v___x_4019_; size_t v___x_4020_; size_t v___x_4021_; size_t v___x_4022_; lean_object* v___x_4023_; lean_object* v___x_4025_; 
v___x_4019_ = ((size_t)5ULL);
v___x_4020_ = lean_usize_shift_right(v_x_3980_, v___x_4019_);
v___x_4021_ = ((size_t)1ULL);
v___x_4022_ = lean_usize_add(v_x_3981_, v___x_4021_);
v___x_4023_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_node_4015_, v___x_4020_, v___x_4022_, v_x_3982_, v_x_3983_);
if (v_isShared_4018_ == 0)
{
lean_ctor_set(v___x_4017_, 0, v___x_4023_);
v___x_4025_ = v___x_4017_;
goto v_reusejp_4024_;
}
else
{
lean_object* v_reuseFailAlloc_4026_; 
v_reuseFailAlloc_4026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4026_, 0, v___x_4023_);
v___x_4025_ = v_reuseFailAlloc_4026_;
goto v_reusejp_4024_;
}
v_reusejp_4024_:
{
v___y_3998_ = v___x_4025_;
goto v___jp_3997_;
}
}
}
case 2:
{
lean_object* v___x_4028_; 
v___x_4028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4028_, 0, v_x_3982_);
lean_ctor_set(v___x_4028_, 1, v_x_3983_);
v___y_3998_ = v___x_4028_;
goto v___jp_3997_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3997_:
{
lean_object* v___x_3999_; lean_object* v___x_4001_; 
v___x_3999_ = lean_array_fset(v_xs_x27_3996_, v_j_3987_, v___y_3998_);
lean_dec(v_j_3987_);
if (v_isShared_3992_ == 0)
{
lean_ctor_set(v___x_3991_, 0, v___x_3999_);
v___x_4001_ = v___x_3991_;
goto v_reusejp_4000_;
}
else
{
lean_object* v_reuseFailAlloc_4002_; 
v_reuseFailAlloc_4002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4002_, 0, v___x_3999_);
v___x_4001_ = v_reuseFailAlloc_4002_;
goto v_reusejp_4000_;
}
v_reusejp_4000_:
{
return v___x_4001_;
}
}
}
}
}
else
{
lean_object* v_ks_4031_; lean_object* v_vs_4032_; lean_object* v___x_4034_; uint8_t v_isShared_4035_; uint8_t v_isSharedCheck_4050_; 
v_ks_4031_ = lean_ctor_get(v_x_3979_, 0);
v_vs_4032_ = lean_ctor_get(v_x_3979_, 1);
v_isSharedCheck_4050_ = !lean_is_exclusive(v_x_3979_);
if (v_isSharedCheck_4050_ == 0)
{
v___x_4034_ = v_x_3979_;
v_isShared_4035_ = v_isSharedCheck_4050_;
goto v_resetjp_4033_;
}
else
{
lean_inc(v_vs_4032_);
lean_inc(v_ks_4031_);
lean_dec(v_x_3979_);
v___x_4034_ = lean_box(0);
v_isShared_4035_ = v_isSharedCheck_4050_;
goto v_resetjp_4033_;
}
v_resetjp_4033_:
{
lean_object* v___x_4037_; 
if (v_isShared_4035_ == 0)
{
v___x_4037_ = v___x_4034_;
goto v_reusejp_4036_;
}
else
{
lean_object* v_reuseFailAlloc_4049_; 
v_reuseFailAlloc_4049_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4049_, 0, v_ks_4031_);
lean_ctor_set(v_reuseFailAlloc_4049_, 1, v_vs_4032_);
v___x_4037_ = v_reuseFailAlloc_4049_;
goto v_reusejp_4036_;
}
v_reusejp_4036_:
{
lean_object* v_newNode_4038_; size_t v___x_4039_; uint8_t v___x_4040_; 
v_newNode_4038_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(v___x_4037_, v_x_3982_, v_x_3983_);
v___x_4039_ = ((size_t)7ULL);
v___x_4040_ = lean_usize_dec_le(v___x_4039_, v_x_3981_);
if (v___x_4040_ == 0)
{
lean_object* v___x_4041_; lean_object* v___x_4042_; uint8_t v___x_4043_; 
v___x_4041_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_4038_);
v___x_4042_ = lean_unsigned_to_nat(4u);
v___x_4043_ = lean_nat_dec_lt(v___x_4041_, v___x_4042_);
lean_dec(v___x_4041_);
if (v___x_4043_ == 0)
{
lean_object* v_ks_4044_; lean_object* v_vs_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; 
v_ks_4044_ = lean_ctor_get(v_newNode_4038_, 0);
lean_inc_ref(v_ks_4044_);
v_vs_4045_ = lean_ctor_get(v_newNode_4038_, 1);
lean_inc_ref(v_vs_4045_);
lean_dec_ref(v_newNode_4038_);
v___x_4046_ = lean_unsigned_to_nat(0u);
v___x_4047_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0);
v___x_4048_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_x_3981_, v_ks_4044_, v_vs_4045_, v___x_4046_, v___x_4047_);
lean_dec_ref(v_vs_4045_);
lean_dec_ref(v_ks_4044_);
return v___x_4048_;
}
else
{
return v_newNode_4038_;
}
}
else
{
return v_newNode_4038_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(size_t v_depth_4051_, lean_object* v_keys_4052_, lean_object* v_vals_4053_, lean_object* v_i_4054_, lean_object* v_entries_4055_){
_start:
{
lean_object* v___x_4056_; uint8_t v___x_4057_; 
v___x_4056_ = lean_array_get_size(v_keys_4052_);
v___x_4057_ = lean_nat_dec_lt(v_i_4054_, v___x_4056_);
if (v___x_4057_ == 0)
{
lean_dec(v_i_4054_);
return v_entries_4055_;
}
else
{
lean_object* v_k_4058_; lean_object* v_v_4059_; uint64_t v___x_4060_; size_t v_h_4061_; size_t v___x_4062_; lean_object* v___x_4063_; size_t v___x_4064_; size_t v___x_4065_; size_t v___x_4066_; size_t v_h_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; 
v_k_4058_ = lean_array_fget_borrowed(v_keys_4052_, v_i_4054_);
v_v_4059_ = lean_array_fget_borrowed(v_vals_4053_, v_i_4054_);
v___x_4060_ = l_Lean_instHashableMVarId_hash(v_k_4058_);
v_h_4061_ = lean_uint64_to_usize(v___x_4060_);
v___x_4062_ = ((size_t)5ULL);
v___x_4063_ = lean_unsigned_to_nat(1u);
v___x_4064_ = ((size_t)1ULL);
v___x_4065_ = lean_usize_sub(v_depth_4051_, v___x_4064_);
v___x_4066_ = lean_usize_mul(v___x_4062_, v___x_4065_);
v_h_4067_ = lean_usize_shift_right(v_h_4061_, v___x_4066_);
v___x_4068_ = lean_nat_add(v_i_4054_, v___x_4063_);
lean_dec(v_i_4054_);
lean_inc(v_v_4059_);
lean_inc(v_k_4058_);
v___x_4069_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_entries_4055_, v_h_4067_, v_depth_4051_, v_k_4058_, v_v_4059_);
v_i_4054_ = v___x_4068_;
v_entries_4055_ = v___x_4069_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg___boxed(lean_object* v_depth_4071_, lean_object* v_keys_4072_, lean_object* v_vals_4073_, lean_object* v_i_4074_, lean_object* v_entries_4075_){
_start:
{
size_t v_depth_boxed_4076_; lean_object* v_res_4077_; 
v_depth_boxed_4076_ = lean_unbox_usize(v_depth_4071_);
lean_dec(v_depth_4071_);
v_res_4077_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_depth_boxed_4076_, v_keys_4072_, v_vals_4073_, v_i_4074_, v_entries_4075_);
lean_dec_ref(v_vals_4073_);
lean_dec_ref(v_keys_4072_);
return v_res_4077_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_x_4078_, lean_object* v_x_4079_, lean_object* v_x_4080_, lean_object* v_x_4081_, lean_object* v_x_4082_){
_start:
{
size_t v_x_1928__boxed_4083_; size_t v_x_1929__boxed_4084_; lean_object* v_res_4085_; 
v_x_1928__boxed_4083_ = lean_unbox_usize(v_x_4079_);
lean_dec(v_x_4079_);
v_x_1929__boxed_4084_ = lean_unbox_usize(v_x_4080_);
lean_dec(v_x_4080_);
v_res_4085_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_4078_, v_x_1928__boxed_4083_, v_x_1929__boxed_4084_, v_x_4081_, v_x_4082_);
return v_res_4085_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(lean_object* v_x_4086_, lean_object* v_x_4087_, lean_object* v_x_4088_){
_start:
{
uint64_t v___x_4089_; size_t v___x_4090_; size_t v___x_4091_; lean_object* v___x_4092_; 
v___x_4089_ = l_Lean_instHashableMVarId_hash(v_x_4087_);
v___x_4090_ = lean_uint64_to_usize(v___x_4089_);
v___x_4091_ = ((size_t)1ULL);
v___x_4092_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_4086_, v___x_4090_, v___x_4091_, v_x_4087_, v_x_4088_);
return v___x_4092_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(lean_object* v_mvarId_4093_, lean_object* v_val_4094_, lean_object* v___y_4095_){
_start:
{
lean_object* v___x_4097_; lean_object* v_mctx_4098_; lean_object* v_cache_4099_; lean_object* v_zetaDeltaFVarIds_4100_; lean_object* v_postponed_4101_; lean_object* v_diag_4102_; lean_object* v___x_4104_; uint8_t v_isShared_4105_; uint8_t v_isSharedCheck_4131_; 
v___x_4097_ = lean_st_ref_take(v___y_4095_);
v_mctx_4098_ = lean_ctor_get(v___x_4097_, 0);
v_cache_4099_ = lean_ctor_get(v___x_4097_, 1);
v_zetaDeltaFVarIds_4100_ = lean_ctor_get(v___x_4097_, 2);
v_postponed_4101_ = lean_ctor_get(v___x_4097_, 3);
v_diag_4102_ = lean_ctor_get(v___x_4097_, 4);
v_isSharedCheck_4131_ = !lean_is_exclusive(v___x_4097_);
if (v_isSharedCheck_4131_ == 0)
{
v___x_4104_ = v___x_4097_;
v_isShared_4105_ = v_isSharedCheck_4131_;
goto v_resetjp_4103_;
}
else
{
lean_inc(v_diag_4102_);
lean_inc(v_postponed_4101_);
lean_inc(v_zetaDeltaFVarIds_4100_);
lean_inc(v_cache_4099_);
lean_inc(v_mctx_4098_);
lean_dec(v___x_4097_);
v___x_4104_ = lean_box(0);
v_isShared_4105_ = v_isSharedCheck_4131_;
goto v_resetjp_4103_;
}
v_resetjp_4103_:
{
lean_object* v_depth_4106_; lean_object* v_levelAssignDepth_4107_; lean_object* v_lmvarCounter_4108_; lean_object* v_mvarCounter_4109_; lean_object* v_lDecls_4110_; lean_object* v_decls_4111_; lean_object* v_userNames_4112_; lean_object* v_lAssignment_4113_; lean_object* v_eAssignment_4114_; lean_object* v_dAssignment_4115_; lean_object* v_instanceTypedMVars_4116_; lean_object* v___x_4118_; uint8_t v_isShared_4119_; uint8_t v_isSharedCheck_4130_; 
v_depth_4106_ = lean_ctor_get(v_mctx_4098_, 0);
v_levelAssignDepth_4107_ = lean_ctor_get(v_mctx_4098_, 1);
v_lmvarCounter_4108_ = lean_ctor_get(v_mctx_4098_, 2);
v_mvarCounter_4109_ = lean_ctor_get(v_mctx_4098_, 3);
v_lDecls_4110_ = lean_ctor_get(v_mctx_4098_, 4);
v_decls_4111_ = lean_ctor_get(v_mctx_4098_, 5);
v_userNames_4112_ = lean_ctor_get(v_mctx_4098_, 6);
v_lAssignment_4113_ = lean_ctor_get(v_mctx_4098_, 7);
v_eAssignment_4114_ = lean_ctor_get(v_mctx_4098_, 8);
v_dAssignment_4115_ = lean_ctor_get(v_mctx_4098_, 9);
v_instanceTypedMVars_4116_ = lean_ctor_get(v_mctx_4098_, 10);
v_isSharedCheck_4130_ = !lean_is_exclusive(v_mctx_4098_);
if (v_isSharedCheck_4130_ == 0)
{
v___x_4118_ = v_mctx_4098_;
v_isShared_4119_ = v_isSharedCheck_4130_;
goto v_resetjp_4117_;
}
else
{
lean_inc(v_instanceTypedMVars_4116_);
lean_inc(v_dAssignment_4115_);
lean_inc(v_eAssignment_4114_);
lean_inc(v_lAssignment_4113_);
lean_inc(v_userNames_4112_);
lean_inc(v_decls_4111_);
lean_inc(v_lDecls_4110_);
lean_inc(v_mvarCounter_4109_);
lean_inc(v_lmvarCounter_4108_);
lean_inc(v_levelAssignDepth_4107_);
lean_inc(v_depth_4106_);
lean_dec(v_mctx_4098_);
v___x_4118_ = lean_box(0);
v_isShared_4119_ = v_isSharedCheck_4130_;
goto v_resetjp_4117_;
}
v_resetjp_4117_:
{
lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___x_4123_; 
v___x_4120_ = lean_box(0);
v___x_4121_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(v_eAssignment_4114_, v_mvarId_4093_, v_val_4094_);
if (v_isShared_4119_ == 0)
{
lean_ctor_set(v___x_4118_, 8, v___x_4121_);
v___x_4123_ = v___x_4118_;
goto v_reusejp_4122_;
}
else
{
lean_object* v_reuseFailAlloc_4129_; 
v_reuseFailAlloc_4129_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_4129_, 0, v_depth_4106_);
lean_ctor_set(v_reuseFailAlloc_4129_, 1, v_levelAssignDepth_4107_);
lean_ctor_set(v_reuseFailAlloc_4129_, 2, v_lmvarCounter_4108_);
lean_ctor_set(v_reuseFailAlloc_4129_, 3, v_mvarCounter_4109_);
lean_ctor_set(v_reuseFailAlloc_4129_, 4, v_lDecls_4110_);
lean_ctor_set(v_reuseFailAlloc_4129_, 5, v_decls_4111_);
lean_ctor_set(v_reuseFailAlloc_4129_, 6, v_userNames_4112_);
lean_ctor_set(v_reuseFailAlloc_4129_, 7, v_lAssignment_4113_);
lean_ctor_set(v_reuseFailAlloc_4129_, 8, v___x_4121_);
lean_ctor_set(v_reuseFailAlloc_4129_, 9, v_dAssignment_4115_);
lean_ctor_set(v_reuseFailAlloc_4129_, 10, v_instanceTypedMVars_4116_);
v___x_4123_ = v_reuseFailAlloc_4129_;
goto v_reusejp_4122_;
}
v_reusejp_4122_:
{
lean_object* v___x_4125_; 
if (v_isShared_4105_ == 0)
{
lean_ctor_set(v___x_4104_, 0, v___x_4123_);
v___x_4125_ = v___x_4104_;
goto v_reusejp_4124_;
}
else
{
lean_object* v_reuseFailAlloc_4128_; 
v_reuseFailAlloc_4128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4128_, 0, v___x_4123_);
lean_ctor_set(v_reuseFailAlloc_4128_, 1, v_cache_4099_);
lean_ctor_set(v_reuseFailAlloc_4128_, 2, v_zetaDeltaFVarIds_4100_);
lean_ctor_set(v_reuseFailAlloc_4128_, 3, v_postponed_4101_);
lean_ctor_set(v_reuseFailAlloc_4128_, 4, v_diag_4102_);
v___x_4125_ = v_reuseFailAlloc_4128_;
goto v_reusejp_4124_;
}
v_reusejp_4124_:
{
lean_object* v___x_4126_; lean_object* v___x_4127_; 
v___x_4126_ = lean_st_ref_put(v___y_4095_, v___x_4125_);
v___x_4127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4127_, 0, v___x_4120_);
return v___x_4127_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg___boxed(lean_object* v_mvarId_4132_, lean_object* v_val_4133_, lean_object* v___y_4134_, lean_object* v___y_4135_){
_start:
{
lean_object* v_res_4136_; 
v_res_4136_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_4132_, v_val_4133_, v___y_4134_);
lean_dec(v___y_4134_);
return v_res_4136_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(size_t v_sz_4137_, size_t v_i_4138_, lean_object* v_bs_4139_){
_start:
{
uint8_t v___x_4140_; 
v___x_4140_ = lean_usize_dec_lt(v_i_4138_, v_sz_4137_);
if (v___x_4140_ == 0)
{
return v_bs_4139_;
}
else
{
lean_object* v_v_4141_; lean_object* v___x_4142_; lean_object* v_bs_x27_4143_; lean_object* v___x_4144_; size_t v___x_4145_; size_t v___x_4146_; lean_object* v___x_4147_; 
v_v_4141_ = lean_array_uget(v_bs_4139_, v_i_4138_);
v___x_4142_ = lean_unsigned_to_nat(0u);
v_bs_x27_4143_ = lean_array_uset(v_bs_4139_, v_i_4138_, v___x_4142_);
v___x_4144_ = l_Lean_Expr_fvar___override(v_v_4141_);
v___x_4145_ = ((size_t)1ULL);
v___x_4146_ = lean_usize_add(v_i_4138_, v___x_4145_);
v___x_4147_ = lean_array_uset(v_bs_x27_4143_, v_i_4138_, v___x_4144_);
v_i_4138_ = v___x_4146_;
v_bs_4139_ = v___x_4147_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0___boxed(lean_object* v_sz_4149_, lean_object* v_i_4150_, lean_object* v_bs_4151_){
_start:
{
size_t v_sz_boxed_4152_; size_t v_i_boxed_4153_; lean_object* v_res_4154_; 
v_sz_boxed_4152_ = lean_unbox_usize(v_sz_4149_);
lean_dec(v_sz_4149_);
v_i_boxed_4153_ = lean_unbox_usize(v_i_4150_);
lean_dec(v_i_4150_);
v_res_4154_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_boxed_4152_, v_i_boxed_4153_, v_bs_4151_);
return v_res_4154_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__0(lean_object* v___x_4155_, lean_object* v_mvarId_4156_, lean_object* v_a_4157_, lean_object* v___x_4158_, lean_object* v_fvarIds_4159_, lean_object* v_es_4160_, lean_object* v_givenNames_x27_4161_, lean_object* v___y_4162_, lean_object* v___y_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_){
_start:
{
lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4218_; uint8_t v___x_4219_; 
v___x_4167_ = lean_unsigned_to_nat(0u);
v___x_4168_ = lean_array_get_borrowed(v___x_4155_, v_es_4160_, v___x_4167_);
v___x_4218_ = lean_array_get_size(v_fvarIds_4159_);
v___x_4219_ = lean_nat_dec_eq(v___x_4218_, v___x_4167_);
if (v___x_4219_ == 0)
{
lean_dec(v___x_4158_);
goto v___jp_4169_;
}
else
{
uint8_t v___x_4220_; 
v___x_4220_ = lean_expr_eqv(v_a_4157_, v___x_4168_);
if (v___x_4220_ == 0)
{
lean_dec(v___x_4158_);
goto v___jp_4169_;
}
else
{
lean_object* v___x_4221_; 
lean_inc(v_mvarId_4156_);
v___x_4221_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4158_, v_mvarId_4156_, v___y_4162_, v___y_4163_, v___y_4164_, v___y_4165_);
if (lean_ptr_tag(v___x_4221_) == 0)
{
lean_dec_ref_known(v___x_4221_, 1);
goto v___jp_4169_;
}
else
{
lean_object* v_a_4222_; lean_object* v___x_4224_; uint8_t v_isShared_4225_; uint8_t v_isSharedCheck_4229_; 
lean_dec(v_givenNames_x27_4161_);
lean_dec_ref(v_fvarIds_4159_);
lean_dec(v_mvarId_4156_);
v_a_4222_ = lean_ctor_get(v___x_4221_, 0);
v_isSharedCheck_4229_ = !lean_is_exclusive(v___x_4221_);
if (v_isSharedCheck_4229_ == 0)
{
v___x_4224_ = v___x_4221_;
v_isShared_4225_ = v_isSharedCheck_4229_;
goto v_resetjp_4223_;
}
else
{
lean_inc(v_a_4222_);
lean_dec(v___x_4221_);
v___x_4224_ = lean_box(0);
v_isShared_4225_ = v_isSharedCheck_4229_;
goto v_resetjp_4223_;
}
v_resetjp_4223_:
{
lean_object* v___x_4227_; 
if (v_isShared_4225_ == 0)
{
v___x_4227_ = v___x_4224_;
goto v_reusejp_4226_;
}
else
{
lean_object* v_reuseFailAlloc_4228_; 
v_reuseFailAlloc_4228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4228_, 0, v_a_4222_);
v___x_4227_ = v_reuseFailAlloc_4228_;
goto v_reusejp_4226_;
}
v_reusejp_4226_:
{
return v___x_4227_;
}
}
}
}
}
v___jp_4169_:
{
lean_object* v___x_4170_; 
lean_inc(v_mvarId_4156_);
v___x_4170_ = l_Lean_MVarId_getTag(v_mvarId_4156_, v___y_4162_, v___y_4163_, v___y_4164_, v___y_4165_);
if (lean_ptr_tag(v___x_4170_) == 0)
{
lean_object* v_a_4171_; lean_object* v___x_4172_; 
v_a_4171_ = lean_ctor_get(v___x_4170_, 0);
lean_inc(v_a_4171_);
lean_dec_ref_known(v___x_4170_, 1);
lean_inc(v___x_4168_);
v___x_4172_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_4168_, v_a_4171_, v___y_4162_, v___y_4163_, v___y_4164_, v___y_4165_);
if (lean_ptr_tag(v___x_4172_) == 0)
{
lean_object* v_a_4173_; size_t v_sz_4174_; size_t v___x_4175_; lean_object* v___x_4176_; uint8_t v___x_4177_; uint8_t v___x_4178_; uint8_t v___x_4179_; lean_object* v___x_4180_; 
v_a_4173_ = lean_ctor_get(v___x_4172_, 0);
lean_inc_n(v_a_4173_, 2);
lean_dec_ref_known(v___x_4172_, 1);
v_sz_4174_ = lean_array_size(v_fvarIds_4159_);
v___x_4175_ = ((size_t)0ULL);
lean_inc_ref(v_fvarIds_4159_);
v___x_4176_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_4174_, v___x_4175_, v_fvarIds_4159_);
v___x_4177_ = 0;
v___x_4178_ = 1;
v___x_4179_ = 1;
v___x_4180_ = l_Lean_Meta_mkLetFVars(v___x_4176_, v_a_4173_, v___x_4177_, v___x_4178_, v___x_4179_, v___y_4162_, v___y_4163_, v___y_4164_, v___y_4165_);
lean_dec_ref(v___x_4176_);
if (lean_ptr_tag(v___x_4180_) == 0)
{
lean_object* v_a_4181_; lean_object* v___x_4182_; lean_object* v___x_4184_; uint8_t v_isShared_4185_; uint8_t v_isSharedCheck_4192_; 
v_a_4181_ = lean_ctor_get(v___x_4180_, 0);
lean_inc(v_a_4181_);
lean_dec_ref_known(v___x_4180_, 1);
v___x_4182_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_4156_, v_a_4181_, v___y_4163_);
v_isSharedCheck_4192_ = !lean_is_exclusive(v___x_4182_);
if (v_isSharedCheck_4192_ == 0)
{
lean_object* v_unused_4193_; 
v_unused_4193_ = lean_ctor_get(v___x_4182_, 0);
lean_dec(v_unused_4193_);
v___x_4184_ = v___x_4182_;
v_isShared_4185_ = v_isSharedCheck_4192_;
goto v_resetjp_4183_;
}
else
{
lean_dec(v___x_4182_);
v___x_4184_ = lean_box(0);
v_isShared_4185_ = v_isSharedCheck_4192_;
goto v_resetjp_4183_;
}
v_resetjp_4183_:
{
lean_object* v___x_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4190_; 
v___x_4186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4186_, 0, v_fvarIds_4159_);
lean_ctor_set(v___x_4186_, 1, v_givenNames_x27_4161_);
v___x_4187_ = l_Lean_Expr_mvarId_x21(v_a_4173_);
lean_dec(v_a_4173_);
v___x_4188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4188_, 0, v___x_4186_);
lean_ctor_set(v___x_4188_, 1, v___x_4187_);
if (v_isShared_4185_ == 0)
{
lean_ctor_set(v___x_4184_, 0, v___x_4188_);
v___x_4190_ = v___x_4184_;
goto v_reusejp_4189_;
}
else
{
lean_object* v_reuseFailAlloc_4191_; 
v_reuseFailAlloc_4191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4191_, 0, v___x_4188_);
v___x_4190_ = v_reuseFailAlloc_4191_;
goto v_reusejp_4189_;
}
v_reusejp_4189_:
{
return v___x_4190_;
}
}
}
else
{
lean_object* v_a_4194_; lean_object* v___x_4196_; uint8_t v_isShared_4197_; uint8_t v_isSharedCheck_4201_; 
lean_dec(v_a_4173_);
lean_dec(v_givenNames_x27_4161_);
lean_dec_ref(v_fvarIds_4159_);
lean_dec(v_mvarId_4156_);
v_a_4194_ = lean_ctor_get(v___x_4180_, 0);
v_isSharedCheck_4201_ = !lean_is_exclusive(v___x_4180_);
if (v_isSharedCheck_4201_ == 0)
{
v___x_4196_ = v___x_4180_;
v_isShared_4197_ = v_isSharedCheck_4201_;
goto v_resetjp_4195_;
}
else
{
lean_inc(v_a_4194_);
lean_dec(v___x_4180_);
v___x_4196_ = lean_box(0);
v_isShared_4197_ = v_isSharedCheck_4201_;
goto v_resetjp_4195_;
}
v_resetjp_4195_:
{
lean_object* v___x_4199_; 
if (v_isShared_4197_ == 0)
{
v___x_4199_ = v___x_4196_;
goto v_reusejp_4198_;
}
else
{
lean_object* v_reuseFailAlloc_4200_; 
v_reuseFailAlloc_4200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4200_, 0, v_a_4194_);
v___x_4199_ = v_reuseFailAlloc_4200_;
goto v_reusejp_4198_;
}
v_reusejp_4198_:
{
return v___x_4199_;
}
}
}
}
else
{
lean_object* v_a_4202_; lean_object* v___x_4204_; uint8_t v_isShared_4205_; uint8_t v_isSharedCheck_4209_; 
lean_dec(v_givenNames_x27_4161_);
lean_dec_ref(v_fvarIds_4159_);
lean_dec(v_mvarId_4156_);
v_a_4202_ = lean_ctor_get(v___x_4172_, 0);
v_isSharedCheck_4209_ = !lean_is_exclusive(v___x_4172_);
if (v_isSharedCheck_4209_ == 0)
{
v___x_4204_ = v___x_4172_;
v_isShared_4205_ = v_isSharedCheck_4209_;
goto v_resetjp_4203_;
}
else
{
lean_inc(v_a_4202_);
lean_dec(v___x_4172_);
v___x_4204_ = lean_box(0);
v_isShared_4205_ = v_isSharedCheck_4209_;
goto v_resetjp_4203_;
}
v_resetjp_4203_:
{
lean_object* v___x_4207_; 
if (v_isShared_4205_ == 0)
{
v___x_4207_ = v___x_4204_;
goto v_reusejp_4206_;
}
else
{
lean_object* v_reuseFailAlloc_4208_; 
v_reuseFailAlloc_4208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4208_, 0, v_a_4202_);
v___x_4207_ = v_reuseFailAlloc_4208_;
goto v_reusejp_4206_;
}
v_reusejp_4206_:
{
return v___x_4207_;
}
}
}
}
else
{
lean_object* v_a_4210_; lean_object* v___x_4212_; uint8_t v_isShared_4213_; uint8_t v_isSharedCheck_4217_; 
lean_dec(v_givenNames_x27_4161_);
lean_dec_ref(v_fvarIds_4159_);
lean_dec(v_mvarId_4156_);
v_a_4210_ = lean_ctor_get(v___x_4170_, 0);
v_isSharedCheck_4217_ = !lean_is_exclusive(v___x_4170_);
if (v_isSharedCheck_4217_ == 0)
{
v___x_4212_ = v___x_4170_;
v_isShared_4213_ = v_isSharedCheck_4217_;
goto v_resetjp_4211_;
}
else
{
lean_inc(v_a_4210_);
lean_dec(v___x_4170_);
v___x_4212_ = lean_box(0);
v_isShared_4213_ = v_isSharedCheck_4217_;
goto v_resetjp_4211_;
}
v_resetjp_4211_:
{
lean_object* v___x_4215_; 
if (v_isShared_4213_ == 0)
{
v___x_4215_ = v___x_4212_;
goto v_reusejp_4214_;
}
else
{
lean_object* v_reuseFailAlloc_4216_; 
v_reuseFailAlloc_4216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4216_, 0, v_a_4210_);
v___x_4215_ = v_reuseFailAlloc_4216_;
goto v_reusejp_4214_;
}
v_reusejp_4214_:
{
return v___x_4215_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__0___boxed(lean_object* v___x_4230_, lean_object* v_mvarId_4231_, lean_object* v_a_4232_, lean_object* v___x_4233_, lean_object* v_fvarIds_4234_, lean_object* v_es_4235_, lean_object* v_givenNames_x27_4236_, lean_object* v___y_4237_, lean_object* v___y_4238_, lean_object* v___y_4239_, lean_object* v___y_4240_, lean_object* v___y_4241_){
_start:
{
lean_object* v_res_4242_; 
v_res_4242_ = l_Lean_MVarId_extractLets___lam__0(v___x_4230_, v_mvarId_4231_, v_a_4232_, v___x_4233_, v_fvarIds_4234_, v_es_4235_, v_givenNames_x27_4236_, v___y_4237_, v___y_4238_, v___y_4239_, v___y_4240_);
lean_dec(v___y_4240_);
lean_dec_ref(v___y_4239_);
lean_dec(v___y_4238_);
lean_dec_ref(v___y_4237_);
lean_dec_ref(v_es_4235_);
lean_dec_ref(v_a_4232_);
lean_dec_ref(v___x_4230_);
return v_res_4242_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__1(lean_object* v_mvarId_4243_, lean_object* v___x_4244_, lean_object* v___x_4245_, lean_object* v_givenNames_4246_, lean_object* v_config_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_){
_start:
{
lean_object* v___x_4253_; 
lean_inc(v___x_4244_);
lean_inc(v_mvarId_4243_);
v___x_4253_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4243_, v___x_4244_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_);
if (lean_ptr_tag(v___x_4253_) == 0)
{
lean_object* v___x_4254_; 
lean_dec_ref_known(v___x_4253_, 1);
lean_inc(v_mvarId_4243_);
v___x_4254_ = l_Lean_MVarId_getType(v_mvarId_4243_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_);
if (lean_ptr_tag(v___x_4254_) == 0)
{
lean_object* v_a_4255_; lean_object* v___f_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; 
v_a_4255_ = lean_ctor_get(v___x_4254_, 0);
lean_inc_n(v_a_4255_, 2);
lean_dec_ref_known(v___x_4254_, 1);
v___f_4256_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLets___lam__0___boxed), 12, 4);
lean_closure_set(v___f_4256_, 0, v___x_4245_);
lean_closure_set(v___f_4256_, 1, v_mvarId_4243_);
lean_closure_set(v___f_4256_, 2, v_a_4255_);
lean_closure_set(v___f_4256_, 3, v___x_4244_);
v___x_4257_ = lean_unsigned_to_nat(1u);
v___x_4258_ = lean_mk_empty_array_with_capacity(v___x_4257_);
v___x_4259_ = lean_array_push(v___x_4258_, v_a_4255_);
v___x_4260_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_4259_, v_givenNames_4246_, v___f_4256_, v_config_4247_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_);
return v___x_4260_;
}
else
{
lean_object* v_a_4261_; lean_object* v___x_4263_; uint8_t v_isShared_4264_; uint8_t v_isSharedCheck_4268_; 
lean_dec(v_givenNames_4246_);
lean_dec_ref(v___x_4245_);
lean_dec(v___x_4244_);
lean_dec(v_mvarId_4243_);
v_a_4261_ = lean_ctor_get(v___x_4254_, 0);
v_isSharedCheck_4268_ = !lean_is_exclusive(v___x_4254_);
if (v_isSharedCheck_4268_ == 0)
{
v___x_4263_ = v___x_4254_;
v_isShared_4264_ = v_isSharedCheck_4268_;
goto v_resetjp_4262_;
}
else
{
lean_inc(v_a_4261_);
lean_dec(v___x_4254_);
v___x_4263_ = lean_box(0);
v_isShared_4264_ = v_isSharedCheck_4268_;
goto v_resetjp_4262_;
}
v_resetjp_4262_:
{
lean_object* v___x_4266_; 
if (v_isShared_4264_ == 0)
{
v___x_4266_ = v___x_4263_;
goto v_reusejp_4265_;
}
else
{
lean_object* v_reuseFailAlloc_4267_; 
v_reuseFailAlloc_4267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4267_, 0, v_a_4261_);
v___x_4266_ = v_reuseFailAlloc_4267_;
goto v_reusejp_4265_;
}
v_reusejp_4265_:
{
return v___x_4266_;
}
}
}
}
else
{
lean_object* v_a_4269_; lean_object* v___x_4271_; uint8_t v_isShared_4272_; uint8_t v_isSharedCheck_4276_; 
lean_dec(v_givenNames_4246_);
lean_dec_ref(v___x_4245_);
lean_dec(v___x_4244_);
lean_dec(v_mvarId_4243_);
v_a_4269_ = lean_ctor_get(v___x_4253_, 0);
v_isSharedCheck_4276_ = !lean_is_exclusive(v___x_4253_);
if (v_isSharedCheck_4276_ == 0)
{
v___x_4271_ = v___x_4253_;
v_isShared_4272_ = v_isSharedCheck_4276_;
goto v_resetjp_4270_;
}
else
{
lean_inc(v_a_4269_);
lean_dec(v___x_4253_);
v___x_4271_ = lean_box(0);
v_isShared_4272_ = v_isSharedCheck_4276_;
goto v_resetjp_4270_;
}
v_resetjp_4270_:
{
lean_object* v___x_4274_; 
if (v_isShared_4272_ == 0)
{
v___x_4274_ = v___x_4271_;
goto v_reusejp_4273_;
}
else
{
lean_object* v_reuseFailAlloc_4275_; 
v_reuseFailAlloc_4275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4275_, 0, v_a_4269_);
v___x_4274_ = v_reuseFailAlloc_4275_;
goto v_reusejp_4273_;
}
v_reusejp_4273_:
{
return v___x_4274_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__1___boxed(lean_object* v_mvarId_4277_, lean_object* v___x_4278_, lean_object* v___x_4279_, lean_object* v_givenNames_4280_, lean_object* v_config_4281_, lean_object* v___y_4282_, lean_object* v___y_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_, lean_object* v___y_4286_){
_start:
{
lean_object* v_res_4287_; 
v_res_4287_ = l_Lean_MVarId_extractLets___lam__1(v_mvarId_4277_, v___x_4278_, v___x_4279_, v_givenNames_4280_, v_config_4281_, v___y_4282_, v___y_4283_, v___y_4284_, v___y_4285_);
lean_dec(v___y_4285_);
lean_dec_ref(v___y_4284_);
lean_dec(v___y_4283_);
lean_dec_ref(v___y_4282_);
lean_dec_ref(v_config_4281_);
return v_res_4287_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets(lean_object* v_mvarId_4291_, lean_object* v_givenNames_4292_, lean_object* v_config_4293_, lean_object* v_a_4294_, lean_object* v_a_4295_, lean_object* v_a_4296_, lean_object* v_a_4297_){
_start:
{
lean_object* v___x_4299_; lean_object* v___x_4300_; lean_object* v___f_4301_; lean_object* v___x_4302_; 
v___x_4299_ = l_Lean_instInhabitedExpr;
v___x_4300_ = ((lean_object*)(l_Lean_MVarId_extractLets___closed__1));
lean_inc(v_mvarId_4291_);
v___f_4301_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLets___lam__1___boxed), 10, 5);
lean_closure_set(v___f_4301_, 0, v_mvarId_4291_);
lean_closure_set(v___f_4301_, 1, v___x_4300_);
lean_closure_set(v___f_4301_, 2, v___x_4299_);
lean_closure_set(v___f_4301_, 3, v_givenNames_4292_);
lean_closure_set(v___f_4301_, 4, v_config_4293_);
v___x_4302_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4291_, v___f_4301_, v_a_4294_, v_a_4295_, v_a_4296_, v_a_4297_);
return v___x_4302_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___boxed(lean_object* v_mvarId_4303_, lean_object* v_givenNames_4304_, lean_object* v_config_4305_, lean_object* v_a_4306_, lean_object* v_a_4307_, lean_object* v_a_4308_, lean_object* v_a_4309_, lean_object* v_a_4310_){
_start:
{
lean_object* v_res_4311_; 
v_res_4311_ = l_Lean_MVarId_extractLets(v_mvarId_4303_, v_givenNames_4304_, v_config_4305_, v_a_4306_, v_a_4307_, v_a_4308_, v_a_4309_);
lean_dec(v_a_4309_);
lean_dec_ref(v_a_4308_);
lean_dec(v_a_4307_);
lean_dec_ref(v_a_4306_);
return v_res_4311_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1(lean_object* v_mvarId_4312_, lean_object* v_val_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_, lean_object* v___y_4316_, lean_object* v___y_4317_){
_start:
{
lean_object* v___x_4319_; 
v___x_4319_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_4312_, v_val_4313_, v___y_4315_);
return v___x_4319_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___boxed(lean_object* v_mvarId_4320_, lean_object* v_val_4321_, lean_object* v___y_4322_, lean_object* v___y_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_){
_start:
{
lean_object* v_res_4327_; 
v_res_4327_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1(v_mvarId_4320_, v_val_4321_, v___y_4322_, v___y_4323_, v___y_4324_, v___y_4325_);
lean_dec(v___y_4325_);
lean_dec_ref(v___y_4324_);
lean_dec(v___y_4323_);
lean_dec_ref(v___y_4322_);
return v_res_4327_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1(lean_object* v_00_u03b2_4328_, lean_object* v_x_4329_, lean_object* v_x_4330_, lean_object* v_x_4331_){
_start:
{
lean_object* v___x_4332_; 
v___x_4332_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(v_x_4329_, v_x_4330_, v_x_4331_);
return v___x_4332_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4(lean_object* v_00_u03b2_4333_, lean_object* v_x_4334_, size_t v_x_4335_, size_t v_x_4336_, lean_object* v_x_4337_, lean_object* v_x_4338_){
_start:
{
lean_object* v___x_4339_; 
v___x_4339_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_4334_, v_x_4335_, v_x_4336_, v_x_4337_, v_x_4338_);
return v___x_4339_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___boxed(lean_object* v_00_u03b2_4340_, lean_object* v_x_4341_, lean_object* v_x_4342_, lean_object* v_x_4343_, lean_object* v_x_4344_, lean_object* v_x_4345_){
_start:
{
size_t v_x_2420__boxed_4346_; size_t v_x_2421__boxed_4347_; lean_object* v_res_4348_; 
v_x_2420__boxed_4346_ = lean_unbox_usize(v_x_4342_);
lean_dec(v_x_4342_);
v_x_2421__boxed_4347_ = lean_unbox_usize(v_x_4343_);
lean_dec(v_x_4343_);
v_res_4348_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4(v_00_u03b2_4340_, v_x_4341_, v_x_2420__boxed_4346_, v_x_2421__boxed_4347_, v_x_4344_, v_x_4345_);
return v_res_4348_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5(lean_object* v_00_u03b2_4349_, lean_object* v_n_4350_, lean_object* v_k_4351_, lean_object* v_v_4352_){
_start:
{
lean_object* v___x_4353_; 
v___x_4353_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(v_n_4350_, v_k_4351_, v_v_4352_);
return v___x_4353_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6(lean_object* v_00_u03b2_4354_, size_t v_depth_4355_, lean_object* v_keys_4356_, lean_object* v_vals_4357_, lean_object* v_heq_4358_, lean_object* v_i_4359_, lean_object* v_entries_4360_){
_start:
{
lean_object* v___x_4361_; 
v___x_4361_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_depth_4355_, v_keys_4356_, v_vals_4357_, v_i_4359_, v_entries_4360_);
return v___x_4361_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___boxed(lean_object* v_00_u03b2_4362_, lean_object* v_depth_4363_, lean_object* v_keys_4364_, lean_object* v_vals_4365_, lean_object* v_heq_4366_, lean_object* v_i_4367_, lean_object* v_entries_4368_){
_start:
{
size_t v_depth_boxed_4369_; lean_object* v_res_4370_; 
v_depth_boxed_4369_ = lean_unbox_usize(v_depth_4363_);
lean_dec(v_depth_4363_);
v_res_4370_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6(v_00_u03b2_4362_, v_depth_boxed_4369_, v_keys_4364_, v_vals_4365_, v_heq_4366_, v_i_4367_, v_entries_4368_);
lean_dec_ref(v_vals_4365_);
lean_dec_ref(v_keys_4364_);
return v_res_4370_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_4371_, lean_object* v_x_4372_, lean_object* v_x_4373_, lean_object* v_x_4374_, lean_object* v_x_4375_){
_start:
{
lean_object* v___x_4376_; 
v___x_4376_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(v_x_4372_, v_x_4373_, v_x_4374_, v_x_4375_);
return v___x_4376_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(size_t v_sz_4377_, size_t v_i_4378_, lean_object* v_bs_4379_){
_start:
{
uint8_t v___x_4380_; 
v___x_4380_ = lean_usize_dec_lt(v_i_4378_, v_sz_4377_);
if (v___x_4380_ == 0)
{
return v_bs_4379_;
}
else
{
lean_object* v_v_4381_; lean_object* v___x_4382_; lean_object* v_bs_x27_4383_; lean_object* v___x_4384_; size_t v___x_4385_; size_t v___x_4386_; lean_object* v___x_4387_; 
v_v_4381_ = lean_array_uget(v_bs_4379_, v_i_4378_);
v___x_4382_ = lean_unsigned_to_nat(0u);
v_bs_x27_4383_ = lean_array_uset(v_bs_4379_, v_i_4378_, v___x_4382_);
v___x_4384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4384_, 0, v_v_4381_);
v___x_4385_ = ((size_t)1ULL);
v___x_4386_ = lean_usize_add(v_i_4378_, v___x_4385_);
v___x_4387_ = lean_array_uset(v_bs_x27_4383_, v_i_4378_, v___x_4384_);
v_i_4378_ = v___x_4386_;
v_bs_4379_ = v___x_4387_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0___boxed(lean_object* v_sz_4389_, lean_object* v_i_4390_, lean_object* v_bs_4391_){
_start:
{
size_t v_sz_boxed_4392_; size_t v_i_boxed_4393_; lean_object* v_res_4394_; 
v_sz_boxed_4392_ = lean_unbox_usize(v_sz_4389_);
lean_dec(v_sz_4389_);
v_i_boxed_4393_ = lean_unbox_usize(v_i_4390_);
lean_dec(v_i_4390_);
v_res_4394_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_boxed_4392_, v_i_boxed_4393_, v_bs_4391_);
return v_res_4394_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__0(lean_object* v_mvarId_4395_, lean_object* v_fvars_4396_, lean_object* v_fvarIds_4397_, lean_object* v_givenNames_x27_4398_, lean_object* v_targetNew_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_, lean_object* v___y_4403_){
_start:
{
lean_object* v___x_4405_; 
lean_inc(v_mvarId_4395_);
v___x_4405_ = l_Lean_MVarId_getTag(v_mvarId_4395_, v___y_4400_, v___y_4401_, v___y_4402_, v___y_4403_);
if (lean_ptr_tag(v___x_4405_) == 0)
{
lean_object* v_a_4406_; lean_object* v___x_4407_; 
v_a_4406_ = lean_ctor_get(v___x_4405_, 0);
lean_inc(v_a_4406_);
lean_dec_ref_known(v___x_4405_, 1);
v___x_4407_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_targetNew_4399_, v_a_4406_, v___y_4400_, v___y_4401_, v___y_4402_, v___y_4403_);
if (lean_ptr_tag(v___x_4407_) == 0)
{
lean_object* v_a_4408_; size_t v_sz_4409_; size_t v___x_4410_; lean_object* v___x_4411_; uint8_t v___x_4412_; uint8_t v___x_4413_; uint8_t v___x_4414_; lean_object* v___x_4415_; 
v_a_4408_ = lean_ctor_get(v___x_4407_, 0);
lean_inc_n(v_a_4408_, 2);
lean_dec_ref_known(v___x_4407_, 1);
v_sz_4409_ = lean_array_size(v_fvarIds_4397_);
v___x_4410_ = ((size_t)0ULL);
lean_inc_ref(v_fvarIds_4397_);
v___x_4411_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_4409_, v___x_4410_, v_fvarIds_4397_);
v___x_4412_ = 0;
v___x_4413_ = 1;
v___x_4414_ = 1;
v___x_4415_ = l_Lean_Meta_mkLetFVars(v___x_4411_, v_a_4408_, v___x_4412_, v___x_4413_, v___x_4414_, v___y_4400_, v___y_4401_, v___y_4402_, v___y_4403_);
lean_dec_ref(v___x_4411_);
if (lean_ptr_tag(v___x_4415_) == 0)
{
lean_object* v_a_4416_; lean_object* v___x_4417_; lean_object* v___x_4419_; uint8_t v_isShared_4420_; uint8_t v_isSharedCheck_4430_; 
v_a_4416_ = lean_ctor_get(v___x_4415_, 0);
lean_inc(v_a_4416_);
lean_dec_ref_known(v___x_4415_, 1);
v___x_4417_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_4395_, v_a_4416_, v___y_4401_);
v_isSharedCheck_4430_ = !lean_is_exclusive(v___x_4417_);
if (v_isSharedCheck_4430_ == 0)
{
lean_object* v_unused_4431_; 
v_unused_4431_ = lean_ctor_get(v___x_4417_, 0);
lean_dec(v_unused_4431_);
v___x_4419_ = v___x_4417_;
v_isShared_4420_ = v_isSharedCheck_4430_;
goto v_resetjp_4418_;
}
else
{
lean_dec(v___x_4417_);
v___x_4419_ = lean_box(0);
v_isShared_4420_ = v_isSharedCheck_4430_;
goto v_resetjp_4418_;
}
v_resetjp_4418_:
{
lean_object* v___x_4421_; size_t v_sz_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4428_; 
v___x_4421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4421_, 0, v_fvarIds_4397_);
lean_ctor_set(v___x_4421_, 1, v_givenNames_x27_4398_);
v_sz_4422_ = lean_array_size(v_fvars_4396_);
v___x_4423_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_4422_, v___x_4410_, v_fvars_4396_);
v___x_4424_ = l_Lean_Expr_mvarId_x21(v_a_4408_);
lean_dec(v_a_4408_);
v___x_4425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4425_, 0, v___x_4423_);
lean_ctor_set(v___x_4425_, 1, v___x_4424_);
v___x_4426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4426_, 0, v___x_4421_);
lean_ctor_set(v___x_4426_, 1, v___x_4425_);
if (v_isShared_4420_ == 0)
{
lean_ctor_set(v___x_4419_, 0, v___x_4426_);
v___x_4428_ = v___x_4419_;
goto v_reusejp_4427_;
}
else
{
lean_object* v_reuseFailAlloc_4429_; 
v_reuseFailAlloc_4429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4429_, 0, v___x_4426_);
v___x_4428_ = v_reuseFailAlloc_4429_;
goto v_reusejp_4427_;
}
v_reusejp_4427_:
{
return v___x_4428_;
}
}
}
else
{
lean_object* v_a_4432_; lean_object* v___x_4434_; uint8_t v_isShared_4435_; uint8_t v_isSharedCheck_4439_; 
lean_dec(v_a_4408_);
lean_dec(v_givenNames_x27_4398_);
lean_dec_ref(v_fvarIds_4397_);
lean_dec_ref(v_fvars_4396_);
lean_dec(v_mvarId_4395_);
v_a_4432_ = lean_ctor_get(v___x_4415_, 0);
v_isSharedCheck_4439_ = !lean_is_exclusive(v___x_4415_);
if (v_isSharedCheck_4439_ == 0)
{
v___x_4434_ = v___x_4415_;
v_isShared_4435_ = v_isSharedCheck_4439_;
goto v_resetjp_4433_;
}
else
{
lean_inc(v_a_4432_);
lean_dec(v___x_4415_);
v___x_4434_ = lean_box(0);
v_isShared_4435_ = v_isSharedCheck_4439_;
goto v_resetjp_4433_;
}
v_resetjp_4433_:
{
lean_object* v___x_4437_; 
if (v_isShared_4435_ == 0)
{
v___x_4437_ = v___x_4434_;
goto v_reusejp_4436_;
}
else
{
lean_object* v_reuseFailAlloc_4438_; 
v_reuseFailAlloc_4438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4438_, 0, v_a_4432_);
v___x_4437_ = v_reuseFailAlloc_4438_;
goto v_reusejp_4436_;
}
v_reusejp_4436_:
{
return v___x_4437_;
}
}
}
}
else
{
lean_object* v_a_4440_; lean_object* v___x_4442_; uint8_t v_isShared_4443_; uint8_t v_isSharedCheck_4447_; 
lean_dec(v_givenNames_x27_4398_);
lean_dec_ref(v_fvarIds_4397_);
lean_dec_ref(v_fvars_4396_);
lean_dec(v_mvarId_4395_);
v_a_4440_ = lean_ctor_get(v___x_4407_, 0);
v_isSharedCheck_4447_ = !lean_is_exclusive(v___x_4407_);
if (v_isSharedCheck_4447_ == 0)
{
v___x_4442_ = v___x_4407_;
v_isShared_4443_ = v_isSharedCheck_4447_;
goto v_resetjp_4441_;
}
else
{
lean_inc(v_a_4440_);
lean_dec(v___x_4407_);
v___x_4442_ = lean_box(0);
v_isShared_4443_ = v_isSharedCheck_4447_;
goto v_resetjp_4441_;
}
v_resetjp_4441_:
{
lean_object* v___x_4445_; 
if (v_isShared_4443_ == 0)
{
v___x_4445_ = v___x_4442_;
goto v_reusejp_4444_;
}
else
{
lean_object* v_reuseFailAlloc_4446_; 
v_reuseFailAlloc_4446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4446_, 0, v_a_4440_);
v___x_4445_ = v_reuseFailAlloc_4446_;
goto v_reusejp_4444_;
}
v_reusejp_4444_:
{
return v___x_4445_;
}
}
}
}
else
{
lean_object* v_a_4448_; lean_object* v___x_4450_; uint8_t v_isShared_4451_; uint8_t v_isSharedCheck_4455_; 
lean_dec_ref(v_targetNew_4399_);
lean_dec(v_givenNames_x27_4398_);
lean_dec_ref(v_fvarIds_4397_);
lean_dec_ref(v_fvars_4396_);
lean_dec(v_mvarId_4395_);
v_a_4448_ = lean_ctor_get(v___x_4405_, 0);
v_isSharedCheck_4455_ = !lean_is_exclusive(v___x_4405_);
if (v_isSharedCheck_4455_ == 0)
{
v___x_4450_ = v___x_4405_;
v_isShared_4451_ = v_isSharedCheck_4455_;
goto v_resetjp_4449_;
}
else
{
lean_inc(v_a_4448_);
lean_dec(v___x_4405_);
v___x_4450_ = lean_box(0);
v_isShared_4451_ = v_isSharedCheck_4455_;
goto v_resetjp_4449_;
}
v_resetjp_4449_:
{
lean_object* v___x_4453_; 
if (v_isShared_4451_ == 0)
{
v___x_4453_ = v___x_4450_;
goto v_reusejp_4452_;
}
else
{
lean_object* v_reuseFailAlloc_4454_; 
v_reuseFailAlloc_4454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4454_, 0, v_a_4448_);
v___x_4453_ = v_reuseFailAlloc_4454_;
goto v_reusejp_4452_;
}
v_reusejp_4452_:
{
return v___x_4453_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__0___boxed(lean_object* v_mvarId_4456_, lean_object* v_fvars_4457_, lean_object* v_fvarIds_4458_, lean_object* v_givenNames_x27_4459_, lean_object* v_targetNew_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_){
_start:
{
lean_object* v_res_4466_; 
v_res_4466_ = l_Lean_MVarId_extractLetsLocalDecl___lam__0(v_mvarId_4456_, v_fvars_4457_, v_fvarIds_4458_, v_givenNames_x27_4459_, v_targetNew_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_);
lean_dec(v___y_4464_);
lean_dec_ref(v___y_4463_);
lean_dec(v___y_4462_);
lean_dec_ref(v___y_4461_);
return v_res_4466_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__1(lean_object* v___x_4467_, lean_object* v_binderName_4468_, lean_object* v_body_4469_, uint8_t v_binderInfo_4470_, lean_object* v___f_4471_, lean_object* v_binderType_4472_, lean_object* v___x_4473_, lean_object* v_mvarId_4474_, lean_object* v_fvarIds_4475_, lean_object* v_es_4476_, lean_object* v_givenNames_x27_4477_, lean_object* v___y_4478_, lean_object* v___y_4479_, lean_object* v___y_4480_, lean_object* v___y_4481_){
_start:
{
lean_object* v___x_4483_; lean_object* v___x_4484_; lean_object* v___x_4488_; uint8_t v___x_4489_; 
v___x_4483_ = lean_unsigned_to_nat(0u);
v___x_4484_ = lean_array_get_borrowed(v___x_4467_, v_es_4476_, v___x_4483_);
v___x_4488_ = lean_array_get_size(v_fvarIds_4475_);
v___x_4489_ = lean_nat_dec_eq(v___x_4488_, v___x_4483_);
if (v___x_4489_ == 0)
{
lean_dec(v_mvarId_4474_);
lean_dec(v___x_4473_);
goto v___jp_4485_;
}
else
{
uint8_t v___x_4490_; 
v___x_4490_ = lean_expr_eqv(v_binderType_4472_, v___x_4484_);
if (v___x_4490_ == 0)
{
lean_dec(v_mvarId_4474_);
lean_dec(v___x_4473_);
goto v___jp_4485_;
}
else
{
lean_object* v___x_4491_; 
v___x_4491_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4473_, v_mvarId_4474_, v___y_4478_, v___y_4479_, v___y_4480_, v___y_4481_);
if (lean_ptr_tag(v___x_4491_) == 0)
{
lean_dec_ref_known(v___x_4491_, 1);
goto v___jp_4485_;
}
else
{
lean_object* v_a_4492_; lean_object* v___x_4494_; uint8_t v_isShared_4495_; uint8_t v_isSharedCheck_4499_; 
lean_dec(v_givenNames_x27_4477_);
lean_dec_ref(v_fvarIds_4475_);
lean_dec_ref(v___f_4471_);
lean_dec_ref(v_body_4469_);
lean_dec(v_binderName_4468_);
v_a_4492_ = lean_ctor_get(v___x_4491_, 0);
v_isSharedCheck_4499_ = !lean_is_exclusive(v___x_4491_);
if (v_isSharedCheck_4499_ == 0)
{
v___x_4494_ = v___x_4491_;
v_isShared_4495_ = v_isSharedCheck_4499_;
goto v_resetjp_4493_;
}
else
{
lean_inc(v_a_4492_);
lean_dec(v___x_4491_);
v___x_4494_ = lean_box(0);
v_isShared_4495_ = v_isSharedCheck_4499_;
goto v_resetjp_4493_;
}
v_resetjp_4493_:
{
lean_object* v___x_4497_; 
if (v_isShared_4495_ == 0)
{
v___x_4497_ = v___x_4494_;
goto v_reusejp_4496_;
}
else
{
lean_object* v_reuseFailAlloc_4498_; 
v_reuseFailAlloc_4498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4498_, 0, v_a_4492_);
v___x_4497_ = v_reuseFailAlloc_4498_;
goto v_reusejp_4496_;
}
v_reusejp_4496_:
{
return v___x_4497_;
}
}
}
}
}
v___jp_4485_:
{
lean_object* v___x_4486_; lean_object* v___x_4487_; 
lean_inc(v___x_4484_);
v___x_4486_ = l_Lean_Expr_forallE___override(v_binderName_4468_, v___x_4484_, v_body_4469_, v_binderInfo_4470_);
lean_inc(v___y_4481_);
lean_inc_ref(v___y_4480_);
lean_inc(v___y_4479_);
lean_inc_ref(v___y_4478_);
v___x_4487_ = lean_apply_8(v___f_4471_, v_fvarIds_4475_, v_givenNames_x27_4477_, v___x_4486_, v___y_4478_, v___y_4479_, v___y_4480_, v___y_4481_, lean_box(0));
return v___x_4487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__1___boxed(lean_object* v___x_4500_, lean_object* v_binderName_4501_, lean_object* v_body_4502_, lean_object* v_binderInfo_4503_, lean_object* v___f_4504_, lean_object* v_binderType_4505_, lean_object* v___x_4506_, lean_object* v_mvarId_4507_, lean_object* v_fvarIds_4508_, lean_object* v_es_4509_, lean_object* v_givenNames_x27_4510_, lean_object* v___y_4511_, lean_object* v___y_4512_, lean_object* v___y_4513_, lean_object* v___y_4514_, lean_object* v___y_4515_){
_start:
{
uint8_t v_binderInfo_1639__boxed_4516_; lean_object* v_res_4517_; 
v_binderInfo_1639__boxed_4516_ = lean_unbox(v_binderInfo_4503_);
v_res_4517_ = l_Lean_MVarId_extractLetsLocalDecl___lam__1(v___x_4500_, v_binderName_4501_, v_body_4502_, v_binderInfo_1639__boxed_4516_, v___f_4504_, v_binderType_4505_, v___x_4506_, v_mvarId_4507_, v_fvarIds_4508_, v_es_4509_, v_givenNames_x27_4510_, v___y_4511_, v___y_4512_, v___y_4513_, v___y_4514_);
lean_dec(v___y_4514_);
lean_dec_ref(v___y_4513_);
lean_dec(v___y_4512_);
lean_dec_ref(v___y_4511_);
lean_dec_ref(v_es_4509_);
lean_dec_ref(v_binderType_4505_);
lean_dec_ref(v___x_4500_);
return v_res_4517_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__2(lean_object* v___x_4518_, lean_object* v_declName_4519_, lean_object* v_body_4520_, uint8_t v_nondep_4521_, lean_object* v___f_4522_, lean_object* v_type_4523_, lean_object* v_value_4524_, lean_object* v___x_4525_, lean_object* v_mvarId_4526_, lean_object* v_fvarIds_4527_, lean_object* v_es_4528_, lean_object* v_givenNames_x27_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_){
_start:
{
lean_object* v___x_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; lean_object* v___x_4538_; lean_object* v___x_4542_; uint8_t v___x_4543_; 
v___x_4535_ = lean_unsigned_to_nat(0u);
v___x_4536_ = lean_array_get_borrowed(v___x_4518_, v_es_4528_, v___x_4535_);
v___x_4537_ = lean_unsigned_to_nat(1u);
v___x_4538_ = lean_array_get_borrowed(v___x_4518_, v_es_4528_, v___x_4537_);
v___x_4542_ = lean_array_get_size(v_fvarIds_4527_);
v___x_4543_ = lean_nat_dec_eq(v___x_4542_, v___x_4535_);
if (v___x_4543_ == 0)
{
lean_dec(v_mvarId_4526_);
lean_dec(v___x_4525_);
goto v___jp_4539_;
}
else
{
uint8_t v___x_4544_; 
v___x_4544_ = lean_expr_eqv(v_type_4523_, v___x_4536_);
if (v___x_4544_ == 0)
{
lean_dec(v_mvarId_4526_);
lean_dec(v___x_4525_);
goto v___jp_4539_;
}
else
{
uint8_t v___x_4545_; 
v___x_4545_ = lean_expr_eqv(v_value_4524_, v___x_4538_);
if (v___x_4545_ == 0)
{
lean_dec(v_mvarId_4526_);
lean_dec(v___x_4525_);
goto v___jp_4539_;
}
else
{
lean_object* v___x_4546_; 
v___x_4546_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4525_, v_mvarId_4526_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_);
if (lean_ptr_tag(v___x_4546_) == 0)
{
lean_dec_ref_known(v___x_4546_, 1);
goto v___jp_4539_;
}
else
{
lean_object* v_a_4547_; lean_object* v___x_4549_; uint8_t v_isShared_4550_; uint8_t v_isSharedCheck_4554_; 
lean_dec(v_givenNames_x27_4529_);
lean_dec_ref(v_fvarIds_4527_);
lean_dec_ref(v___f_4522_);
lean_dec_ref(v_body_4520_);
lean_dec(v_declName_4519_);
v_a_4547_ = lean_ctor_get(v___x_4546_, 0);
v_isSharedCheck_4554_ = !lean_is_exclusive(v___x_4546_);
if (v_isSharedCheck_4554_ == 0)
{
v___x_4549_ = v___x_4546_;
v_isShared_4550_ = v_isSharedCheck_4554_;
goto v_resetjp_4548_;
}
else
{
lean_inc(v_a_4547_);
lean_dec(v___x_4546_);
v___x_4549_ = lean_box(0);
v_isShared_4550_ = v_isSharedCheck_4554_;
goto v_resetjp_4548_;
}
v_resetjp_4548_:
{
lean_object* v___x_4552_; 
if (v_isShared_4550_ == 0)
{
v___x_4552_ = v___x_4549_;
goto v_reusejp_4551_;
}
else
{
lean_object* v_reuseFailAlloc_4553_; 
v_reuseFailAlloc_4553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4553_, 0, v_a_4547_);
v___x_4552_ = v_reuseFailAlloc_4553_;
goto v_reusejp_4551_;
}
v_reusejp_4551_:
{
return v___x_4552_;
}
}
}
}
}
}
v___jp_4539_:
{
lean_object* v___x_4540_; lean_object* v___x_4541_; 
lean_inc(v___x_4538_);
lean_inc(v___x_4536_);
v___x_4540_ = l_Lean_Expr_letE___override(v_declName_4519_, v___x_4536_, v___x_4538_, v_body_4520_, v_nondep_4521_);
lean_inc(v___y_4533_);
lean_inc_ref(v___y_4532_);
lean_inc(v___y_4531_);
lean_inc_ref(v___y_4530_);
v___x_4541_ = lean_apply_8(v___f_4522_, v_fvarIds_4527_, v_givenNames_x27_4529_, v___x_4540_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_, lean_box(0));
return v___x_4541_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__2___boxed(lean_object** _args){
lean_object* v___x_4555_ = _args[0];
lean_object* v_declName_4556_ = _args[1];
lean_object* v_body_4557_ = _args[2];
lean_object* v_nondep_4558_ = _args[3];
lean_object* v___f_4559_ = _args[4];
lean_object* v_type_4560_ = _args[5];
lean_object* v_value_4561_ = _args[6];
lean_object* v___x_4562_ = _args[7];
lean_object* v_mvarId_4563_ = _args[8];
lean_object* v_fvarIds_4564_ = _args[9];
lean_object* v_es_4565_ = _args[10];
lean_object* v_givenNames_x27_4566_ = _args[11];
lean_object* v___y_4567_ = _args[12];
lean_object* v___y_4568_ = _args[13];
lean_object* v___y_4569_ = _args[14];
lean_object* v___y_4570_ = _args[15];
lean_object* v___y_4571_ = _args[16];
_start:
{
uint8_t v_nondep_1710__boxed_4572_; lean_object* v_res_4573_; 
v_nondep_1710__boxed_4572_ = lean_unbox(v_nondep_4558_);
v_res_4573_ = l_Lean_MVarId_extractLetsLocalDecl___lam__2(v___x_4555_, v_declName_4556_, v_body_4557_, v_nondep_1710__boxed_4572_, v___f_4559_, v_type_4560_, v_value_4561_, v___x_4562_, v_mvarId_4563_, v_fvarIds_4564_, v_es_4565_, v_givenNames_x27_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_);
lean_dec(v___y_4570_);
lean_dec_ref(v___y_4569_);
lean_dec(v___y_4568_);
lean_dec_ref(v___y_4567_);
lean_dec_ref(v_es_4565_);
lean_dec_ref(v_value_4561_);
lean_dec_ref(v_type_4560_);
lean_dec_ref(v___x_4555_);
return v_res_4573_;
}
}
static lean_object* _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2(void){
_start:
{
lean_object* v___x_4577_; lean_object* v___x_4578_; 
v___x_4577_ = ((lean_object*)(l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__1));
v___x_4578_ = l_Lean_MessageData_ofFormat(v___x_4577_);
return v___x_4578_;
}
}
static lean_object* _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3(void){
_start:
{
lean_object* v___x_4579_; lean_object* v___x_4580_; 
v___x_4579_ = lean_obj_once(&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2, &l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2_once, _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2);
v___x_4580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4580_, 0, v___x_4579_);
return v___x_4580_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3(lean_object* v_mvarId_4581_, lean_object* v___x_4582_, lean_object* v___f_4583_, lean_object* v___x_4584_, lean_object* v_givenNames_4585_, lean_object* v_config_4586_, lean_object* v___y_4587_, lean_object* v___y_4588_, lean_object* v___y_4589_, lean_object* v___y_4590_){
_start:
{
lean_object* v___x_4592_; 
lean_inc(v_mvarId_4581_);
v___x_4592_ = l_Lean_MVarId_getType(v_mvarId_4581_, v___y_4587_, v___y_4588_, v___y_4589_, v___y_4590_);
if (lean_ptr_tag(v___x_4592_) == 0)
{
lean_object* v_a_4593_; 
v_a_4593_ = lean_ctor_get(v___x_4592_, 0);
lean_inc(v_a_4593_);
lean_dec_ref_known(v___x_4592_, 1);
switch(lean_obj_tag(v_a_4593_))
{
case 7:
{
lean_object* v_binderName_4594_; lean_object* v_binderType_4595_; lean_object* v_body_4596_; uint8_t v_binderInfo_4597_; lean_object* v___x_4598_; lean_object* v___f_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; 
v_binderName_4594_ = lean_ctor_get(v_a_4593_, 0);
lean_inc(v_binderName_4594_);
v_binderType_4595_ = lean_ctor_get(v_a_4593_, 1);
lean_inc_ref_n(v_binderType_4595_, 2);
v_body_4596_ = lean_ctor_get(v_a_4593_, 2);
lean_inc_ref(v_body_4596_);
v_binderInfo_4597_ = lean_ctor_get_uint8(v_a_4593_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_4593_, 3);
v___x_4598_ = lean_box(v_binderInfo_4597_);
v___f_4599_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__1___boxed), 16, 8);
lean_closure_set(v___f_4599_, 0, v___x_4582_);
lean_closure_set(v___f_4599_, 1, v_binderName_4594_);
lean_closure_set(v___f_4599_, 2, v_body_4596_);
lean_closure_set(v___f_4599_, 3, v___x_4598_);
lean_closure_set(v___f_4599_, 4, v___f_4583_);
lean_closure_set(v___f_4599_, 5, v_binderType_4595_);
lean_closure_set(v___f_4599_, 6, v___x_4584_);
lean_closure_set(v___f_4599_, 7, v_mvarId_4581_);
v___x_4600_ = lean_unsigned_to_nat(1u);
v___x_4601_ = lean_mk_empty_array_with_capacity(v___x_4600_);
v___x_4602_ = lean_array_push(v___x_4601_, v_binderType_4595_);
v___x_4603_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_4602_, v_givenNames_4585_, v___f_4599_, v_config_4586_, v___y_4587_, v___y_4588_, v___y_4589_, v___y_4590_);
return v___x_4603_;
}
case 8:
{
lean_object* v_declName_4604_; lean_object* v_type_4605_; lean_object* v_value_4606_; lean_object* v_body_4607_; uint8_t v_nondep_4608_; lean_object* v___x_4609_; lean_object* v___f_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; 
v_declName_4604_ = lean_ctor_get(v_a_4593_, 0);
lean_inc(v_declName_4604_);
v_type_4605_ = lean_ctor_get(v_a_4593_, 1);
lean_inc_ref_n(v_type_4605_, 2);
v_value_4606_ = lean_ctor_get(v_a_4593_, 2);
lean_inc_ref_n(v_value_4606_, 2);
v_body_4607_ = lean_ctor_get(v_a_4593_, 3);
lean_inc_ref(v_body_4607_);
v_nondep_4608_ = lean_ctor_get_uint8(v_a_4593_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_a_4593_, 4);
v___x_4609_ = lean_box(v_nondep_4608_);
v___f_4610_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__2___boxed), 17, 9);
lean_closure_set(v___f_4610_, 0, v___x_4582_);
lean_closure_set(v___f_4610_, 1, v_declName_4604_);
lean_closure_set(v___f_4610_, 2, v_body_4607_);
lean_closure_set(v___f_4610_, 3, v___x_4609_);
lean_closure_set(v___f_4610_, 4, v___f_4583_);
lean_closure_set(v___f_4610_, 5, v_type_4605_);
lean_closure_set(v___f_4610_, 6, v_value_4606_);
lean_closure_set(v___f_4610_, 7, v___x_4584_);
lean_closure_set(v___f_4610_, 8, v_mvarId_4581_);
v___x_4611_ = lean_unsigned_to_nat(2u);
v___x_4612_ = lean_mk_empty_array_with_capacity(v___x_4611_);
v___x_4613_ = lean_array_push(v___x_4612_, v_type_4605_);
v___x_4614_ = lean_array_push(v___x_4613_, v_value_4606_);
v___x_4615_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_4614_, v_givenNames_4585_, v___f_4610_, v_config_4586_, v___y_4587_, v___y_4588_, v___y_4589_, v___y_4590_);
return v___x_4615_;
}
default: 
{
lean_object* v___x_4616_; lean_object* v___x_4617_; lean_object* v___x_4618_; 
lean_dec(v_a_4593_);
lean_dec(v_givenNames_4585_);
lean_dec_ref(v___f_4583_);
lean_dec_ref(v___x_4582_);
v___x_4616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4616_, 0, v_mvarId_4581_);
v___x_4617_ = lean_obj_once(&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3, &l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3_once, _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3);
v___x_4618_ = l_Lean_Meta_throwTacticEx___redArg(v___x_4584_, v___x_4616_, v___x_4617_, v___y_4587_, v___y_4588_, v___y_4589_, v___y_4590_);
return v___x_4618_;
}
}
}
else
{
lean_object* v_a_4619_; lean_object* v___x_4621_; uint8_t v_isShared_4622_; uint8_t v_isSharedCheck_4626_; 
lean_dec(v_givenNames_4585_);
lean_dec(v___x_4584_);
lean_dec_ref(v___f_4583_);
lean_dec_ref(v___x_4582_);
lean_dec(v_mvarId_4581_);
v_a_4619_ = lean_ctor_get(v___x_4592_, 0);
v_isSharedCheck_4626_ = !lean_is_exclusive(v___x_4592_);
if (v_isSharedCheck_4626_ == 0)
{
v___x_4621_ = v___x_4592_;
v_isShared_4622_ = v_isSharedCheck_4626_;
goto v_resetjp_4620_;
}
else
{
lean_inc(v_a_4619_);
lean_dec(v___x_4592_);
v___x_4621_ = lean_box(0);
v_isShared_4622_ = v_isSharedCheck_4626_;
goto v_resetjp_4620_;
}
v_resetjp_4620_:
{
lean_object* v___x_4624_; 
if (v_isShared_4622_ == 0)
{
v___x_4624_ = v___x_4621_;
goto v_reusejp_4623_;
}
else
{
lean_object* v_reuseFailAlloc_4625_; 
v_reuseFailAlloc_4625_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4625_, 0, v_a_4619_);
v___x_4624_ = v_reuseFailAlloc_4625_;
goto v_reusejp_4623_;
}
v_reusejp_4623_:
{
return v___x_4624_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___boxed(lean_object* v_mvarId_4627_, lean_object* v___x_4628_, lean_object* v___f_4629_, lean_object* v___x_4630_, lean_object* v_givenNames_4631_, lean_object* v_config_4632_, lean_object* v___y_4633_, lean_object* v___y_4634_, lean_object* v___y_4635_, lean_object* v___y_4636_, lean_object* v___y_4637_){
_start:
{
lean_object* v_res_4638_; 
v_res_4638_ = l_Lean_MVarId_extractLetsLocalDecl___lam__3(v_mvarId_4627_, v___x_4628_, v___f_4629_, v___x_4630_, v_givenNames_4631_, v_config_4632_, v___y_4633_, v___y_4634_, v___y_4635_, v___y_4636_);
lean_dec(v___y_4636_);
lean_dec_ref(v___y_4635_);
lean_dec(v___y_4634_);
lean_dec_ref(v___y_4633_);
lean_dec_ref(v_config_4632_);
return v_res_4638_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__4(lean_object* v___x_4639_, lean_object* v___x_4640_, lean_object* v_givenNames_4641_, lean_object* v_config_4642_, lean_object* v_mvarId_4643_, lean_object* v_fvars_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_, lean_object* v___y_4648_){
_start:
{
lean_object* v___f_4650_; lean_object* v___f_4651_; lean_object* v___x_4652_; 
lean_inc_n(v_mvarId_4643_, 2);
v___f_4650_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__0___boxed), 10, 2);
lean_closure_set(v___f_4650_, 0, v_mvarId_4643_);
lean_closure_set(v___f_4650_, 1, v_fvars_4644_);
v___f_4651_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__3___boxed), 11, 6);
lean_closure_set(v___f_4651_, 0, v_mvarId_4643_);
lean_closure_set(v___f_4651_, 1, v___x_4639_);
lean_closure_set(v___f_4651_, 2, v___f_4650_);
lean_closure_set(v___f_4651_, 3, v___x_4640_);
lean_closure_set(v___f_4651_, 4, v_givenNames_4641_);
lean_closure_set(v___f_4651_, 5, v_config_4642_);
v___x_4652_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4643_, v___f_4651_, v___y_4645_, v___y_4646_, v___y_4647_, v___y_4648_);
return v___x_4652_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__4___boxed(lean_object* v___x_4653_, lean_object* v___x_4654_, lean_object* v_givenNames_4655_, lean_object* v_config_4656_, lean_object* v_mvarId_4657_, lean_object* v_fvars_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_, lean_object* v___y_4661_, lean_object* v___y_4662_, lean_object* v___y_4663_){
_start:
{
lean_object* v_res_4664_; 
v_res_4664_ = l_Lean_MVarId_extractLetsLocalDecl___lam__4(v___x_4653_, v___x_4654_, v_givenNames_4655_, v_config_4656_, v_mvarId_4657_, v_fvars_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_);
lean_dec(v___y_4662_);
lean_dec_ref(v___y_4661_);
lean_dec(v___y_4660_);
lean_dec_ref(v___y_4659_);
return v_res_4664_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl(lean_object* v_mvarId_4665_, lean_object* v_fvarId_4666_, lean_object* v_givenNames_4667_, lean_object* v_config_4668_, lean_object* v_a_4669_, lean_object* v_a_4670_, lean_object* v_a_4671_, lean_object* v_a_4672_){
_start:
{
lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___f_4676_; lean_object* v___x_4677_; 
v___x_4674_ = l_Lean_instInhabitedExpr;
v___x_4675_ = ((lean_object*)(l_Lean_MVarId_extractLets___closed__1));
v___f_4676_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__4___boxed), 11, 4);
lean_closure_set(v___f_4676_, 0, v___x_4674_);
lean_closure_set(v___f_4676_, 1, v___x_4675_);
lean_closure_set(v___f_4676_, 2, v_givenNames_4667_);
lean_closure_set(v___f_4676_, 3, v_config_4668_);
lean_inc(v_mvarId_4665_);
v___x_4677_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4665_, v___x_4675_, v_a_4669_, v_a_4670_, v_a_4671_, v_a_4672_);
if (lean_ptr_tag(v___x_4677_) == 0)
{
lean_object* v___x_4678_; lean_object* v___x_4679_; lean_object* v___x_4680_; uint8_t v___x_4681_; lean_object* v___x_4682_; 
lean_dec_ref_known(v___x_4677_, 1);
v___x_4678_ = lean_unsigned_to_nat(1u);
v___x_4679_ = lean_mk_empty_array_with_capacity(v___x_4678_);
v___x_4680_ = lean_array_push(v___x_4679_, v_fvarId_4666_);
v___x_4681_ = 0;
v___x_4682_ = l_Lean_MVarId_withReverted___redArg(v_mvarId_4665_, v___x_4680_, v___f_4676_, v___x_4681_, v_a_4669_, v_a_4670_, v_a_4671_, v_a_4672_);
return v___x_4682_;
}
else
{
lean_object* v_a_4683_; lean_object* v___x_4685_; uint8_t v_isShared_4686_; uint8_t v_isSharedCheck_4690_; 
lean_dec_ref(v___f_4676_);
lean_dec(v_fvarId_4666_);
lean_dec(v_mvarId_4665_);
v_a_4683_ = lean_ctor_get(v___x_4677_, 0);
v_isSharedCheck_4690_ = !lean_is_exclusive(v___x_4677_);
if (v_isSharedCheck_4690_ == 0)
{
v___x_4685_ = v___x_4677_;
v_isShared_4686_ = v_isSharedCheck_4690_;
goto v_resetjp_4684_;
}
else
{
lean_inc(v_a_4683_);
lean_dec(v___x_4677_);
v___x_4685_ = lean_box(0);
v_isShared_4686_ = v_isSharedCheck_4690_;
goto v_resetjp_4684_;
}
v_resetjp_4684_:
{
lean_object* v___x_4688_; 
if (v_isShared_4686_ == 0)
{
v___x_4688_ = v___x_4685_;
goto v_reusejp_4687_;
}
else
{
lean_object* v_reuseFailAlloc_4689_; 
v_reuseFailAlloc_4689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4689_, 0, v_a_4683_);
v___x_4688_ = v_reuseFailAlloc_4689_;
goto v_reusejp_4687_;
}
v_reusejp_4687_:
{
return v___x_4688_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___boxed(lean_object* v_mvarId_4691_, lean_object* v_fvarId_4692_, lean_object* v_givenNames_4693_, lean_object* v_config_4694_, lean_object* v_a_4695_, lean_object* v_a_4696_, lean_object* v_a_4697_, lean_object* v_a_4698_, lean_object* v_a_4699_){
_start:
{
lean_object* v_res_4700_; 
v_res_4700_ = l_Lean_MVarId_extractLetsLocalDecl(v_mvarId_4691_, v_fvarId_4692_, v_givenNames_4693_, v_config_4694_, v_a_4695_, v_a_4696_, v_a_4697_, v_a_4698_);
lean_dec(v_a_4698_);
lean_dec_ref(v_a_4697_);
lean_dec(v_a_4696_);
lean_dec_ref(v_a_4695_);
return v_res_4700_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___lam__0(lean_object* v_mvarId_4701_, lean_object* v___x_4702_, lean_object* v_config_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_){
_start:
{
lean_object* v___x_4709_; 
lean_inc(v___x_4702_);
lean_inc(v_mvarId_4701_);
v___x_4709_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4701_, v___x_4702_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_);
if (lean_ptr_tag(v___x_4709_) == 0)
{
lean_object* v___x_4710_; 
lean_dec_ref_known(v___x_4709_, 1);
lean_inc(v_mvarId_4701_);
v___x_4710_ = l_Lean_MVarId_getType(v_mvarId_4701_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_);
if (lean_ptr_tag(v___x_4710_) == 0)
{
lean_object* v_a_4711_; lean_object* v___x_4712_; 
v_a_4711_ = lean_ctor_get(v___x_4710_, 0);
lean_inc_n(v_a_4711_, 2);
lean_dec_ref_known(v___x_4710_, 1);
v___x_4712_ = l_Lean_Meta_liftLets(v_a_4711_, v_config_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_);
if (lean_ptr_tag(v___x_4712_) == 0)
{
lean_object* v_a_4713_; uint8_t v___x_4714_; 
v_a_4713_ = lean_ctor_get(v___x_4712_, 0);
lean_inc(v_a_4713_);
lean_dec_ref_known(v___x_4712_, 1);
v___x_4714_ = lean_expr_eqv(v_a_4711_, v_a_4713_);
lean_dec(v_a_4711_);
if (v___x_4714_ == 0)
{
lean_object* v___x_4715_; 
lean_dec(v___x_4702_);
v___x_4715_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4701_, v_a_4713_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_);
return v___x_4715_;
}
else
{
lean_object* v___x_4716_; 
lean_inc(v_mvarId_4701_);
v___x_4716_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4702_, v_mvarId_4701_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_);
if (lean_ptr_tag(v___x_4716_) == 0)
{
lean_object* v___x_4717_; 
lean_dec_ref_known(v___x_4716_, 1);
v___x_4717_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4701_, v_a_4713_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_);
return v___x_4717_;
}
else
{
lean_object* v_a_4718_; lean_object* v___x_4720_; uint8_t v_isShared_4721_; uint8_t v_isSharedCheck_4725_; 
lean_dec(v_a_4713_);
lean_dec(v_mvarId_4701_);
v_a_4718_ = lean_ctor_get(v___x_4716_, 0);
v_isSharedCheck_4725_ = !lean_is_exclusive(v___x_4716_);
if (v_isSharedCheck_4725_ == 0)
{
v___x_4720_ = v___x_4716_;
v_isShared_4721_ = v_isSharedCheck_4725_;
goto v_resetjp_4719_;
}
else
{
lean_inc(v_a_4718_);
lean_dec(v___x_4716_);
v___x_4720_ = lean_box(0);
v_isShared_4721_ = v_isSharedCheck_4725_;
goto v_resetjp_4719_;
}
v_resetjp_4719_:
{
lean_object* v___x_4723_; 
if (v_isShared_4721_ == 0)
{
v___x_4723_ = v___x_4720_;
goto v_reusejp_4722_;
}
else
{
lean_object* v_reuseFailAlloc_4724_; 
v_reuseFailAlloc_4724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4724_, 0, v_a_4718_);
v___x_4723_ = v_reuseFailAlloc_4724_;
goto v_reusejp_4722_;
}
v_reusejp_4722_:
{
return v___x_4723_;
}
}
}
}
}
else
{
lean_object* v_a_4726_; lean_object* v___x_4728_; uint8_t v_isShared_4729_; uint8_t v_isSharedCheck_4733_; 
lean_dec(v_a_4711_);
lean_dec(v___x_4702_);
lean_dec(v_mvarId_4701_);
v_a_4726_ = lean_ctor_get(v___x_4712_, 0);
v_isSharedCheck_4733_ = !lean_is_exclusive(v___x_4712_);
if (v_isSharedCheck_4733_ == 0)
{
v___x_4728_ = v___x_4712_;
v_isShared_4729_ = v_isSharedCheck_4733_;
goto v_resetjp_4727_;
}
else
{
lean_inc(v_a_4726_);
lean_dec(v___x_4712_);
v___x_4728_ = lean_box(0);
v_isShared_4729_ = v_isSharedCheck_4733_;
goto v_resetjp_4727_;
}
v_resetjp_4727_:
{
lean_object* v___x_4731_; 
if (v_isShared_4729_ == 0)
{
v___x_4731_ = v___x_4728_;
goto v_reusejp_4730_;
}
else
{
lean_object* v_reuseFailAlloc_4732_; 
v_reuseFailAlloc_4732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4732_, 0, v_a_4726_);
v___x_4731_ = v_reuseFailAlloc_4732_;
goto v_reusejp_4730_;
}
v_reusejp_4730_:
{
return v___x_4731_;
}
}
}
}
else
{
lean_object* v_a_4734_; lean_object* v___x_4736_; uint8_t v_isShared_4737_; uint8_t v_isSharedCheck_4741_; 
lean_dec_ref(v_config_4703_);
lean_dec(v___x_4702_);
lean_dec(v_mvarId_4701_);
v_a_4734_ = lean_ctor_get(v___x_4710_, 0);
v_isSharedCheck_4741_ = !lean_is_exclusive(v___x_4710_);
if (v_isSharedCheck_4741_ == 0)
{
v___x_4736_ = v___x_4710_;
v_isShared_4737_ = v_isSharedCheck_4741_;
goto v_resetjp_4735_;
}
else
{
lean_inc(v_a_4734_);
lean_dec(v___x_4710_);
v___x_4736_ = lean_box(0);
v_isShared_4737_ = v_isSharedCheck_4741_;
goto v_resetjp_4735_;
}
v_resetjp_4735_:
{
lean_object* v___x_4739_; 
if (v_isShared_4737_ == 0)
{
v___x_4739_ = v___x_4736_;
goto v_reusejp_4738_;
}
else
{
lean_object* v_reuseFailAlloc_4740_; 
v_reuseFailAlloc_4740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4740_, 0, v_a_4734_);
v___x_4739_ = v_reuseFailAlloc_4740_;
goto v_reusejp_4738_;
}
v_reusejp_4738_:
{
return v___x_4739_;
}
}
}
}
else
{
lean_object* v_a_4742_; lean_object* v___x_4744_; uint8_t v_isShared_4745_; uint8_t v_isSharedCheck_4749_; 
lean_dec_ref(v_config_4703_);
lean_dec(v___x_4702_);
lean_dec(v_mvarId_4701_);
v_a_4742_ = lean_ctor_get(v___x_4709_, 0);
v_isSharedCheck_4749_ = !lean_is_exclusive(v___x_4709_);
if (v_isSharedCheck_4749_ == 0)
{
v___x_4744_ = v___x_4709_;
v_isShared_4745_ = v_isSharedCheck_4749_;
goto v_resetjp_4743_;
}
else
{
lean_inc(v_a_4742_);
lean_dec(v___x_4709_);
v___x_4744_ = lean_box(0);
v_isShared_4745_ = v_isSharedCheck_4749_;
goto v_resetjp_4743_;
}
v_resetjp_4743_:
{
lean_object* v___x_4747_; 
if (v_isShared_4745_ == 0)
{
v___x_4747_ = v___x_4744_;
goto v_reusejp_4746_;
}
else
{
lean_object* v_reuseFailAlloc_4748_; 
v_reuseFailAlloc_4748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4748_, 0, v_a_4742_);
v___x_4747_ = v_reuseFailAlloc_4748_;
goto v_reusejp_4746_;
}
v_reusejp_4746_:
{
return v___x_4747_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___lam__0___boxed(lean_object* v_mvarId_4750_, lean_object* v___x_4751_, lean_object* v_config_4752_, lean_object* v___y_4753_, lean_object* v___y_4754_, lean_object* v___y_4755_, lean_object* v___y_4756_, lean_object* v___y_4757_){
_start:
{
lean_object* v_res_4758_; 
v_res_4758_ = l_Lean_MVarId_liftLets___lam__0(v_mvarId_4750_, v___x_4751_, v_config_4752_, v___y_4753_, v___y_4754_, v___y_4755_, v___y_4756_);
lean_dec(v___y_4756_);
lean_dec_ref(v___y_4755_);
lean_dec(v___y_4754_);
lean_dec_ref(v___y_4753_);
return v_res_4758_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets(lean_object* v_mvarId_4762_, lean_object* v_config_4763_, lean_object* v_a_4764_, lean_object* v_a_4765_, lean_object* v_a_4766_, lean_object* v_a_4767_){
_start:
{
lean_object* v___x_4769_; lean_object* v___f_4770_; lean_object* v___x_4771_; 
v___x_4769_ = ((lean_object*)(l_Lean_MVarId_liftLets___closed__1));
lean_inc(v_mvarId_4762_);
v___f_4770_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLets___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4770_, 0, v_mvarId_4762_);
lean_closure_set(v___f_4770_, 1, v___x_4769_);
lean_closure_set(v___f_4770_, 2, v_config_4763_);
v___x_4771_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4762_, v___f_4770_, v_a_4764_, v_a_4765_, v_a_4766_, v_a_4767_);
return v___x_4771_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___boxed(lean_object* v_mvarId_4772_, lean_object* v_config_4773_, lean_object* v_a_4774_, lean_object* v_a_4775_, lean_object* v_a_4776_, lean_object* v_a_4777_, lean_object* v_a_4778_){
_start:
{
lean_object* v_res_4779_; 
v_res_4779_ = l_Lean_MVarId_liftLets(v_mvarId_4772_, v_config_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_);
lean_dec(v_a_4777_);
lean_dec_ref(v_a_4776_);
lean_dec(v_a_4775_);
lean_dec_ref(v_a_4774_);
return v_res_4779_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__0(lean_object* v_mvarId_4780_, lean_object* v_fvars_4781_, lean_object* v_targetNew_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_){
_start:
{
lean_object* v___x_4788_; 
v___x_4788_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4780_, v_targetNew_4782_, v___y_4783_, v___y_4784_, v___y_4785_, v___y_4786_);
if (lean_ptr_tag(v___x_4788_) == 0)
{
lean_object* v_a_4789_; lean_object* v___x_4791_; uint8_t v_isShared_4792_; uint8_t v_isSharedCheck_4802_; 
v_a_4789_ = lean_ctor_get(v___x_4788_, 0);
v_isSharedCheck_4802_ = !lean_is_exclusive(v___x_4788_);
if (v_isSharedCheck_4802_ == 0)
{
v___x_4791_ = v___x_4788_;
v_isShared_4792_ = v_isSharedCheck_4802_;
goto v_resetjp_4790_;
}
else
{
lean_inc(v_a_4789_);
lean_dec(v___x_4788_);
v___x_4791_ = lean_box(0);
v_isShared_4792_ = v_isSharedCheck_4802_;
goto v_resetjp_4790_;
}
v_resetjp_4790_:
{
lean_object* v___x_4793_; size_t v_sz_4794_; size_t v___x_4795_; lean_object* v___x_4796_; lean_object* v___x_4797_; lean_object* v___x_4798_; lean_object* v___x_4800_; 
v___x_4793_ = lean_box(0);
v_sz_4794_ = lean_array_size(v_fvars_4781_);
v___x_4795_ = ((size_t)0ULL);
v___x_4796_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_4794_, v___x_4795_, v_fvars_4781_);
v___x_4797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4797_, 0, v___x_4796_);
lean_ctor_set(v___x_4797_, 1, v_a_4789_);
v___x_4798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4798_, 0, v___x_4793_);
lean_ctor_set(v___x_4798_, 1, v___x_4797_);
if (v_isShared_4792_ == 0)
{
lean_ctor_set(v___x_4791_, 0, v___x_4798_);
v___x_4800_ = v___x_4791_;
goto v_reusejp_4799_;
}
else
{
lean_object* v_reuseFailAlloc_4801_; 
v_reuseFailAlloc_4801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4801_, 0, v___x_4798_);
v___x_4800_ = v_reuseFailAlloc_4801_;
goto v_reusejp_4799_;
}
v_reusejp_4799_:
{
return v___x_4800_;
}
}
}
else
{
lean_object* v_a_4803_; lean_object* v___x_4805_; uint8_t v_isShared_4806_; uint8_t v_isSharedCheck_4810_; 
lean_dec_ref(v_fvars_4781_);
v_a_4803_ = lean_ctor_get(v___x_4788_, 0);
v_isSharedCheck_4810_ = !lean_is_exclusive(v___x_4788_);
if (v_isSharedCheck_4810_ == 0)
{
v___x_4805_ = v___x_4788_;
v_isShared_4806_ = v_isSharedCheck_4810_;
goto v_resetjp_4804_;
}
else
{
lean_inc(v_a_4803_);
lean_dec(v___x_4788_);
v___x_4805_ = lean_box(0);
v_isShared_4806_ = v_isSharedCheck_4810_;
goto v_resetjp_4804_;
}
v_resetjp_4804_:
{
lean_object* v___x_4808_; 
if (v_isShared_4806_ == 0)
{
v___x_4808_ = v___x_4805_;
goto v_reusejp_4807_;
}
else
{
lean_object* v_reuseFailAlloc_4809_; 
v_reuseFailAlloc_4809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4809_, 0, v_a_4803_);
v___x_4808_ = v_reuseFailAlloc_4809_;
goto v_reusejp_4807_;
}
v_reusejp_4807_:
{
return v___x_4808_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__0___boxed(lean_object* v_mvarId_4811_, lean_object* v_fvars_4812_, lean_object* v_targetNew_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_, lean_object* v___y_4816_, lean_object* v___y_4817_, lean_object* v___y_4818_){
_start:
{
lean_object* v_res_4819_; 
v_res_4819_ = l_Lean_MVarId_liftLetsLocalDecl___lam__0(v_mvarId_4811_, v_fvars_4812_, v_targetNew_4813_, v___y_4814_, v___y_4815_, v___y_4816_, v___y_4817_);
lean_dec(v___y_4817_);
lean_dec_ref(v___y_4816_);
lean_dec(v___y_4815_);
lean_dec_ref(v___y_4814_);
return v_res_4819_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__1(lean_object* v_mvarId_4820_, lean_object* v_config_4821_, lean_object* v___f_4822_, lean_object* v___x_4823_, lean_object* v___y_4824_, lean_object* v___y_4825_, lean_object* v___y_4826_, lean_object* v___y_4827_){
_start:
{
lean_object* v___x_4829_; 
lean_inc(v_mvarId_4820_);
v___x_4829_ = l_Lean_MVarId_getType(v_mvarId_4820_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_);
if (lean_ptr_tag(v___x_4829_) == 0)
{
lean_object* v_a_4830_; 
v_a_4830_ = lean_ctor_get(v___x_4829_, 0);
lean_inc(v_a_4830_);
lean_dec_ref_known(v___x_4829_, 1);
switch(lean_obj_tag(v_a_4830_))
{
case 7:
{
lean_object* v_binderName_4831_; lean_object* v_binderType_4832_; lean_object* v_body_4833_; uint8_t v_binderInfo_4834_; lean_object* v___x_4835_; 
v_binderName_4831_ = lean_ctor_get(v_a_4830_, 0);
lean_inc(v_binderName_4831_);
v_binderType_4832_ = lean_ctor_get(v_a_4830_, 1);
lean_inc_ref_n(v_binderType_4832_, 2);
v_body_4833_ = lean_ctor_get(v_a_4830_, 2);
lean_inc_ref(v_body_4833_);
v_binderInfo_4834_ = lean_ctor_get_uint8(v_a_4830_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_4830_, 3);
v___x_4835_ = l_Lean_Meta_liftLets(v_binderType_4832_, v_config_4821_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_);
if (lean_ptr_tag(v___x_4835_) == 0)
{
lean_object* v_a_4836_; lean_object* v___y_4838_; lean_object* v___y_4839_; lean_object* v___y_4840_; lean_object* v___y_4841_; uint8_t v___x_4844_; 
v_a_4836_ = lean_ctor_get(v___x_4835_, 0);
lean_inc(v_a_4836_);
lean_dec_ref_known(v___x_4835_, 1);
v___x_4844_ = lean_expr_eqv(v_binderType_4832_, v_a_4836_);
lean_dec_ref(v_binderType_4832_);
if (v___x_4844_ == 0)
{
lean_dec(v___x_4823_);
lean_dec(v_mvarId_4820_);
v___y_4838_ = v___y_4824_;
v___y_4839_ = v___y_4825_;
v___y_4840_ = v___y_4826_;
v___y_4841_ = v___y_4827_;
goto v___jp_4837_;
}
else
{
lean_object* v___x_4845_; 
v___x_4845_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4823_, v_mvarId_4820_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_);
if (lean_ptr_tag(v___x_4845_) == 0)
{
lean_dec_ref_known(v___x_4845_, 1);
v___y_4838_ = v___y_4824_;
v___y_4839_ = v___y_4825_;
v___y_4840_ = v___y_4826_;
v___y_4841_ = v___y_4827_;
goto v___jp_4837_;
}
else
{
lean_object* v_a_4846_; lean_object* v___x_4848_; uint8_t v_isShared_4849_; uint8_t v_isSharedCheck_4853_; 
lean_dec(v_a_4836_);
lean_dec_ref(v_body_4833_);
lean_dec(v_binderName_4831_);
lean_dec(v___y_4827_);
lean_dec_ref(v___y_4826_);
lean_dec(v___y_4825_);
lean_dec_ref(v___y_4824_);
lean_dec_ref(v___f_4822_);
v_a_4846_ = lean_ctor_get(v___x_4845_, 0);
v_isSharedCheck_4853_ = !lean_is_exclusive(v___x_4845_);
if (v_isSharedCheck_4853_ == 0)
{
v___x_4848_ = v___x_4845_;
v_isShared_4849_ = v_isSharedCheck_4853_;
goto v_resetjp_4847_;
}
else
{
lean_inc(v_a_4846_);
lean_dec(v___x_4845_);
v___x_4848_ = lean_box(0);
v_isShared_4849_ = v_isSharedCheck_4853_;
goto v_resetjp_4847_;
}
v_resetjp_4847_:
{
lean_object* v___x_4851_; 
if (v_isShared_4849_ == 0)
{
v___x_4851_ = v___x_4848_;
goto v_reusejp_4850_;
}
else
{
lean_object* v_reuseFailAlloc_4852_; 
v_reuseFailAlloc_4852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4852_, 0, v_a_4846_);
v___x_4851_ = v_reuseFailAlloc_4852_;
goto v_reusejp_4850_;
}
v_reusejp_4850_:
{
return v___x_4851_;
}
}
}
}
v___jp_4837_:
{
lean_object* v___x_4842_; lean_object* v___x_4843_; 
v___x_4842_ = l_Lean_Expr_forallE___override(v_binderName_4831_, v_a_4836_, v_body_4833_, v_binderInfo_4834_);
v___x_4843_ = lean_apply_6(v___f_4822_, v___x_4842_, v___y_4838_, v___y_4839_, v___y_4840_, v___y_4841_, lean_box(0));
return v___x_4843_;
}
}
else
{
lean_object* v_a_4854_; lean_object* v___x_4856_; uint8_t v_isShared_4857_; uint8_t v_isSharedCheck_4861_; 
lean_dec_ref(v_body_4833_);
lean_dec_ref(v_binderType_4832_);
lean_dec(v_binderName_4831_);
lean_dec(v___y_4827_);
lean_dec_ref(v___y_4826_);
lean_dec(v___y_4825_);
lean_dec_ref(v___y_4824_);
lean_dec(v___x_4823_);
lean_dec_ref(v___f_4822_);
lean_dec(v_mvarId_4820_);
v_a_4854_ = lean_ctor_get(v___x_4835_, 0);
v_isSharedCheck_4861_ = !lean_is_exclusive(v___x_4835_);
if (v_isSharedCheck_4861_ == 0)
{
v___x_4856_ = v___x_4835_;
v_isShared_4857_ = v_isSharedCheck_4861_;
goto v_resetjp_4855_;
}
else
{
lean_inc(v_a_4854_);
lean_dec(v___x_4835_);
v___x_4856_ = lean_box(0);
v_isShared_4857_ = v_isSharedCheck_4861_;
goto v_resetjp_4855_;
}
v_resetjp_4855_:
{
lean_object* v___x_4859_; 
if (v_isShared_4857_ == 0)
{
v___x_4859_ = v___x_4856_;
goto v_reusejp_4858_;
}
else
{
lean_object* v_reuseFailAlloc_4860_; 
v_reuseFailAlloc_4860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4860_, 0, v_a_4854_);
v___x_4859_ = v_reuseFailAlloc_4860_;
goto v_reusejp_4858_;
}
v_reusejp_4858_:
{
return v___x_4859_;
}
}
}
}
case 8:
{
lean_object* v_declName_4862_; lean_object* v_type_4863_; lean_object* v_value_4864_; lean_object* v_body_4865_; uint8_t v_nondep_4866_; lean_object* v___x_4867_; 
v_declName_4862_ = lean_ctor_get(v_a_4830_, 0);
lean_inc(v_declName_4862_);
v_type_4863_ = lean_ctor_get(v_a_4830_, 1);
lean_inc_ref_n(v_type_4863_, 2);
v_value_4864_ = lean_ctor_get(v_a_4830_, 2);
lean_inc_ref(v_value_4864_);
v_body_4865_ = lean_ctor_get(v_a_4830_, 3);
lean_inc_ref(v_body_4865_);
v_nondep_4866_ = lean_ctor_get_uint8(v_a_4830_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_a_4830_, 4);
lean_inc_ref(v_config_4821_);
v___x_4867_ = l_Lean_Meta_liftLets(v_type_4863_, v_config_4821_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_);
if (lean_ptr_tag(v___x_4867_) == 0)
{
lean_object* v_a_4868_; lean_object* v___x_4869_; 
v_a_4868_ = lean_ctor_get(v___x_4867_, 0);
lean_inc(v_a_4868_);
lean_dec_ref_known(v___x_4867_, 1);
lean_inc_ref(v_value_4864_);
v___x_4869_ = l_Lean_Meta_liftLets(v_value_4864_, v_config_4821_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_);
if (lean_ptr_tag(v___x_4869_) == 0)
{
lean_object* v_a_4870_; lean_object* v___y_4872_; lean_object* v___y_4873_; lean_object* v___y_4874_; lean_object* v___y_4875_; uint8_t v___x_4878_; 
v_a_4870_ = lean_ctor_get(v___x_4869_, 0);
lean_inc(v_a_4870_);
lean_dec_ref_known(v___x_4869_, 1);
v___x_4878_ = lean_expr_eqv(v_type_4863_, v_a_4868_);
lean_dec_ref(v_type_4863_);
if (v___x_4878_ == 0)
{
lean_dec_ref(v_value_4864_);
lean_dec(v___x_4823_);
lean_dec(v_mvarId_4820_);
v___y_4872_ = v___y_4824_;
v___y_4873_ = v___y_4825_;
v___y_4874_ = v___y_4826_;
v___y_4875_ = v___y_4827_;
goto v___jp_4871_;
}
else
{
uint8_t v___x_4879_; 
v___x_4879_ = lean_expr_eqv(v_value_4864_, v_a_4870_);
lean_dec_ref(v_value_4864_);
if (v___x_4879_ == 0)
{
lean_dec(v___x_4823_);
lean_dec(v_mvarId_4820_);
v___y_4872_ = v___y_4824_;
v___y_4873_ = v___y_4825_;
v___y_4874_ = v___y_4826_;
v___y_4875_ = v___y_4827_;
goto v___jp_4871_;
}
else
{
lean_object* v___x_4880_; 
v___x_4880_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4823_, v_mvarId_4820_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_);
if (lean_ptr_tag(v___x_4880_) == 0)
{
lean_dec_ref_known(v___x_4880_, 1);
v___y_4872_ = v___y_4824_;
v___y_4873_ = v___y_4825_;
v___y_4874_ = v___y_4826_;
v___y_4875_ = v___y_4827_;
goto v___jp_4871_;
}
else
{
lean_object* v_a_4881_; lean_object* v___x_4883_; uint8_t v_isShared_4884_; uint8_t v_isSharedCheck_4888_; 
lean_dec(v_a_4870_);
lean_dec(v_a_4868_);
lean_dec_ref(v_body_4865_);
lean_dec(v_declName_4862_);
lean_dec(v___y_4827_);
lean_dec_ref(v___y_4826_);
lean_dec(v___y_4825_);
lean_dec_ref(v___y_4824_);
lean_dec_ref(v___f_4822_);
v_a_4881_ = lean_ctor_get(v___x_4880_, 0);
v_isSharedCheck_4888_ = !lean_is_exclusive(v___x_4880_);
if (v_isSharedCheck_4888_ == 0)
{
v___x_4883_ = v___x_4880_;
v_isShared_4884_ = v_isSharedCheck_4888_;
goto v_resetjp_4882_;
}
else
{
lean_inc(v_a_4881_);
lean_dec(v___x_4880_);
v___x_4883_ = lean_box(0);
v_isShared_4884_ = v_isSharedCheck_4888_;
goto v_resetjp_4882_;
}
v_resetjp_4882_:
{
lean_object* v___x_4886_; 
if (v_isShared_4884_ == 0)
{
v___x_4886_ = v___x_4883_;
goto v_reusejp_4885_;
}
else
{
lean_object* v_reuseFailAlloc_4887_; 
v_reuseFailAlloc_4887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4887_, 0, v_a_4881_);
v___x_4886_ = v_reuseFailAlloc_4887_;
goto v_reusejp_4885_;
}
v_reusejp_4885_:
{
return v___x_4886_;
}
}
}
}
}
v___jp_4871_:
{
lean_object* v___x_4876_; lean_object* v___x_4877_; 
v___x_4876_ = l_Lean_Expr_letE___override(v_declName_4862_, v_a_4868_, v_a_4870_, v_body_4865_, v_nondep_4866_);
v___x_4877_ = lean_apply_6(v___f_4822_, v___x_4876_, v___y_4872_, v___y_4873_, v___y_4874_, v___y_4875_, lean_box(0));
return v___x_4877_;
}
}
else
{
lean_object* v_a_4889_; lean_object* v___x_4891_; uint8_t v_isShared_4892_; uint8_t v_isSharedCheck_4896_; 
lean_dec(v_a_4868_);
lean_dec_ref(v_body_4865_);
lean_dec_ref(v_value_4864_);
lean_dec_ref(v_type_4863_);
lean_dec(v_declName_4862_);
lean_dec(v___y_4827_);
lean_dec_ref(v___y_4826_);
lean_dec(v___y_4825_);
lean_dec_ref(v___y_4824_);
lean_dec(v___x_4823_);
lean_dec_ref(v___f_4822_);
lean_dec(v_mvarId_4820_);
v_a_4889_ = lean_ctor_get(v___x_4869_, 0);
v_isSharedCheck_4896_ = !lean_is_exclusive(v___x_4869_);
if (v_isSharedCheck_4896_ == 0)
{
v___x_4891_ = v___x_4869_;
v_isShared_4892_ = v_isSharedCheck_4896_;
goto v_resetjp_4890_;
}
else
{
lean_inc(v_a_4889_);
lean_dec(v___x_4869_);
v___x_4891_ = lean_box(0);
v_isShared_4892_ = v_isSharedCheck_4896_;
goto v_resetjp_4890_;
}
v_resetjp_4890_:
{
lean_object* v___x_4894_; 
if (v_isShared_4892_ == 0)
{
v___x_4894_ = v___x_4891_;
goto v_reusejp_4893_;
}
else
{
lean_object* v_reuseFailAlloc_4895_; 
v_reuseFailAlloc_4895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4895_, 0, v_a_4889_);
v___x_4894_ = v_reuseFailAlloc_4895_;
goto v_reusejp_4893_;
}
v_reusejp_4893_:
{
return v___x_4894_;
}
}
}
}
else
{
lean_object* v_a_4897_; lean_object* v___x_4899_; uint8_t v_isShared_4900_; uint8_t v_isSharedCheck_4904_; 
lean_dec_ref(v_body_4865_);
lean_dec_ref(v_value_4864_);
lean_dec_ref(v_type_4863_);
lean_dec(v_declName_4862_);
lean_dec(v___y_4827_);
lean_dec_ref(v___y_4826_);
lean_dec(v___y_4825_);
lean_dec_ref(v___y_4824_);
lean_dec(v___x_4823_);
lean_dec_ref(v___f_4822_);
lean_dec_ref(v_config_4821_);
lean_dec(v_mvarId_4820_);
v_a_4897_ = lean_ctor_get(v___x_4867_, 0);
v_isSharedCheck_4904_ = !lean_is_exclusive(v___x_4867_);
if (v_isSharedCheck_4904_ == 0)
{
v___x_4899_ = v___x_4867_;
v_isShared_4900_ = v_isSharedCheck_4904_;
goto v_resetjp_4898_;
}
else
{
lean_inc(v_a_4897_);
lean_dec(v___x_4867_);
v___x_4899_ = lean_box(0);
v_isShared_4900_ = v_isSharedCheck_4904_;
goto v_resetjp_4898_;
}
v_resetjp_4898_:
{
lean_object* v___x_4902_; 
if (v_isShared_4900_ == 0)
{
v___x_4902_ = v___x_4899_;
goto v_reusejp_4901_;
}
else
{
lean_object* v_reuseFailAlloc_4903_; 
v_reuseFailAlloc_4903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4903_, 0, v_a_4897_);
v___x_4902_ = v_reuseFailAlloc_4903_;
goto v_reusejp_4901_;
}
v_reusejp_4901_:
{
return v___x_4902_;
}
}
}
}
default: 
{
lean_object* v___x_4905_; lean_object* v___x_4906_; lean_object* v___x_4907_; 
lean_dec(v_a_4830_);
lean_dec_ref(v___f_4822_);
lean_dec_ref(v_config_4821_);
v___x_4905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4905_, 0, v_mvarId_4820_);
v___x_4906_ = lean_obj_once(&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3, &l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3_once, _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3);
v___x_4907_ = l_Lean_Meta_throwTacticEx___redArg(v___x_4823_, v___x_4905_, v___x_4906_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_);
lean_dec(v___y_4827_);
lean_dec_ref(v___y_4826_);
lean_dec(v___y_4825_);
lean_dec_ref(v___y_4824_);
return v___x_4907_;
}
}
}
else
{
lean_object* v_a_4908_; lean_object* v___x_4910_; uint8_t v_isShared_4911_; uint8_t v_isSharedCheck_4915_; 
lean_dec(v___y_4827_);
lean_dec_ref(v___y_4826_);
lean_dec(v___y_4825_);
lean_dec_ref(v___y_4824_);
lean_dec(v___x_4823_);
lean_dec_ref(v___f_4822_);
lean_dec_ref(v_config_4821_);
lean_dec(v_mvarId_4820_);
v_a_4908_ = lean_ctor_get(v___x_4829_, 0);
v_isSharedCheck_4915_ = !lean_is_exclusive(v___x_4829_);
if (v_isSharedCheck_4915_ == 0)
{
v___x_4910_ = v___x_4829_;
v_isShared_4911_ = v_isSharedCheck_4915_;
goto v_resetjp_4909_;
}
else
{
lean_inc(v_a_4908_);
lean_dec(v___x_4829_);
v___x_4910_ = lean_box(0);
v_isShared_4911_ = v_isSharedCheck_4915_;
goto v_resetjp_4909_;
}
v_resetjp_4909_:
{
lean_object* v___x_4913_; 
if (v_isShared_4911_ == 0)
{
v___x_4913_ = v___x_4910_;
goto v_reusejp_4912_;
}
else
{
lean_object* v_reuseFailAlloc_4914_; 
v_reuseFailAlloc_4914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4914_, 0, v_a_4908_);
v___x_4913_ = v_reuseFailAlloc_4914_;
goto v_reusejp_4912_;
}
v_reusejp_4912_:
{
return v___x_4913_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__1___boxed(lean_object* v_mvarId_4916_, lean_object* v_config_4917_, lean_object* v___f_4918_, lean_object* v___x_4919_, lean_object* v___y_4920_, lean_object* v___y_4921_, lean_object* v___y_4922_, lean_object* v___y_4923_, lean_object* v___y_4924_){
_start:
{
lean_object* v_res_4925_; 
v_res_4925_ = l_Lean_MVarId_liftLetsLocalDecl___lam__1(v_mvarId_4916_, v_config_4917_, v___f_4918_, v___x_4919_, v___y_4920_, v___y_4921_, v___y_4922_, v___y_4923_);
return v_res_4925_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__2(lean_object* v_config_4926_, lean_object* v___x_4927_, lean_object* v_mvarId_4928_, lean_object* v_fvars_4929_, lean_object* v___y_4930_, lean_object* v___y_4931_, lean_object* v___y_4932_, lean_object* v___y_4933_){
_start:
{
lean_object* v___f_4935_; lean_object* v___f_4936_; lean_object* v___x_4937_; 
lean_inc_n(v_mvarId_4928_, 2);
v___f_4935_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__0___boxed), 8, 2);
lean_closure_set(v___f_4935_, 0, v_mvarId_4928_);
lean_closure_set(v___f_4935_, 1, v_fvars_4929_);
v___f_4936_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4936_, 0, v_mvarId_4928_);
lean_closure_set(v___f_4936_, 1, v_config_4926_);
lean_closure_set(v___f_4936_, 2, v___f_4935_);
lean_closure_set(v___f_4936_, 3, v___x_4927_);
v___x_4937_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4928_, v___f_4936_, v___y_4930_, v___y_4931_, v___y_4932_, v___y_4933_);
return v___x_4937_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__2___boxed(lean_object* v_config_4938_, lean_object* v___x_4939_, lean_object* v_mvarId_4940_, lean_object* v_fvars_4941_, lean_object* v___y_4942_, lean_object* v___y_4943_, lean_object* v___y_4944_, lean_object* v___y_4945_, lean_object* v___y_4946_){
_start:
{
lean_object* v_res_4947_; 
v_res_4947_ = l_Lean_MVarId_liftLetsLocalDecl___lam__2(v_config_4938_, v___x_4939_, v_mvarId_4940_, v_fvars_4941_, v___y_4942_, v___y_4943_, v___y_4944_, v___y_4945_);
lean_dec(v___y_4945_);
lean_dec_ref(v___y_4944_);
lean_dec(v___y_4943_);
lean_dec_ref(v___y_4942_);
return v_res_4947_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl(lean_object* v_mvarId_4948_, lean_object* v_fvarId_4949_, lean_object* v_config_4950_, lean_object* v_a_4951_, lean_object* v_a_4952_, lean_object* v_a_4953_, lean_object* v_a_4954_){
_start:
{
lean_object* v___x_4956_; lean_object* v___f_4957_; lean_object* v___x_4958_; 
v___x_4956_ = ((lean_object*)(l_Lean_MVarId_liftLets___closed__1));
v___f_4957_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__2___boxed), 9, 2);
lean_closure_set(v___f_4957_, 0, v_config_4950_);
lean_closure_set(v___f_4957_, 1, v___x_4956_);
lean_inc(v_mvarId_4948_);
v___x_4958_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4948_, v___x_4956_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_);
if (lean_ptr_tag(v___x_4958_) == 0)
{
lean_object* v___x_4959_; lean_object* v___x_4960_; lean_object* v___x_4961_; uint8_t v___x_4962_; lean_object* v___x_4963_; 
lean_dec_ref_known(v___x_4958_, 1);
v___x_4959_ = lean_unsigned_to_nat(1u);
v___x_4960_ = lean_mk_empty_array_with_capacity(v___x_4959_);
v___x_4961_ = lean_array_push(v___x_4960_, v_fvarId_4949_);
v___x_4962_ = 0;
v___x_4963_ = l_Lean_MVarId_withReverted___redArg(v_mvarId_4948_, v___x_4961_, v___f_4957_, v___x_4962_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_);
if (lean_ptr_tag(v___x_4963_) == 0)
{
lean_object* v_a_4964_; lean_object* v___x_4966_; uint8_t v_isShared_4967_; uint8_t v_isSharedCheck_4972_; 
v_a_4964_ = lean_ctor_get(v___x_4963_, 0);
v_isSharedCheck_4972_ = !lean_is_exclusive(v___x_4963_);
if (v_isSharedCheck_4972_ == 0)
{
v___x_4966_ = v___x_4963_;
v_isShared_4967_ = v_isSharedCheck_4972_;
goto v_resetjp_4965_;
}
else
{
lean_inc(v_a_4964_);
lean_dec(v___x_4963_);
v___x_4966_ = lean_box(0);
v_isShared_4967_ = v_isSharedCheck_4972_;
goto v_resetjp_4965_;
}
v_resetjp_4965_:
{
lean_object* v_snd_4968_; lean_object* v___x_4970_; 
v_snd_4968_ = lean_ctor_get(v_a_4964_, 1);
lean_inc(v_snd_4968_);
lean_dec(v_a_4964_);
if (v_isShared_4967_ == 0)
{
lean_ctor_set(v___x_4966_, 0, v_snd_4968_);
v___x_4970_ = v___x_4966_;
goto v_reusejp_4969_;
}
else
{
lean_object* v_reuseFailAlloc_4971_; 
v_reuseFailAlloc_4971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4971_, 0, v_snd_4968_);
v___x_4970_ = v_reuseFailAlloc_4971_;
goto v_reusejp_4969_;
}
v_reusejp_4969_:
{
return v___x_4970_;
}
}
}
else
{
lean_object* v_a_4973_; lean_object* v___x_4975_; uint8_t v_isShared_4976_; uint8_t v_isSharedCheck_4980_; 
v_a_4973_ = lean_ctor_get(v___x_4963_, 0);
v_isSharedCheck_4980_ = !lean_is_exclusive(v___x_4963_);
if (v_isSharedCheck_4980_ == 0)
{
v___x_4975_ = v___x_4963_;
v_isShared_4976_ = v_isSharedCheck_4980_;
goto v_resetjp_4974_;
}
else
{
lean_inc(v_a_4973_);
lean_dec(v___x_4963_);
v___x_4975_ = lean_box(0);
v_isShared_4976_ = v_isSharedCheck_4980_;
goto v_resetjp_4974_;
}
v_resetjp_4974_:
{
lean_object* v___x_4978_; 
if (v_isShared_4976_ == 0)
{
v___x_4978_ = v___x_4975_;
goto v_reusejp_4977_;
}
else
{
lean_object* v_reuseFailAlloc_4979_; 
v_reuseFailAlloc_4979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4979_, 0, v_a_4973_);
v___x_4978_ = v_reuseFailAlloc_4979_;
goto v_reusejp_4977_;
}
v_reusejp_4977_:
{
return v___x_4978_;
}
}
}
}
else
{
lean_object* v_a_4981_; lean_object* v___x_4983_; uint8_t v_isShared_4984_; uint8_t v_isSharedCheck_4988_; 
lean_dec_ref(v___f_4957_);
lean_dec(v_fvarId_4949_);
lean_dec(v_mvarId_4948_);
v_a_4981_ = lean_ctor_get(v___x_4958_, 0);
v_isSharedCheck_4988_ = !lean_is_exclusive(v___x_4958_);
if (v_isSharedCheck_4988_ == 0)
{
v___x_4983_ = v___x_4958_;
v_isShared_4984_ = v_isSharedCheck_4988_;
goto v_resetjp_4982_;
}
else
{
lean_inc(v_a_4981_);
lean_dec(v___x_4958_);
v___x_4983_ = lean_box(0);
v_isShared_4984_ = v_isSharedCheck_4988_;
goto v_resetjp_4982_;
}
v_resetjp_4982_:
{
lean_object* v___x_4986_; 
if (v_isShared_4984_ == 0)
{
v___x_4986_ = v___x_4983_;
goto v_reusejp_4985_;
}
else
{
lean_object* v_reuseFailAlloc_4987_; 
v_reuseFailAlloc_4987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4987_, 0, v_a_4981_);
v___x_4986_ = v_reuseFailAlloc_4987_;
goto v_reusejp_4985_;
}
v_reusejp_4985_:
{
return v___x_4986_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___boxed(lean_object* v_mvarId_4989_, lean_object* v_fvarId_4990_, lean_object* v_config_4991_, lean_object* v_a_4992_, lean_object* v_a_4993_, lean_object* v_a_4994_, lean_object* v_a_4995_, lean_object* v_a_4996_){
_start:
{
lean_object* v_res_4997_; 
v_res_4997_ = l_Lean_MVarId_liftLetsLocalDecl(v_mvarId_4989_, v_fvarId_4990_, v_config_4991_, v_a_4992_, v_a_4993_, v_a_4994_, v_a_4995_);
lean_dec(v_a_4995_);
lean_dec_ref(v_a_4994_);
lean_dec(v_a_4993_);
lean_dec_ref(v_a_4992_);
return v_res_4997_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___lam__0(lean_object* v_mvarId_4998_, lean_object* v___x_4999_, uint8_t v_failIfUnchanged_5000_, lean_object* v___y_5001_, lean_object* v___y_5002_, lean_object* v___y_5003_, lean_object* v___y_5004_){
_start:
{
lean_object* v___x_5006_; 
lean_inc(v___x_4999_);
lean_inc(v_mvarId_4998_);
v___x_5006_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4998_, v___x_4999_, v___y_5001_, v___y_5002_, v___y_5003_, v___y_5004_);
if (lean_ptr_tag(v___x_5006_) == 0)
{
lean_object* v___x_5007_; 
lean_dec_ref_known(v___x_5006_, 1);
lean_inc(v_mvarId_4998_);
v___x_5007_ = l_Lean_MVarId_getType(v_mvarId_4998_, v___y_5001_, v___y_5002_, v___y_5003_, v___y_5004_);
if (lean_ptr_tag(v___x_5007_) == 0)
{
lean_object* v_a_5008_; lean_object* v___x_5009_; 
v_a_5008_ = lean_ctor_get(v___x_5007_, 0);
lean_inc_n(v_a_5008_, 2);
lean_dec_ref_known(v___x_5007_, 1);
v___x_5009_ = l_Lean_Meta_letToHave(v_a_5008_, v___y_5001_, v___y_5002_, v___y_5003_, v___y_5004_);
if (lean_ptr_tag(v___x_5009_) == 0)
{
if (v_failIfUnchanged_5000_ == 0)
{
lean_object* v_a_5010_; lean_object* v___x_5011_; 
lean_dec(v_a_5008_);
lean_dec(v___x_4999_);
v_a_5010_ = lean_ctor_get(v___x_5009_, 0);
lean_inc(v_a_5010_);
lean_dec_ref_known(v___x_5009_, 1);
v___x_5011_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4998_, v_a_5010_, v___y_5001_, v___y_5002_, v___y_5003_, v___y_5004_);
return v___x_5011_;
}
else
{
lean_object* v_a_5012_; uint8_t v___x_5013_; 
v_a_5012_ = lean_ctor_get(v___x_5009_, 0);
lean_inc(v_a_5012_);
lean_dec_ref_known(v___x_5009_, 1);
v___x_5013_ = lean_expr_eqv(v_a_5008_, v_a_5012_);
lean_dec(v_a_5008_);
if (v___x_5013_ == 0)
{
lean_object* v___x_5014_; 
lean_dec(v___x_4999_);
v___x_5014_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4998_, v_a_5012_, v___y_5001_, v___y_5002_, v___y_5003_, v___y_5004_);
return v___x_5014_;
}
else
{
lean_object* v___x_5015_; 
lean_inc(v_mvarId_4998_);
v___x_5015_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4999_, v_mvarId_4998_, v___y_5001_, v___y_5002_, v___y_5003_, v___y_5004_);
if (lean_ptr_tag(v___x_5015_) == 0)
{
lean_object* v___x_5016_; 
lean_dec_ref_known(v___x_5015_, 1);
v___x_5016_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4998_, v_a_5012_, v___y_5001_, v___y_5002_, v___y_5003_, v___y_5004_);
return v___x_5016_;
}
else
{
lean_object* v_a_5017_; lean_object* v___x_5019_; uint8_t v_isShared_5020_; uint8_t v_isSharedCheck_5024_; 
lean_dec(v_a_5012_);
lean_dec(v_mvarId_4998_);
v_a_5017_ = lean_ctor_get(v___x_5015_, 0);
v_isSharedCheck_5024_ = !lean_is_exclusive(v___x_5015_);
if (v_isSharedCheck_5024_ == 0)
{
v___x_5019_ = v___x_5015_;
v_isShared_5020_ = v_isSharedCheck_5024_;
goto v_resetjp_5018_;
}
else
{
lean_inc(v_a_5017_);
lean_dec(v___x_5015_);
v___x_5019_ = lean_box(0);
v_isShared_5020_ = v_isSharedCheck_5024_;
goto v_resetjp_5018_;
}
v_resetjp_5018_:
{
lean_object* v___x_5022_; 
if (v_isShared_5020_ == 0)
{
v___x_5022_ = v___x_5019_;
goto v_reusejp_5021_;
}
else
{
lean_object* v_reuseFailAlloc_5023_; 
v_reuseFailAlloc_5023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5023_, 0, v_a_5017_);
v___x_5022_ = v_reuseFailAlloc_5023_;
goto v_reusejp_5021_;
}
v_reusejp_5021_:
{
return v___x_5022_;
}
}
}
}
}
}
else
{
lean_object* v_a_5025_; lean_object* v___x_5027_; uint8_t v_isShared_5028_; uint8_t v_isSharedCheck_5032_; 
lean_dec(v_a_5008_);
lean_dec(v___x_4999_);
lean_dec(v_mvarId_4998_);
v_a_5025_ = lean_ctor_get(v___x_5009_, 0);
v_isSharedCheck_5032_ = !lean_is_exclusive(v___x_5009_);
if (v_isSharedCheck_5032_ == 0)
{
v___x_5027_ = v___x_5009_;
v_isShared_5028_ = v_isSharedCheck_5032_;
goto v_resetjp_5026_;
}
else
{
lean_inc(v_a_5025_);
lean_dec(v___x_5009_);
v___x_5027_ = lean_box(0);
v_isShared_5028_ = v_isSharedCheck_5032_;
goto v_resetjp_5026_;
}
v_resetjp_5026_:
{
lean_object* v___x_5030_; 
if (v_isShared_5028_ == 0)
{
v___x_5030_ = v___x_5027_;
goto v_reusejp_5029_;
}
else
{
lean_object* v_reuseFailAlloc_5031_; 
v_reuseFailAlloc_5031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5031_, 0, v_a_5025_);
v___x_5030_ = v_reuseFailAlloc_5031_;
goto v_reusejp_5029_;
}
v_reusejp_5029_:
{
return v___x_5030_;
}
}
}
}
else
{
lean_object* v_a_5033_; lean_object* v___x_5035_; uint8_t v_isShared_5036_; uint8_t v_isSharedCheck_5040_; 
lean_dec(v___x_4999_);
lean_dec(v_mvarId_4998_);
v_a_5033_ = lean_ctor_get(v___x_5007_, 0);
v_isSharedCheck_5040_ = !lean_is_exclusive(v___x_5007_);
if (v_isSharedCheck_5040_ == 0)
{
v___x_5035_ = v___x_5007_;
v_isShared_5036_ = v_isSharedCheck_5040_;
goto v_resetjp_5034_;
}
else
{
lean_inc(v_a_5033_);
lean_dec(v___x_5007_);
v___x_5035_ = lean_box(0);
v_isShared_5036_ = v_isSharedCheck_5040_;
goto v_resetjp_5034_;
}
v_resetjp_5034_:
{
lean_object* v___x_5038_; 
if (v_isShared_5036_ == 0)
{
v___x_5038_ = v___x_5035_;
goto v_reusejp_5037_;
}
else
{
lean_object* v_reuseFailAlloc_5039_; 
v_reuseFailAlloc_5039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5039_, 0, v_a_5033_);
v___x_5038_ = v_reuseFailAlloc_5039_;
goto v_reusejp_5037_;
}
v_reusejp_5037_:
{
return v___x_5038_;
}
}
}
}
else
{
lean_object* v_a_5041_; lean_object* v___x_5043_; uint8_t v_isShared_5044_; uint8_t v_isSharedCheck_5048_; 
lean_dec(v___x_4999_);
lean_dec(v_mvarId_4998_);
v_a_5041_ = lean_ctor_get(v___x_5006_, 0);
v_isSharedCheck_5048_ = !lean_is_exclusive(v___x_5006_);
if (v_isSharedCheck_5048_ == 0)
{
v___x_5043_ = v___x_5006_;
v_isShared_5044_ = v_isSharedCheck_5048_;
goto v_resetjp_5042_;
}
else
{
lean_inc(v_a_5041_);
lean_dec(v___x_5006_);
v___x_5043_ = lean_box(0);
v_isShared_5044_ = v_isSharedCheck_5048_;
goto v_resetjp_5042_;
}
v_resetjp_5042_:
{
lean_object* v___x_5046_; 
if (v_isShared_5044_ == 0)
{
v___x_5046_ = v___x_5043_;
goto v_reusejp_5045_;
}
else
{
lean_object* v_reuseFailAlloc_5047_; 
v_reuseFailAlloc_5047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5047_, 0, v_a_5041_);
v___x_5046_ = v_reuseFailAlloc_5047_;
goto v_reusejp_5045_;
}
v_reusejp_5045_:
{
return v___x_5046_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___lam__0___boxed(lean_object* v_mvarId_5049_, lean_object* v___x_5050_, lean_object* v_failIfUnchanged_5051_, lean_object* v___y_5052_, lean_object* v___y_5053_, lean_object* v___y_5054_, lean_object* v___y_5055_, lean_object* v___y_5056_){
_start:
{
uint8_t v_failIfUnchanged_boxed_5057_; lean_object* v_res_5058_; 
v_failIfUnchanged_boxed_5057_ = lean_unbox(v_failIfUnchanged_5051_);
v_res_5058_ = l_Lean_MVarId_letToHave___lam__0(v_mvarId_5049_, v___x_5050_, v_failIfUnchanged_boxed_5057_, v___y_5052_, v___y_5053_, v___y_5054_, v___y_5055_);
lean_dec(v___y_5055_);
lean_dec_ref(v___y_5054_);
lean_dec(v___y_5053_);
lean_dec_ref(v___y_5052_);
return v_res_5058_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave(lean_object* v_mvarId_5062_, uint8_t v_failIfUnchanged_5063_, lean_object* v_a_5064_, lean_object* v_a_5065_, lean_object* v_a_5066_, lean_object* v_a_5067_){
_start:
{
lean_object* v___x_5069_; lean_object* v___x_5070_; lean_object* v___f_5071_; lean_object* v___x_5072_; 
v___x_5069_ = ((lean_object*)(l_Lean_MVarId_letToHave___closed__1));
v___x_5070_ = lean_box(v_failIfUnchanged_5063_);
lean_inc(v_mvarId_5062_);
v___f_5071_ = lean_alloc_closure((void*)(l_Lean_MVarId_letToHave___lam__0___boxed), 8, 3);
lean_closure_set(v___f_5071_, 0, v_mvarId_5062_);
lean_closure_set(v___f_5071_, 1, v___x_5069_);
lean_closure_set(v___f_5071_, 2, v___x_5070_);
v___x_5072_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_5062_, v___f_5071_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_);
return v___x_5072_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___boxed(lean_object* v_mvarId_5073_, lean_object* v_failIfUnchanged_5074_, lean_object* v_a_5075_, lean_object* v_a_5076_, lean_object* v_a_5077_, lean_object* v_a_5078_, lean_object* v_a_5079_){
_start:
{
uint8_t v_failIfUnchanged_boxed_5080_; lean_object* v_res_5081_; 
v_failIfUnchanged_boxed_5080_ = lean_unbox(v_failIfUnchanged_5074_);
v_res_5081_ = l_Lean_MVarId_letToHave(v_mvarId_5073_, v_failIfUnchanged_boxed_5080_, v_a_5075_, v_a_5076_, v_a_5077_, v_a_5078_);
lean_dec(v_a_5078_);
lean_dec_ref(v_a_5077_);
lean_dec(v_a_5076_);
lean_dec_ref(v_a_5075_);
return v_res_5081_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___lam__0(lean_object* v_mvarId_5082_, lean_object* v___x_5083_, lean_object* v_fvarId_5084_, uint8_t v_failIfUnchanged_5085_, lean_object* v___y_5086_, lean_object* v___y_5087_, lean_object* v___y_5088_, lean_object* v___y_5089_){
_start:
{
lean_object* v___x_5091_; 
lean_inc(v___x_5083_);
lean_inc(v_mvarId_5082_);
v___x_5091_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_5082_, v___x_5083_, v___y_5086_, v___y_5087_, v___y_5088_, v___y_5089_);
if (lean_ptr_tag(v___x_5091_) == 0)
{
lean_object* v___x_5092_; 
lean_dec_ref_known(v___x_5091_, 1);
lean_inc(v_fvarId_5084_);
v___x_5092_ = l_Lean_FVarId_getType___redArg(v_fvarId_5084_, v___y_5086_, v___y_5088_, v___y_5089_);
if (lean_ptr_tag(v___x_5092_) == 0)
{
lean_object* v_a_5093_; lean_object* v___x_5094_; 
v_a_5093_ = lean_ctor_get(v___x_5092_, 0);
lean_inc_n(v_a_5093_, 2);
lean_dec_ref_known(v___x_5092_, 1);
v___x_5094_ = l_Lean_Meta_letToHave(v_a_5093_, v___y_5086_, v___y_5087_, v___y_5088_, v___y_5089_);
if (lean_ptr_tag(v___x_5094_) == 0)
{
if (v_failIfUnchanged_5085_ == 0)
{
lean_object* v_a_5095_; lean_object* v___x_5096_; 
lean_dec(v_a_5093_);
lean_dec(v___x_5083_);
v_a_5095_ = lean_ctor_get(v___x_5094_, 0);
lean_inc(v_a_5095_);
lean_dec_ref_known(v___x_5094_, 1);
v___x_5096_ = l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_5082_, v_fvarId_5084_, v_a_5095_, v___y_5086_, v___y_5087_, v___y_5088_, v___y_5089_);
return v___x_5096_;
}
else
{
lean_object* v_a_5097_; uint8_t v___x_5098_; 
v_a_5097_ = lean_ctor_get(v___x_5094_, 0);
lean_inc(v_a_5097_);
lean_dec_ref_known(v___x_5094_, 1);
v___x_5098_ = lean_expr_eqv(v_a_5093_, v_a_5097_);
lean_dec(v_a_5093_);
if (v___x_5098_ == 0)
{
lean_object* v___x_5099_; 
lean_dec(v___x_5083_);
v___x_5099_ = l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_5082_, v_fvarId_5084_, v_a_5097_, v___y_5086_, v___y_5087_, v___y_5088_, v___y_5089_);
return v___x_5099_;
}
else
{
lean_object* v___x_5100_; 
lean_inc(v_mvarId_5082_);
v___x_5100_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_5083_, v_mvarId_5082_, v___y_5086_, v___y_5087_, v___y_5088_, v___y_5089_);
if (lean_ptr_tag(v___x_5100_) == 0)
{
lean_object* v___x_5101_; 
lean_dec_ref_known(v___x_5100_, 1);
v___x_5101_ = l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_5082_, v_fvarId_5084_, v_a_5097_, v___y_5086_, v___y_5087_, v___y_5088_, v___y_5089_);
return v___x_5101_;
}
else
{
lean_object* v_a_5102_; lean_object* v___x_5104_; uint8_t v_isShared_5105_; uint8_t v_isSharedCheck_5109_; 
lean_dec(v_a_5097_);
lean_dec(v_fvarId_5084_);
lean_dec(v_mvarId_5082_);
v_a_5102_ = lean_ctor_get(v___x_5100_, 0);
v_isSharedCheck_5109_ = !lean_is_exclusive(v___x_5100_);
if (v_isSharedCheck_5109_ == 0)
{
v___x_5104_ = v___x_5100_;
v_isShared_5105_ = v_isSharedCheck_5109_;
goto v_resetjp_5103_;
}
else
{
lean_inc(v_a_5102_);
lean_dec(v___x_5100_);
v___x_5104_ = lean_box(0);
v_isShared_5105_ = v_isSharedCheck_5109_;
goto v_resetjp_5103_;
}
v_resetjp_5103_:
{
lean_object* v___x_5107_; 
if (v_isShared_5105_ == 0)
{
v___x_5107_ = v___x_5104_;
goto v_reusejp_5106_;
}
else
{
lean_object* v_reuseFailAlloc_5108_; 
v_reuseFailAlloc_5108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5108_, 0, v_a_5102_);
v___x_5107_ = v_reuseFailAlloc_5108_;
goto v_reusejp_5106_;
}
v_reusejp_5106_:
{
return v___x_5107_;
}
}
}
}
}
}
else
{
lean_object* v_a_5110_; lean_object* v___x_5112_; uint8_t v_isShared_5113_; uint8_t v_isSharedCheck_5117_; 
lean_dec(v_a_5093_);
lean_dec(v_fvarId_5084_);
lean_dec(v___x_5083_);
lean_dec(v_mvarId_5082_);
v_a_5110_ = lean_ctor_get(v___x_5094_, 0);
v_isSharedCheck_5117_ = !lean_is_exclusive(v___x_5094_);
if (v_isSharedCheck_5117_ == 0)
{
v___x_5112_ = v___x_5094_;
v_isShared_5113_ = v_isSharedCheck_5117_;
goto v_resetjp_5111_;
}
else
{
lean_inc(v_a_5110_);
lean_dec(v___x_5094_);
v___x_5112_ = lean_box(0);
v_isShared_5113_ = v_isSharedCheck_5117_;
goto v_resetjp_5111_;
}
v_resetjp_5111_:
{
lean_object* v___x_5115_; 
if (v_isShared_5113_ == 0)
{
v___x_5115_ = v___x_5112_;
goto v_reusejp_5114_;
}
else
{
lean_object* v_reuseFailAlloc_5116_; 
v_reuseFailAlloc_5116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5116_, 0, v_a_5110_);
v___x_5115_ = v_reuseFailAlloc_5116_;
goto v_reusejp_5114_;
}
v_reusejp_5114_:
{
return v___x_5115_;
}
}
}
}
else
{
lean_object* v_a_5118_; lean_object* v___x_5120_; uint8_t v_isShared_5121_; uint8_t v_isSharedCheck_5125_; 
lean_dec(v_fvarId_5084_);
lean_dec(v___x_5083_);
lean_dec(v_mvarId_5082_);
v_a_5118_ = lean_ctor_get(v___x_5092_, 0);
v_isSharedCheck_5125_ = !lean_is_exclusive(v___x_5092_);
if (v_isSharedCheck_5125_ == 0)
{
v___x_5120_ = v___x_5092_;
v_isShared_5121_ = v_isSharedCheck_5125_;
goto v_resetjp_5119_;
}
else
{
lean_inc(v_a_5118_);
lean_dec(v___x_5092_);
v___x_5120_ = lean_box(0);
v_isShared_5121_ = v_isSharedCheck_5125_;
goto v_resetjp_5119_;
}
v_resetjp_5119_:
{
lean_object* v___x_5123_; 
if (v_isShared_5121_ == 0)
{
v___x_5123_ = v___x_5120_;
goto v_reusejp_5122_;
}
else
{
lean_object* v_reuseFailAlloc_5124_; 
v_reuseFailAlloc_5124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5124_, 0, v_a_5118_);
v___x_5123_ = v_reuseFailAlloc_5124_;
goto v_reusejp_5122_;
}
v_reusejp_5122_:
{
return v___x_5123_;
}
}
}
}
else
{
lean_object* v_a_5126_; lean_object* v___x_5128_; uint8_t v_isShared_5129_; uint8_t v_isSharedCheck_5133_; 
lean_dec(v_fvarId_5084_);
lean_dec(v___x_5083_);
lean_dec(v_mvarId_5082_);
v_a_5126_ = lean_ctor_get(v___x_5091_, 0);
v_isSharedCheck_5133_ = !lean_is_exclusive(v___x_5091_);
if (v_isSharedCheck_5133_ == 0)
{
v___x_5128_ = v___x_5091_;
v_isShared_5129_ = v_isSharedCheck_5133_;
goto v_resetjp_5127_;
}
else
{
lean_inc(v_a_5126_);
lean_dec(v___x_5091_);
v___x_5128_ = lean_box(0);
v_isShared_5129_ = v_isSharedCheck_5133_;
goto v_resetjp_5127_;
}
v_resetjp_5127_:
{
lean_object* v___x_5131_; 
if (v_isShared_5129_ == 0)
{
v___x_5131_ = v___x_5128_;
goto v_reusejp_5130_;
}
else
{
lean_object* v_reuseFailAlloc_5132_; 
v_reuseFailAlloc_5132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5132_, 0, v_a_5126_);
v___x_5131_ = v_reuseFailAlloc_5132_;
goto v_reusejp_5130_;
}
v_reusejp_5130_:
{
return v___x_5131_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___lam__0___boxed(lean_object* v_mvarId_5134_, lean_object* v___x_5135_, lean_object* v_fvarId_5136_, lean_object* v_failIfUnchanged_5137_, lean_object* v___y_5138_, lean_object* v___y_5139_, lean_object* v___y_5140_, lean_object* v___y_5141_, lean_object* v___y_5142_){
_start:
{
uint8_t v_failIfUnchanged_boxed_5143_; lean_object* v_res_5144_; 
v_failIfUnchanged_boxed_5143_ = lean_unbox(v_failIfUnchanged_5137_);
v_res_5144_ = l_Lean_MVarId_letToHaveLocalDecl___lam__0(v_mvarId_5134_, v___x_5135_, v_fvarId_5136_, v_failIfUnchanged_boxed_5143_, v___y_5138_, v___y_5139_, v___y_5140_, v___y_5141_);
lean_dec(v___y_5141_);
lean_dec_ref(v___y_5140_);
lean_dec(v___y_5139_);
lean_dec_ref(v___y_5138_);
return v_res_5144_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl(lean_object* v_mvarId_5145_, lean_object* v_fvarId_5146_, uint8_t v_failIfUnchanged_5147_, lean_object* v_a_5148_, lean_object* v_a_5149_, lean_object* v_a_5150_, lean_object* v_a_5151_){
_start:
{
lean_object* v___x_5153_; lean_object* v___x_5154_; lean_object* v___f_5155_; lean_object* v___x_5156_; 
v___x_5153_ = ((lean_object*)(l_Lean_MVarId_letToHave___closed__1));
v___x_5154_ = lean_box(v_failIfUnchanged_5147_);
lean_inc(v_mvarId_5145_);
v___f_5155_ = lean_alloc_closure((void*)(l_Lean_MVarId_letToHaveLocalDecl___lam__0___boxed), 9, 4);
lean_closure_set(v___f_5155_, 0, v_mvarId_5145_);
lean_closure_set(v___f_5155_, 1, v___x_5153_);
lean_closure_set(v___f_5155_, 2, v_fvarId_5146_);
lean_closure_set(v___f_5155_, 3, v___x_5154_);
v___x_5156_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_5145_, v___f_5155_, v_a_5148_, v_a_5149_, v_a_5150_, v_a_5151_);
return v___x_5156_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___boxed(lean_object* v_mvarId_5157_, lean_object* v_fvarId_5158_, lean_object* v_failIfUnchanged_5159_, lean_object* v_a_5160_, lean_object* v_a_5161_, lean_object* v_a_5162_, lean_object* v_a_5163_, lean_object* v_a_5164_){
_start:
{
uint8_t v_failIfUnchanged_boxed_5165_; lean_object* v_res_5166_; 
v_failIfUnchanged_boxed_5165_ = lean_unbox(v_failIfUnchanged_5159_);
v_res_5166_ = l_Lean_MVarId_letToHaveLocalDecl(v_mvarId_5157_, v_fvarId_5158_, v_failIfUnchanged_boxed_5165_, v_a_5160_, v_a_5161_, v_a_5162_, v_a_5163_);
lean_dec(v_a_5163_);
lean_dec_ref(v_a_5162_);
lean_dec(v_a_5161_);
lean_dec_ref(v_a_5160_);
return v_res_5166_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_LetToHave(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Lets(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LetToHave(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_ExtractLets_instInhabitedState_default = _init_l_Lean_Meta_ExtractLets_instInhabitedState_default();
lean_mark_persistent(l_Lean_Meta_ExtractLets_instInhabitedState_default);
l_Lean_Meta_ExtractLets_instInhabitedState = _init_l_Lean_Meta_ExtractLets_instInhabitedState();
lean_mark_persistent(l_Lean_Meta_ExtractLets_instInhabitedState);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Lets(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* initialize_Lean_Meta_LetToHave(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Lets(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_LetToHave(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Lets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Lets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Lets(builtin);
}
#ifdef __cplusplus
}
#endif
