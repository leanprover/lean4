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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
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
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForallWithParamInfos(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instInhabitedExprParamInfo_default;
uint8_t l_Lean_BinderInfo_isExplicit(uint8_t);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_givenNames_61_) == 0)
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
else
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
if (lean_obj_tag(v___x_124_) == 0)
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
if (lean_obj_tag(v___x_145_) == 0)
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
if (lean_obj_tag(v_x_203_) == 0)
{
uint8_t v___x_204_; 
v___x_204_ = 0;
return v___x_204_;
}
else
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
if (lean_obj_tag(v_e_214_) == 1)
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
switch(lean_obj_tag(v_e_226_))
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
if (lean_obj_tag(v_e_226_) == 1)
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
if (lean_obj_tag(v___x_265_) == 0)
{
return v___x_259_;
}
else
{
lean_dec_ref_known(v___x_265_, 1);
return v___x_263_;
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
if (lean_obj_tag(v___x_292_) == 0)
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
if (lean_obj_tag(v_x_349_) == 0)
{
uint8_t v___x_350_; 
v___x_350_ = 0;
return v___x_350_;
}
else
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
if (lean_obj_tag(v_x_361_) == 0)
{
lean_dec(v_b_360_);
lean_dec_ref(v_a_359_);
return v_x_361_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_377_, lean_object* v_x_378_){
_start:
{
if (lean_obj_tag(v_x_378_) == 0)
{
return v_x_377_;
}
else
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
lean_object* v_es_410_; lean_object* v___x_411_; lean_object* v_source_412_; lean_object* v_target_413_; lean_object* v___x_414_; lean_object* v___x_415_; 
v_es_410_ = lean_array_fget(v_source_406_, v_i_405_);
v___x_411_ = lean_box(0);
v_source_412_ = lean_array_fset(v_source_406_, v_i_405_, v___x_411_);
v_target_413_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(v_target_407_, v_es_410_);
v___x_414_ = lean_unsigned_to_nat(1u);
v___x_415_ = lean_nat_add(v_i_405_, v___x_414_);
lean_dec(v_i_405_);
v_i_405_ = v___x_415_;
v_source_406_ = v_source_412_;
v_target_407_ = v_target_413_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(lean_object* v_data_417_){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v_nbuckets_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_418_ = lean_array_get_size(v_data_417_);
v___x_419_ = lean_unsigned_to_nat(2u);
v_nbuckets_420_ = lean_nat_mul(v___x_418_, v___x_419_);
v___x_421_ = lean_unsigned_to_nat(0u);
v___x_422_ = lean_box(0);
v___x_423_ = lean_mk_array(v_nbuckets_420_, v___x_422_);
v___x_424_ = lean_array_propagate_mark(v_data_417_, v___x_423_);
v___x_425_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(v___x_421_, v_data_417_, v___x_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(lean_object* v_m_426_, lean_object* v_a_427_, lean_object* v_b_428_){
_start:
{
lean_object* v_size_429_; lean_object* v_buckets_430_; lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_473_; 
v_size_429_ = lean_ctor_get(v_m_426_, 0);
v_buckets_430_ = lean_ctor_get(v_m_426_, 1);
v_isSharedCheck_473_ = !lean_is_exclusive(v_m_426_);
if (v_isSharedCheck_473_ == 0)
{
v___x_432_ = v_m_426_;
v_isShared_433_ = v_isSharedCheck_473_;
goto v_resetjp_431_;
}
else
{
lean_inc(v_buckets_430_);
lean_inc(v_size_429_);
lean_dec(v_m_426_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_473_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
lean_object* v___x_434_; uint64_t v___x_435_; uint64_t v___x_436_; uint64_t v___x_437_; uint64_t v_fold_438_; uint64_t v___x_439_; uint64_t v___x_440_; uint64_t v___x_441_; size_t v___x_442_; size_t v___x_443_; size_t v___x_444_; size_t v___x_445_; size_t v___x_446_; lean_object* v_bkt_447_; uint8_t v___x_448_; 
v___x_434_ = lean_array_get_size(v_buckets_430_);
v___x_435_ = l_Lean_ExprStructEq_hash(v_a_427_);
v___x_436_ = 32ULL;
v___x_437_ = lean_uint64_shift_right(v___x_435_, v___x_436_);
v_fold_438_ = lean_uint64_xor(v___x_435_, v___x_437_);
v___x_439_ = 16ULL;
v___x_440_ = lean_uint64_shift_right(v_fold_438_, v___x_439_);
v___x_441_ = lean_uint64_xor(v_fold_438_, v___x_440_);
v___x_442_ = lean_uint64_to_usize(v___x_441_);
v___x_443_ = lean_usize_of_nat(v___x_434_);
v___x_444_ = ((size_t)1ULL);
v___x_445_ = lean_usize_sub(v___x_443_, v___x_444_);
v___x_446_ = lean_usize_land(v___x_442_, v___x_445_);
v_bkt_447_ = lean_array_uget_borrowed(v_buckets_430_, v___x_446_);
v___x_448_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(v_a_427_, v_bkt_447_);
if (v___x_448_ == 0)
{
lean_object* v___x_449_; lean_object* v_size_x27_450_; lean_object* v___x_451_; lean_object* v_buckets_x27_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; uint8_t v___x_458_; 
v___x_449_ = lean_unsigned_to_nat(1u);
v_size_x27_450_ = lean_nat_add(v_size_429_, v___x_449_);
lean_dec(v_size_429_);
lean_inc(v_bkt_447_);
v___x_451_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_451_, 0, v_a_427_);
lean_ctor_set(v___x_451_, 1, v_b_428_);
lean_ctor_set(v___x_451_, 2, v_bkt_447_);
v_buckets_x27_452_ = lean_array_uset(v_buckets_430_, v___x_446_, v___x_451_);
v___x_453_ = lean_unsigned_to_nat(4u);
v___x_454_ = lean_nat_mul(v_size_x27_450_, v___x_453_);
v___x_455_ = lean_unsigned_to_nat(3u);
v___x_456_ = lean_nat_div(v___x_454_, v___x_455_);
lean_dec(v___x_454_);
v___x_457_ = lean_array_get_size(v_buckets_x27_452_);
v___x_458_ = lean_nat_dec_le(v___x_456_, v___x_457_);
lean_dec(v___x_456_);
if (v___x_458_ == 0)
{
lean_object* v_val_459_; lean_object* v___x_461_; 
v_val_459_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(v_buckets_x27_452_);
if (v_isShared_433_ == 0)
{
lean_ctor_set(v___x_432_, 1, v_val_459_);
lean_ctor_set(v___x_432_, 0, v_size_x27_450_);
v___x_461_ = v___x_432_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_size_x27_450_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v_val_459_);
v___x_461_ = v_reuseFailAlloc_462_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
return v___x_461_;
}
}
else
{
lean_object* v___x_464_; 
if (v_isShared_433_ == 0)
{
lean_ctor_set(v___x_432_, 1, v_buckets_x27_452_);
lean_ctor_set(v___x_432_, 0, v_size_x27_450_);
v___x_464_ = v___x_432_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v_size_x27_450_);
lean_ctor_set(v_reuseFailAlloc_465_, 1, v_buckets_x27_452_);
v___x_464_ = v_reuseFailAlloc_465_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
return v___x_464_;
}
}
}
else
{
lean_object* v___x_466_; lean_object* v_buckets_x27_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_471_; 
lean_inc(v_bkt_447_);
v___x_466_ = lean_box(0);
v_buckets_x27_467_ = lean_array_uset(v_buckets_430_, v___x_446_, v___x_466_);
v___x_468_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(v_a_427_, v_b_428_, v_bkt_447_);
v___x_469_ = lean_array_uset(v_buckets_x27_467_, v___x_446_, v___x_468_);
if (v_isShared_433_ == 0)
{
lean_ctor_set(v___x_432_, 1, v___x_469_);
v___x_471_ = v___x_432_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v_size_429_);
lean_ctor_set(v_reuseFailAlloc_472_, 1, v___x_469_);
v___x_471_ = v_reuseFailAlloc_472_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
return v___x_471_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___redArg(lean_object* v_decl_474_, uint8_t v_isLet_475_, lean_object* v_a_476_, lean_object* v_a_477_){
_start:
{
lean_object* v___x_479_; lean_object* v_fst_481_; lean_object* v_snd_482_; lean_object* v_givenNames_485_; lean_object* v_decls_486_; lean_object* v_valueMap_487_; lean_object* v___x_489_; uint8_t v_isShared_490_; uint8_t v_isSharedCheck_505_; 
v___x_479_ = lean_st_ref_take(v_a_477_);
v_givenNames_485_ = lean_ctor_get(v___x_479_, 0);
v_decls_486_ = lean_ctor_get(v___x_479_, 1);
v_valueMap_487_ = lean_ctor_get(v___x_479_, 2);
v_isSharedCheck_505_ = !lean_is_exclusive(v___x_479_);
if (v_isSharedCheck_505_ == 0)
{
v___x_489_ = v___x_479_;
v_isShared_490_ = v_isSharedCheck_505_;
goto v_resetjp_488_;
}
else
{
lean_inc(v_valueMap_487_);
lean_inc(v_decls_486_);
lean_inc(v_givenNames_485_);
lean_dec(v___x_479_);
v___x_489_ = lean_box(0);
v_isShared_490_ = v_isSharedCheck_505_;
goto v_resetjp_488_;
}
v___jp_480_:
{
lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_483_ = lean_st_ref_put(v_a_477_, v_snd_482_);
v___x_484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_484_, 0, v_fst_481_);
return v___x_484_;
}
v_resetjp_488_:
{
uint8_t v_merge_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v_merge_491_ = lean_ctor_get_uint8(v_a_476_, 6);
v___x_492_ = lean_box(0);
lean_inc_ref(v_decl_474_);
v___x_493_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_493_, 0, v_decl_474_);
lean_ctor_set_uint8(v___x_493_, sizeof(void*)*1, v_isLet_475_);
v___x_494_ = lean_array_push(v_decls_486_, v___x_493_);
if (v_merge_491_ == 0)
{
lean_object* v___x_496_; 
lean_dec_ref(v_decl_474_);
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 1, v___x_494_);
v___x_496_ = v___x_489_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_givenNames_485_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v___x_494_);
lean_ctor_set(v_reuseFailAlloc_497_, 2, v_valueMap_487_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
v_fst_481_ = v___x_492_;
v_snd_482_ = v___x_496_;
goto v___jp_480_;
}
}
else
{
uint8_t v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_503_; 
v___x_498_ = 0;
v___x_499_ = l_Lean_LocalDecl_value(v_decl_474_, v___x_498_);
v___x_500_ = l_Lean_LocalDecl_fvarId(v_decl_474_);
lean_dec_ref(v_decl_474_);
v___x_501_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_487_, v___x_499_, v___x_500_);
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 2, v___x_501_);
lean_ctor_set(v___x_489_, 1, v___x_494_);
v___x_503_ = v___x_489_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_givenNames_485_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v___x_494_);
lean_ctor_set(v_reuseFailAlloc_504_, 2, v___x_501_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
v_fst_481_ = v___x_492_;
v_snd_482_ = v___x_503_;
goto v___jp_480_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___redArg___boxed(lean_object* v_decl_506_, lean_object* v_isLet_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_){
_start:
{
uint8_t v_isLet_boxed_511_; lean_object* v_res_512_; 
v_isLet_boxed_511_ = lean_unbox(v_isLet_507_);
v_res_512_ = l_Lean_Meta_ExtractLets_addDecl___redArg(v_decl_506_, v_isLet_boxed_511_, v_a_508_, v_a_509_);
lean_dec(v_a_509_);
lean_dec_ref(v_a_508_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl(lean_object* v_decl_513_, uint8_t v_isLet_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_){
_start:
{
lean_object* v___x_523_; 
v___x_523_ = l_Lean_Meta_ExtractLets_addDecl___redArg(v_decl_513_, v_isLet_514_, v_a_515_, v_a_517_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___boxed(lean_object* v_decl_524_, lean_object* v_isLet_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_){
_start:
{
uint8_t v_isLet_boxed_534_; lean_object* v_res_535_; 
v_isLet_boxed_534_ = lean_unbox(v_isLet_525_);
v_res_535_ = l_Lean_Meta_ExtractLets_addDecl(v_decl_524_, v_isLet_boxed_534_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_);
lean_dec(v_a_532_);
lean_dec_ref(v_a_531_);
lean_dec(v_a_530_);
lean_dec_ref(v_a_529_);
lean_dec(v_a_528_);
lean_dec(v_a_527_);
lean_dec_ref(v_a_526_);
return v_res_535_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0(lean_object* v_00_u03b2_536_, lean_object* v_m_537_, lean_object* v_a_538_, lean_object* v_b_539_){
_start:
{
lean_object* v___x_540_; 
v___x_540_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_m_537_, v_a_538_, v_b_539_);
return v___x_540_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0(lean_object* v_00_u03b2_541_, lean_object* v_a_542_, lean_object* v_x_543_){
_start:
{
uint8_t v___x_544_; 
v___x_544_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(v_a_542_, v_x_543_);
return v___x_544_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_545_, lean_object* v_a_546_, lean_object* v_x_547_){
_start:
{
uint8_t v_res_548_; lean_object* v_r_549_; 
v_res_548_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0(v_00_u03b2_545_, v_a_546_, v_x_547_);
lean_dec(v_x_547_);
lean_dec_ref(v_a_546_);
v_r_549_ = lean_box(v_res_548_);
return v_r_549_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1(lean_object* v_00_u03b2_550_, lean_object* v_data_551_){
_start:
{
lean_object* v___x_552_; 
v___x_552_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(v_data_551_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2(lean_object* v_00_u03b2_553_, lean_object* v_a_554_, lean_object* v_b_555_, lean_object* v_x_556_){
_start:
{
lean_object* v___x_557_; 
v___x_557_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(v_a_554_, v_b_555_, v_x_556_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_558_, lean_object* v_i_559_, lean_object* v_source_560_, lean_object* v_target_561_){
_start:
{
lean_object* v___x_562_; 
v___x_562_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(v_i_559_, v_source_560_, v_target_561_);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_563_, lean_object* v_x_564_, lean_object* v_x_565_){
_start:
{
lean_object* v___x_566_; 
v___x_566_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(v_x_564_, v_x_565_);
return v___x_566_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(lean_object* v_k_567_, lean_object* v_t_568_){
_start:
{
if (lean_obj_tag(v_t_568_) == 0)
{
lean_object* v_k_569_; lean_object* v_l_570_; lean_object* v_r_571_; uint8_t v___x_572_; 
v_k_569_ = lean_ctor_get(v_t_568_, 1);
v_l_570_ = lean_ctor_get(v_t_568_, 3);
v_r_571_ = lean_ctor_get(v_t_568_, 4);
v___x_572_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_567_, v_k_569_);
switch(v___x_572_)
{
case 0:
{
v_t_568_ = v_l_570_;
goto _start;
}
case 1:
{
uint8_t v___x_574_; 
v___x_574_ = 1;
return v___x_574_;
}
default: 
{
v_t_568_ = v_r_571_;
goto _start;
}
}
}
else
{
uint8_t v___x_576_; 
v___x_576_ = 0;
return v___x_576_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg___boxed(lean_object* v_k_577_, lean_object* v_t_578_){
_start:
{
uint8_t v_res_579_; lean_object* v_r_580_; 
v_res_579_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_k_577_, v_t_578_);
lean_dec(v_t_578_);
lean_dec(v_k_577_);
v_r_580_ = lean_box(v_res_579_);
return v_r_580_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0(lean_object* v_fst_581_, lean_object* v_e_582_){
_start:
{
uint8_t v___x_583_; 
v___x_583_ = l_Lean_Expr_hasFVar(v_e_582_);
if (v___x_583_ == 0)
{
uint8_t v___x_584_; 
v___x_584_ = 2;
return v___x_584_;
}
else
{
if (lean_obj_tag(v_e_582_) == 1)
{
lean_object* v_fvarId_585_; uint8_t v___x_586_; 
v_fvarId_585_ = lean_ctor_get(v_e_582_, 0);
v___x_586_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_fvarId_585_, v_fst_581_);
if (v___x_586_ == 0)
{
uint8_t v___x_587_; 
v___x_587_ = 1;
return v___x_587_;
}
else
{
uint8_t v___x_588_; 
v___x_588_ = 0;
return v___x_588_;
}
}
else
{
uint8_t v___x_589_; 
v___x_589_ = 1;
return v___x_589_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed(lean_object* v_fst_590_, lean_object* v_e_591_){
_start:
{
uint8_t v_res_592_; lean_object* v_r_593_; 
v_res_592_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0(v_fst_590_, v_e_591_);
lean_dec_ref(v_e_591_);
lean_dec(v_fst_590_);
v_r_593_ = lean_box(v_res_592_);
return v_r_593_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(lean_object* v___x_594_, uint8_t v___y_595_, lean_object* v_e_596_){
_start:
{
uint8_t v___x_597_; lean_object* v_d_599_; lean_object* v_b_600_; 
v___x_597_ = l_Lean_Expr_hasFVar(v_e_596_);
if (v___x_597_ == 0)
{
return v___x_597_;
}
else
{
switch(lean_obj_tag(v_e_596_))
{
case 7:
{
lean_object* v_binderType_603_; lean_object* v_body_604_; 
v_binderType_603_ = lean_ctor_get(v_e_596_, 1);
v_body_604_ = lean_ctor_get(v_e_596_, 2);
v_d_599_ = v_binderType_603_;
v_b_600_ = v_body_604_;
goto v___jp_598_;
}
case 6:
{
lean_object* v_binderType_605_; lean_object* v_body_606_; 
v_binderType_605_ = lean_ctor_get(v_e_596_, 1);
v_body_606_ = lean_ctor_get(v_e_596_, 2);
v_d_599_ = v_binderType_605_;
v_b_600_ = v_body_606_;
goto v___jp_598_;
}
case 10:
{
lean_object* v_expr_607_; 
v_expr_607_ = lean_ctor_get(v_e_596_, 1);
v_e_596_ = v_expr_607_;
goto _start;
}
case 11:
{
lean_object* v_struct_609_; 
v_struct_609_ = lean_ctor_get(v_e_596_, 2);
v_e_596_ = v_struct_609_;
goto _start;
}
case 8:
{
lean_object* v_type_611_; lean_object* v_value_612_; lean_object* v_body_613_; uint8_t v___x_614_; 
v_type_611_ = lean_ctor_get(v_e_596_, 1);
v_value_612_ = lean_ctor_get(v_e_596_, 2);
v_body_613_ = lean_ctor_get(v_e_596_, 3);
v___x_614_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_594_, v___y_595_, v_type_611_);
if (v___x_614_ == 0)
{
uint8_t v___x_615_; 
v___x_615_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_594_, v___y_595_, v_value_612_);
if (v___x_615_ == 0)
{
v_e_596_ = v_body_613_;
goto _start;
}
else
{
return v___x_597_;
}
}
else
{
return v___x_597_;
}
}
case 5:
{
lean_object* v_fn_617_; lean_object* v_arg_618_; uint8_t v___x_619_; 
v_fn_617_ = lean_ctor_get(v_e_596_, 0);
v_arg_618_ = lean_ctor_get(v_e_596_, 1);
v___x_619_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_594_, v___y_595_, v_fn_617_);
if (v___x_619_ == 0)
{
v_e_596_ = v_arg_618_;
goto _start;
}
else
{
return v___x_597_;
}
}
default: 
{
if (lean_obj_tag(v_e_596_) == 1)
{
lean_object* v_fvarId_621_; uint8_t v___x_622_; 
v_fvarId_621_ = lean_ctor_get(v_e_596_, 0);
v___x_622_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_fvarId_621_, v___x_594_);
return v___x_622_;
}
else
{
return v___y_595_;
}
}
}
}
v___jp_598_:
{
uint8_t v___x_601_; 
v___x_601_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_594_, v___y_595_, v_d_599_);
if (v___x_601_ == 0)
{
v_e_596_ = v_b_600_;
goto _start;
}
else
{
return v___x_597_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1___boxed(lean_object* v___x_623_, lean_object* v___y_624_, lean_object* v_e_625_){
_start:
{
uint8_t v___y_5612__boxed_626_; uint8_t v_res_627_; lean_object* v_r_628_; 
v___y_5612__boxed_626_ = lean_unbox(v___y_624_);
v_res_627_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_623_, v___y_5612__boxed_626_, v_e_625_);
lean_dec_ref(v_e_625_);
lean_dec(v___x_623_);
v_r_628_ = lean_box(v_res_627_);
return v_r_628_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(lean_object* v___x_629_, lean_object* v_e_630_){
_start:
{
uint8_t v___x_631_; lean_object* v_d_633_; lean_object* v_b_634_; 
v___x_631_ = l_Lean_Expr_hasFVar(v_e_630_);
if (v___x_631_ == 0)
{
return v___x_631_;
}
else
{
switch(lean_obj_tag(v_e_630_))
{
case 7:
{
lean_object* v_binderType_637_; lean_object* v_body_638_; 
v_binderType_637_ = lean_ctor_get(v_e_630_, 1);
v_body_638_ = lean_ctor_get(v_e_630_, 2);
v_d_633_ = v_binderType_637_;
v_b_634_ = v_body_638_;
goto v___jp_632_;
}
case 6:
{
lean_object* v_binderType_639_; lean_object* v_body_640_; 
v_binderType_639_ = lean_ctor_get(v_e_630_, 1);
v_body_640_ = lean_ctor_get(v_e_630_, 2);
v_d_633_ = v_binderType_639_;
v_b_634_ = v_body_640_;
goto v___jp_632_;
}
case 10:
{
lean_object* v_expr_641_; 
v_expr_641_ = lean_ctor_get(v_e_630_, 1);
v_e_630_ = v_expr_641_;
goto _start;
}
case 11:
{
lean_object* v_struct_643_; 
v_struct_643_ = lean_ctor_get(v_e_630_, 2);
v_e_630_ = v_struct_643_;
goto _start;
}
case 8:
{
lean_object* v_type_645_; lean_object* v_value_646_; lean_object* v_body_647_; uint8_t v___x_648_; 
v_type_645_ = lean_ctor_get(v_e_630_, 1);
v_value_646_ = lean_ctor_get(v_e_630_, 2);
v_body_647_ = lean_ctor_get(v_e_630_, 3);
v___x_648_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_629_, v_type_645_);
if (v___x_648_ == 0)
{
uint8_t v___x_649_; 
v___x_649_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_629_, v_value_646_);
if (v___x_649_ == 0)
{
v_e_630_ = v_body_647_;
goto _start;
}
else
{
return v___x_631_;
}
}
else
{
return v___x_631_;
}
}
case 5:
{
lean_object* v_fn_651_; lean_object* v_arg_652_; uint8_t v___x_653_; 
v_fn_651_ = lean_ctor_get(v_e_630_, 0);
v_arg_652_ = lean_ctor_get(v_e_630_, 1);
v___x_653_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_629_, v_fn_651_);
if (v___x_653_ == 0)
{
v_e_630_ = v_arg_652_;
goto _start;
}
else
{
return v___x_631_;
}
}
default: 
{
if (lean_obj_tag(v_e_630_) == 1)
{
lean_object* v_fvarId_655_; uint8_t v___x_656_; 
v_fvarId_655_ = lean_ctor_get(v_e_630_, 0);
v___x_656_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_fvarId_655_, v___x_629_);
return v___x_656_;
}
else
{
uint8_t v___x_657_; 
v___x_657_ = 0;
return v___x_657_;
}
}
}
}
v___jp_632_:
{
uint8_t v___x_635_; 
v___x_635_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_629_, v_d_633_);
if (v___x_635_ == 0)
{
v_e_630_ = v_b_634_;
goto _start;
}
else
{
return v___x_631_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___boxed(lean_object* v___x_658_, lean_object* v_e_659_){
_start:
{
uint8_t v_res_660_; lean_object* v_r_661_; 
v_res_660_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_658_, v_e_659_);
lean_dec_ref(v_e_659_);
lean_dec(v___x_658_);
v_r_661_ = lean_box(v_res_660_);
return v_r_661_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(lean_object* v_as_662_, size_t v_sz_663_, size_t v_i_664_, lean_object* v_b_665_){
_start:
{
lean_object* v_a_668_; uint8_t v___x_672_; 
v___x_672_ = lean_usize_dec_lt(v_i_664_, v_sz_663_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; 
v___x_673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_673_, 0, v_b_665_);
return v___x_673_;
}
else
{
lean_object* v_snd_674_; lean_object* v_fst_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_719_; 
v_snd_674_ = lean_ctor_get(v_b_665_, 1);
v_fst_675_ = lean_ctor_get(v_b_665_, 0);
v_isSharedCheck_719_ = !lean_is_exclusive(v_b_665_);
if (v_isSharedCheck_719_ == 0)
{
v___x_677_ = v_b_665_;
v_isShared_678_ = v_isSharedCheck_719_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_snd_674_);
lean_inc(v_fst_675_);
lean_dec(v_b_665_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_719_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v_fst_679_; lean_object* v_snd_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_718_; 
v_fst_679_ = lean_ctor_get(v_snd_674_, 0);
v_snd_680_ = lean_ctor_get(v_snd_674_, 1);
v_isSharedCheck_718_ = !lean_is_exclusive(v_snd_674_);
if (v_isSharedCheck_718_ == 0)
{
v___x_682_ = v_snd_674_;
v_isShared_683_ = v_isSharedCheck_718_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_snd_680_);
lean_inc(v_fst_679_);
lean_dec(v_snd_674_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_718_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v_a_684_; lean_object* v_decl_693_; uint8_t v___y_701_; lean_object* v___x_710_; uint8_t v___x_711_; 
v_a_684_ = lean_array_uget_borrowed(v_as_662_, v_i_664_);
v_decl_693_ = lean_ctor_get(v_a_684_, 0);
v___x_710_ = l_Lean_LocalDecl_type(v_decl_693_);
v___x_711_ = l_Lean_Expr_hasFVar(v___x_710_);
if (v___x_711_ == 0)
{
lean_dec_ref(v___x_710_);
v___y_701_ = v___x_711_;
goto v___jp_700_;
}
else
{
uint32_t v___x_712_; uint32_t v___x_713_; uint8_t v___x_714_; 
v___x_712_ = l_Lean_Expr_approxDepth(v___x_710_);
v___x_713_ = 6;
v___x_714_ = lean_uint32_dec_lt(v___x_712_, v___x_713_);
if (v___x_714_ == 0)
{
lean_object* v___f_715_; lean_object* v___x_716_; 
lean_inc(v_fst_675_);
v___f_715_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_715_, 0, v_fst_675_);
v___x_716_ = lean_find_ext_expr(v___f_715_, v___x_710_);
lean_dec_ref(v___x_710_);
lean_dec_ref(v___f_715_);
if (lean_obj_tag(v___x_716_) == 0)
{
v___y_701_ = v___x_714_;
goto v___jp_700_;
}
else
{
lean_dec_ref_known(v___x_716_, 1);
lean_del_object(v___x_682_);
lean_del_object(v___x_677_);
goto v___jp_694_;
}
}
else
{
uint8_t v___x_717_; 
v___x_717_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v_fst_675_, v___x_710_);
lean_dec_ref(v___x_710_);
if (v___x_717_ == 0)
{
v___y_701_ = v___x_717_;
goto v___jp_700_;
}
else
{
lean_del_object(v___x_682_);
lean_del_object(v___x_677_);
goto v___jp_694_;
}
}
}
v___jp_685_:
{
lean_object* v___x_686_; lean_object* v___x_688_; 
lean_inc(v_a_684_);
v___x_686_ = lean_array_push(v_fst_679_, v_a_684_);
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 0, v___x_686_);
v___x_688_ = v___x_682_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_686_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_snd_680_);
v___x_688_ = v_reuseFailAlloc_692_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
lean_object* v___x_690_; 
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 1, v___x_688_);
v___x_690_ = v___x_677_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v_fst_675_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v___x_688_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
v_a_668_ = v___x_690_;
goto v___jp_667_;
}
}
}
v___jp_694_:
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
lean_inc(v_a_684_);
v___x_695_ = lean_array_push(v_snd_680_, v_a_684_);
v___x_696_ = l_Lean_LocalDecl_fvarId(v_decl_693_);
v___x_697_ = l_Lean_FVarIdSet_insert(v_fst_675_, v___x_696_);
v___x_698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_698_, 0, v_fst_679_);
lean_ctor_set(v___x_698_, 1, v___x_695_);
v___x_699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_699_, 0, v___x_697_);
lean_ctor_set(v___x_699_, 1, v___x_698_);
v_a_668_ = v___x_699_;
goto v___jp_667_;
}
v___jp_700_:
{
lean_object* v___x_702_; uint8_t v___x_703_; 
v___x_702_ = l_Lean_LocalDecl_value(v_decl_693_, v___y_701_);
v___x_703_ = l_Lean_Expr_hasFVar(v___x_702_);
if (v___x_703_ == 0)
{
lean_dec_ref(v___x_702_);
goto v___jp_685_;
}
else
{
uint32_t v___x_704_; uint32_t v___x_705_; uint8_t v___x_706_; 
v___x_704_ = l_Lean_Expr_approxDepth(v___x_702_);
v___x_705_ = 6;
v___x_706_ = lean_uint32_dec_lt(v___x_704_, v___x_705_);
if (v___x_706_ == 0)
{
lean_object* v___f_707_; lean_object* v___x_708_; 
lean_inc(v_fst_675_);
v___f_707_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_707_, 0, v_fst_675_);
v___x_708_ = lean_find_ext_expr(v___f_707_, v___x_702_);
lean_dec_ref(v___x_702_);
lean_dec_ref(v___f_707_);
if (lean_obj_tag(v___x_708_) == 0)
{
goto v___jp_685_;
}
else
{
lean_dec_ref_known(v___x_708_, 1);
lean_del_object(v___x_682_);
lean_del_object(v___x_677_);
goto v___jp_694_;
}
}
else
{
uint8_t v___x_709_; 
v___x_709_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v_fst_675_, v___y_701_, v___x_702_);
lean_dec_ref(v___x_702_);
if (v___x_709_ == 0)
{
goto v___jp_685_;
}
else
{
lean_del_object(v___x_682_);
lean_del_object(v___x_677_);
goto v___jp_694_;
}
}
}
}
}
}
}
v___jp_667_:
{
size_t v___x_669_; size_t v___x_670_; 
v___x_669_ = ((size_t)1ULL);
v___x_670_ = lean_usize_add(v_i_664_, v___x_669_);
v_i_664_ = v___x_670_;
v_b_665_ = v_a_668_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg___boxed(lean_object* v_as_720_, lean_object* v_sz_721_, lean_object* v_i_722_, lean_object* v_b_723_, lean_object* v___y_724_){
_start:
{
size_t v_sz_boxed_725_; size_t v_i_boxed_726_; lean_object* v_res_727_; 
v_sz_boxed_725_ = lean_unbox_usize(v_sz_721_);
lean_dec(v_sz_721_);
v_i_boxed_726_ = lean_unbox_usize(v_i_722_);
lean_dec(v_i_722_);
v_res_727_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(v_as_720_, v_sz_boxed_725_, v_i_boxed_726_, v_b_723_);
lean_dec_ref(v_as_720_);
return v_res_727_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3(lean_object* v_as_728_, size_t v_sz_729_, size_t v_i_730_, lean_object* v_b_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
lean_object* v_a_741_; uint8_t v___x_745_; 
v___x_745_ = lean_usize_dec_lt(v_i_730_, v_sz_729_);
if (v___x_745_ == 0)
{
lean_object* v___x_746_; 
v___x_746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_746_, 0, v_b_731_);
return v___x_746_;
}
else
{
lean_object* v_snd_747_; lean_object* v_fst_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_792_; 
v_snd_747_ = lean_ctor_get(v_b_731_, 1);
v_fst_748_ = lean_ctor_get(v_b_731_, 0);
v_isSharedCheck_792_ = !lean_is_exclusive(v_b_731_);
if (v_isSharedCheck_792_ == 0)
{
v___x_750_ = v_b_731_;
v_isShared_751_ = v_isSharedCheck_792_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_snd_747_);
lean_inc(v_fst_748_);
lean_dec(v_b_731_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_792_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v_fst_752_; lean_object* v_snd_753_; lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_791_; 
v_fst_752_ = lean_ctor_get(v_snd_747_, 0);
v_snd_753_ = lean_ctor_get(v_snd_747_, 1);
v_isSharedCheck_791_ = !lean_is_exclusive(v_snd_747_);
if (v_isSharedCheck_791_ == 0)
{
v___x_755_ = v_snd_747_;
v_isShared_756_ = v_isSharedCheck_791_;
goto v_resetjp_754_;
}
else
{
lean_inc(v_snd_753_);
lean_inc(v_fst_752_);
lean_dec(v_snd_747_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_791_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
lean_object* v_a_757_; lean_object* v_decl_766_; uint8_t v___y_774_; lean_object* v___x_783_; uint8_t v___x_784_; 
v_a_757_ = lean_array_uget_borrowed(v_as_728_, v_i_730_);
v_decl_766_ = lean_ctor_get(v_a_757_, 0);
v___x_783_ = l_Lean_LocalDecl_type(v_decl_766_);
v___x_784_ = l_Lean_Expr_hasFVar(v___x_783_);
if (v___x_784_ == 0)
{
lean_dec_ref(v___x_783_);
v___y_774_ = v___x_784_;
goto v___jp_773_;
}
else
{
uint32_t v___x_785_; uint32_t v___x_786_; uint8_t v___x_787_; 
v___x_785_ = l_Lean_Expr_approxDepth(v___x_783_);
v___x_786_ = 6;
v___x_787_ = lean_uint32_dec_lt(v___x_785_, v___x_786_);
if (v___x_787_ == 0)
{
lean_object* v___f_788_; lean_object* v___x_789_; 
lean_inc(v_fst_748_);
v___f_788_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_788_, 0, v_fst_748_);
v___x_789_ = lean_find_ext_expr(v___f_788_, v___x_783_);
lean_dec_ref(v___x_783_);
lean_dec_ref(v___f_788_);
if (lean_obj_tag(v___x_789_) == 0)
{
v___y_774_ = v___x_787_;
goto v___jp_773_;
}
else
{
lean_dec_ref_known(v___x_789_, 1);
lean_del_object(v___x_755_);
lean_del_object(v___x_750_);
goto v___jp_767_;
}
}
else
{
uint8_t v___x_790_; 
v___x_790_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v_fst_748_, v___x_783_);
lean_dec_ref(v___x_783_);
if (v___x_790_ == 0)
{
v___y_774_ = v___x_790_;
goto v___jp_773_;
}
else
{
lean_del_object(v___x_755_);
lean_del_object(v___x_750_);
goto v___jp_767_;
}
}
}
v___jp_758_:
{
lean_object* v___x_759_; lean_object* v___x_761_; 
lean_inc(v_a_757_);
v___x_759_ = lean_array_push(v_fst_752_, v_a_757_);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 0, v___x_759_);
v___x_761_ = v___x_755_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v___x_759_);
lean_ctor_set(v_reuseFailAlloc_765_, 1, v_snd_753_);
v___x_761_ = v_reuseFailAlloc_765_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
lean_object* v___x_763_; 
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 1, v___x_761_);
v___x_763_ = v___x_750_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_fst_748_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v___x_761_);
v___x_763_ = v_reuseFailAlloc_764_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
v_a_741_ = v___x_763_;
goto v___jp_740_;
}
}
}
v___jp_767_:
{
lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
lean_inc(v_a_757_);
v___x_768_ = lean_array_push(v_snd_753_, v_a_757_);
v___x_769_ = l_Lean_LocalDecl_fvarId(v_decl_766_);
v___x_770_ = l_Lean_FVarIdSet_insert(v_fst_748_, v___x_769_);
v___x_771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_771_, 0, v_fst_752_);
lean_ctor_set(v___x_771_, 1, v___x_768_);
v___x_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_772_, 0, v___x_770_);
lean_ctor_set(v___x_772_, 1, v___x_771_);
v_a_741_ = v___x_772_;
goto v___jp_740_;
}
v___jp_773_:
{
lean_object* v___x_775_; uint8_t v___x_776_; 
v___x_775_ = l_Lean_LocalDecl_value(v_decl_766_, v___y_774_);
v___x_776_ = l_Lean_Expr_hasFVar(v___x_775_);
if (v___x_776_ == 0)
{
lean_dec_ref(v___x_775_);
goto v___jp_758_;
}
else
{
uint32_t v___x_777_; uint32_t v___x_778_; uint8_t v___x_779_; 
v___x_777_ = l_Lean_Expr_approxDepth(v___x_775_);
v___x_778_ = 6;
v___x_779_ = lean_uint32_dec_lt(v___x_777_, v___x_778_);
if (v___x_779_ == 0)
{
lean_object* v___f_780_; lean_object* v___x_781_; 
lean_inc(v_fst_748_);
v___f_780_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_780_, 0, v_fst_748_);
v___x_781_ = lean_find_ext_expr(v___f_780_, v___x_775_);
lean_dec_ref(v___x_775_);
lean_dec_ref(v___f_780_);
if (lean_obj_tag(v___x_781_) == 0)
{
goto v___jp_758_;
}
else
{
lean_dec_ref_known(v___x_781_, 1);
lean_del_object(v___x_755_);
lean_del_object(v___x_750_);
goto v___jp_767_;
}
}
else
{
uint8_t v___x_782_; 
v___x_782_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v_fst_748_, v___y_774_, v___x_775_);
lean_dec_ref(v___x_775_);
if (v___x_782_ == 0)
{
goto v___jp_758_;
}
else
{
lean_del_object(v___x_755_);
lean_del_object(v___x_750_);
goto v___jp_767_;
}
}
}
}
}
}
}
v___jp_740_:
{
size_t v___x_742_; size_t v___x_743_; lean_object* v___x_744_; 
v___x_742_ = ((size_t)1ULL);
v___x_743_ = lean_usize_add(v_i_730_, v___x_742_);
v___x_744_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(v_as_728_, v_sz_729_, v___x_743_, v_a_741_);
return v___x_744_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___boxed(lean_object* v_as_793_, lean_object* v_sz_794_, lean_object* v_i_795_, lean_object* v_b_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_){
_start:
{
size_t v_sz_boxed_805_; size_t v_i_boxed_806_; lean_object* v_res_807_; 
v_sz_boxed_805_ = lean_unbox_usize(v_sz_794_);
lean_dec(v_sz_794_);
v_i_boxed_806_ = lean_unbox_usize(v_i_795_);
lean_dec(v_i_795_);
v_res_807_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3(v_as_793_, v_sz_boxed_805_, v_i_boxed_806_, v_b_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
lean_dec(v___y_803_);
lean_dec_ref(v___y_802_);
lean_dec(v___y_801_);
lean_dec_ref(v___y_800_);
lean_dec(v___y_799_);
lean_dec(v___y_798_);
lean_dec_ref(v___y_797_);
lean_dec_ref(v_as_793_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls(lean_object* v_fvar_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_){
_start:
{
lean_object* v_fvarSet_819_; lean_object* v_fvarSet_820_; lean_object* v___x_821_; lean_object* v_decls_822_; lean_object* v___x_823_; lean_object* v___x_824_; size_t v_sz_825_; size_t v___x_826_; lean_object* v___x_827_; 
v_fvarSet_819_ = lean_box(1);
v_fvarSet_820_ = l_Lean_FVarIdSet_insert(v_fvarSet_819_, v_fvar_810_);
v___x_821_ = lean_st_ref_get(v_a_813_);
v_decls_822_ = lean_ctor_get(v___x_821_, 1);
lean_inc_ref(v_decls_822_);
lean_dec(v___x_821_);
v___x_823_ = ((lean_object*)(l_Lean_Meta_ExtractLets_flushDecls___closed__0));
v___x_824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_824_, 0, v_fvarSet_820_);
lean_ctor_set(v___x_824_, 1, v___x_823_);
v_sz_825_ = lean_array_size(v_decls_822_);
v___x_826_ = ((size_t)0ULL);
v___x_827_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3(v_decls_822_, v_sz_825_, v___x_826_, v___x_824_, v_a_811_, v_a_812_, v_a_813_, v_a_814_, v_a_815_, v_a_816_, v_a_817_);
lean_dec_ref(v_decls_822_);
if (lean_obj_tag(v___x_827_) == 0)
{
lean_object* v_a_828_; lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_850_; 
v_a_828_ = lean_ctor_get(v___x_827_, 0);
v_isSharedCheck_850_ = !lean_is_exclusive(v___x_827_);
if (v_isSharedCheck_850_ == 0)
{
v___x_830_ = v___x_827_;
v_isShared_831_ = v_isSharedCheck_850_;
goto v_resetjp_829_;
}
else
{
lean_inc(v_a_828_);
lean_dec(v___x_827_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_850_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
lean_object* v_snd_832_; lean_object* v_fst_833_; lean_object* v_snd_834_; lean_object* v___x_835_; lean_object* v_givenNames_836_; lean_object* v_valueMap_837_; lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_848_; 
v_snd_832_ = lean_ctor_get(v_a_828_, 1);
lean_inc(v_snd_832_);
lean_dec(v_a_828_);
v_fst_833_ = lean_ctor_get(v_snd_832_, 0);
lean_inc(v_fst_833_);
v_snd_834_ = lean_ctor_get(v_snd_832_, 1);
lean_inc(v_snd_834_);
lean_dec(v_snd_832_);
v___x_835_ = lean_st_ref_take(v_a_813_);
v_givenNames_836_ = lean_ctor_get(v___x_835_, 0);
v_valueMap_837_ = lean_ctor_get(v___x_835_, 2);
v_isSharedCheck_848_ = !lean_is_exclusive(v___x_835_);
if (v_isSharedCheck_848_ == 0)
{
lean_object* v_unused_849_; 
v_unused_849_ = lean_ctor_get(v___x_835_, 1);
lean_dec(v_unused_849_);
v___x_839_ = v___x_835_;
v_isShared_840_ = v_isSharedCheck_848_;
goto v_resetjp_838_;
}
else
{
lean_inc(v_valueMap_837_);
lean_inc(v_givenNames_836_);
lean_dec(v___x_835_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_848_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
lean_object* v___x_842_; 
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 1, v_fst_833_);
v___x_842_ = v___x_839_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v_givenNames_836_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v_fst_833_);
lean_ctor_set(v_reuseFailAlloc_847_, 2, v_valueMap_837_);
v___x_842_ = v_reuseFailAlloc_847_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
lean_object* v___x_843_; lean_object* v___x_845_; 
v___x_843_ = lean_st_ref_put(v_a_813_, v___x_842_);
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 0, v_snd_834_);
v___x_845_ = v___x_830_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v_snd_834_);
v___x_845_ = v_reuseFailAlloc_846_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
return v___x_845_;
}
}
}
}
}
else
{
lean_object* v_a_851_; lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_858_; 
v_a_851_ = lean_ctor_get(v___x_827_, 0);
v_isSharedCheck_858_ = !lean_is_exclusive(v___x_827_);
if (v_isSharedCheck_858_ == 0)
{
v___x_853_ = v___x_827_;
v_isShared_854_ = v_isSharedCheck_858_;
goto v_resetjp_852_;
}
else
{
lean_inc(v_a_851_);
lean_dec(v___x_827_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_858_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
lean_object* v___x_856_; 
if (v_isShared_854_ == 0)
{
v___x_856_ = v___x_853_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_a_851_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
return v___x_856_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls___boxed(lean_object* v_fvar_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_){
_start:
{
lean_object* v_res_868_; 
v_res_868_ = l_Lean_Meta_ExtractLets_flushDecls(v_fvar_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_);
lean_dec(v_a_866_);
lean_dec_ref(v_a_865_);
lean_dec(v_a_864_);
lean_dec_ref(v_a_863_);
lean_dec(v_a_862_);
lean_dec(v_a_861_);
lean_dec_ref(v_a_860_);
return v_res_868_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0(lean_object* v_00_u03b2_869_, lean_object* v_k_870_, lean_object* v_t_871_){
_start:
{
uint8_t v___x_872_; 
v___x_872_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_k_870_, v_t_871_);
return v___x_872_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___boxed(lean_object* v_00_u03b2_873_, lean_object* v_k_874_, lean_object* v_t_875_){
_start:
{
uint8_t v_res_876_; lean_object* v_r_877_; 
v_res_876_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0(v_00_u03b2_873_, v_k_874_, v_t_875_);
lean_dec(v_t_875_);
lean_dec(v_k_874_);
v_r_877_ = lean_box(v_res_876_);
return v_r_877_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3(lean_object* v_as_878_, size_t v_sz_879_, size_t v_i_880_, lean_object* v_b_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_){
_start:
{
lean_object* v___x_890_; 
v___x_890_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(v_as_878_, v_sz_879_, v_i_880_, v_b_881_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___boxed(lean_object* v_as_891_, lean_object* v_sz_892_, lean_object* v_i_893_, lean_object* v_b_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_){
_start:
{
size_t v_sz_boxed_903_; size_t v_i_boxed_904_; lean_object* v_res_905_; 
v_sz_boxed_903_ = lean_unbox_usize(v_sz_892_);
lean_dec(v_sz_892_);
v_i_boxed_904_ = lean_unbox_usize(v_i_893_);
lean_dec(v_i_893_);
v_res_905_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3(v_as_891_, v_sz_boxed_903_, v_i_boxed_904_, v_b_894_, v___y_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_);
lean_dec(v___y_901_);
lean_dec_ref(v___y_900_);
lean_dec(v___y_899_);
lean_dec_ref(v___y_898_);
lean_dec(v___y_897_);
lean_dec(v___y_896_);
lean_dec_ref(v___y_895_);
lean_dec_ref(v_as_891_);
return v_res_905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0(lean_object* v_x_906_){
_start:
{
lean_object* v_decl_907_; 
v_decl_907_ = lean_ctor_get(v_x_906_, 0);
lean_inc_ref(v_decl_907_);
return v_decl_907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0___boxed(lean_object* v_x_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0(v_x_908_);
lean_dec_ref(v_x_908_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1(lean_object* v_lctx_910_, lean_object* v_x1_911_, lean_object* v_x2_912_){
_start:
{
lean_object* v_decl_913_; lean_object* v___x_914_; uint8_t v___x_915_; 
v_decl_913_ = lean_ctor_get(v_x2_912_, 0);
v___x_914_ = l_Lean_LocalDecl_fvarId(v_decl_913_);
v___x_915_ = l_Lean_LocalContext_contains(v_lctx_910_, v___x_914_);
lean_dec(v___x_914_);
if (v___x_915_ == 0)
{
lean_object* v___x_916_; 
v___x_916_ = lean_array_push(v_x1_911_, v_x2_912_);
return v___x_916_;
}
else
{
lean_dec_ref(v_x2_912_);
return v_x1_911_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1___boxed(lean_object* v_lctx_917_, lean_object* v_x1_918_, lean_object* v_x2_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1(v_lctx_917_, v_x1_918_, v_x2_919_);
lean_dec_ref(v_lctx_917_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2(lean_object* v___f_940_, lean_object* v_inst_941_, lean_object* v_inst_942_, lean_object* v_k_943_, lean_object* v_decls_944_, lean_object* v_lctx_945_){
_start:
{
lean_object* v___y_947_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; uint8_t v___x_958_; 
v___x_954_ = lean_unsigned_to_nat(0u);
v___x_955_ = lean_array_get_size(v_decls_944_);
v___x_956_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_957_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__9));
v___x_958_ = lean_nat_dec_lt(v___x_954_, v___x_955_);
if (v___x_958_ == 0)
{
lean_dec_ref(v_lctx_945_);
lean_dec_ref(v_decls_944_);
v___y_947_ = v___x_956_;
goto v___jp_946_;
}
else
{
lean_object* v___f_959_; size_t v___x_960_; size_t v___x_961_; lean_object* v___x_962_; 
v___f_959_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_959_, 0, v_lctx_945_);
v___x_960_ = ((size_t)0ULL);
v___x_961_ = lean_usize_of_nat(v___x_955_);
v___x_962_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_957_, v___f_959_, v_decls_944_, v___x_960_, v___x_961_, v___x_956_);
v___y_947_ = v___x_962_;
goto v___jp_946_;
}
v___jp_946_:
{
lean_object* v___x_948_; size_t v_sz_949_; size_t v___x_950_; lean_object* v_decls_951_; lean_object* v___x_952_; lean_object* v___x_953_; 
v___x_948_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__9));
v_sz_949_ = lean_array_size(v___y_947_);
v___x_950_ = ((size_t)0ULL);
v_decls_951_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_948_, v___f_940_, v_sz_949_, v___x_950_, v___y_947_);
v___x_952_ = lean_array_to_list(v_decls_951_);
v___x_953_ = l_Lean_Meta_withExistingLocalDecls___redArg(v_inst_941_, v_inst_942_, v___x_952_, v_k_943_);
return v___x_953_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg(lean_object* v_inst_964_, lean_object* v_inst_965_, lean_object* v_inst_966_, lean_object* v_decls_967_, lean_object* v_k_968_){
_start:
{
lean_object* v_toBind_969_; lean_object* v___f_970_; lean_object* v___f_971_; lean_object* v___x_972_; 
v_toBind_969_ = lean_ctor_get(v_inst_964_, 1);
lean_inc(v_toBind_969_);
v___f_970_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___closed__0));
v___f_971_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2), 6, 5);
lean_closure_set(v___f_971_, 0, v___f_970_);
lean_closure_set(v___f_971_, 1, v_inst_965_);
lean_closure_set(v___f_971_, 2, v_inst_964_);
lean_closure_set(v___f_971_, 3, v_k_968_);
lean_closure_set(v___f_971_, 4, v_decls_967_);
v___x_972_ = lean_apply_4(v_toBind_969_, lean_box(0), lean_box(0), v_inst_966_, v___f_971_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext(lean_object* v_m_973_, lean_object* v_00_u03b1_974_, lean_object* v_inst_975_, lean_object* v_inst_976_, lean_object* v_inst_977_, lean_object* v_decls_978_, lean_object* v_k_979_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg(v_inst_975_, v_inst_976_, v_inst_977_, v_decls_978_, v_k_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(lean_object* v_as_981_, size_t v_i_982_, size_t v_stop_983_, lean_object* v_b_984_){
_start:
{
uint8_t v___x_985_; 
v___x_985_ = lean_usize_dec_eq(v_i_982_, v_stop_983_);
if (v___x_985_ == 0)
{
size_t v___x_986_; size_t v___x_987_; lean_object* v___x_988_; lean_object* v_decl_989_; uint8_t v_isLet_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; 
v___x_986_ = ((size_t)1ULL);
v___x_987_ = lean_usize_sub(v_i_982_, v___x_986_);
v___x_988_ = lean_array_uget_borrowed(v_as_981_, v___x_987_);
v_decl_989_ = lean_ctor_get(v___x_988_, 0);
v_isLet_990_ = lean_ctor_get_uint8(v___x_988_, sizeof(void*)*1);
v___x_991_ = l_Lean_LocalDecl_userName(v_decl_989_);
v___x_992_ = l_Lean_LocalDecl_type(v_decl_989_);
v___x_993_ = l_Lean_LocalDecl_value(v_decl_989_, v___x_985_);
lean_inc_ref(v_decl_989_);
v___x_994_ = l_Lean_LocalDecl_toExpr(v_decl_989_);
v___x_995_ = lean_unsigned_to_nat(1u);
v___x_996_ = lean_mk_empty_array_with_capacity(v___x_995_);
v___x_997_ = lean_array_push(v___x_996_, v___x_994_);
v___x_998_ = lean_expr_abstract(v_b_984_, v___x_997_);
lean_dec_ref(v___x_997_);
lean_dec_ref(v_b_984_);
if (v_isLet_990_ == 0)
{
uint8_t v___x_999_; lean_object* v___x_1000_; 
v___x_999_ = 1;
v___x_1000_ = l_Lean_Expr_letE___override(v___x_991_, v___x_992_, v___x_993_, v___x_998_, v___x_999_);
v_i_982_ = v___x_987_;
v_b_984_ = v___x_1000_;
goto _start;
}
else
{
lean_object* v___x_1002_; 
v___x_1002_ = l_Lean_Expr_letE___override(v___x_991_, v___x_992_, v___x_993_, v___x_998_, v___x_985_);
v_i_982_ = v___x_987_;
v_b_984_ = v___x_1002_;
goto _start;
}
}
else
{
return v_b_984_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0___boxed(lean_object* v_as_1004_, lean_object* v_i_1005_, lean_object* v_stop_1006_, lean_object* v_b_1007_){
_start:
{
size_t v_i_boxed_1008_; size_t v_stop_boxed_1009_; lean_object* v_res_1010_; 
v_i_boxed_1008_ = lean_unbox_usize(v_i_1005_);
lean_dec(v_i_1005_);
v_stop_boxed_1009_ = lean_unbox_usize(v_stop_1006_);
lean_dec(v_stop_1006_);
v_res_1010_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(v_as_1004_, v_i_boxed_1008_, v_stop_boxed_1009_, v_b_1007_);
lean_dec_ref(v_as_1004_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_mkLetDecls(lean_object* v_decls_1011_, lean_object* v_e_1012_){
_start:
{
lean_object* v___x_1013_; lean_object* v___x_1014_; uint8_t v___x_1015_; 
v___x_1013_ = lean_array_get_size(v_decls_1011_);
v___x_1014_ = lean_unsigned_to_nat(0u);
v___x_1015_ = lean_nat_dec_lt(v___x_1014_, v___x_1013_);
if (v___x_1015_ == 0)
{
return v_e_1012_;
}
else
{
size_t v___x_1016_; size_t v___x_1017_; lean_object* v___x_1018_; 
v___x_1016_ = lean_usize_of_nat(v___x_1013_);
v___x_1017_ = ((size_t)0ULL);
v___x_1018_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(v_decls_1011_, v___x_1016_, v___x_1017_, v_e_1012_);
return v___x_1018_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_mkLetDecls___boxed(lean_object* v_decls_1019_, lean_object* v_e_1020_){
_start:
{
lean_object* v_res_1021_; 
v_res_1021_ = l_Lean_Meta_ExtractLets_mkLetDecls(v_decls_1019_, v_e_1020_);
lean_dec_ref(v_decls_1019_);
return v_res_1021_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(lean_object* v_fvarId_1022_, size_t v_sz_1023_, size_t v_i_1024_, lean_object* v_bs_1025_){
_start:
{
uint8_t v___x_1026_; 
v___x_1026_ = lean_usize_dec_lt(v_i_1024_, v_sz_1023_);
if (v___x_1026_ == 0)
{
return v_bs_1025_;
}
else
{
lean_object* v_v_1027_; lean_object* v_decl_1028_; lean_object* v___x_1029_; lean_object* v_bs_x27_1030_; lean_object* v___y_1032_; lean_object* v___x_1037_; uint8_t v___x_1038_; 
v_v_1027_ = lean_array_uget(v_bs_1025_, v_i_1024_);
v_decl_1028_ = lean_ctor_get(v_v_1027_, 0);
v___x_1029_ = lean_unsigned_to_nat(0u);
v_bs_x27_1030_ = lean_array_uset(v_bs_1025_, v_i_1024_, v___x_1029_);
v___x_1037_ = l_Lean_LocalDecl_fvarId(v_decl_1028_);
v___x_1038_ = l_Lean_instBEqFVarId_beq(v___x_1037_, v_fvarId_1022_);
lean_dec(v___x_1037_);
if (v___x_1038_ == 0)
{
v___y_1032_ = v_v_1027_;
goto v___jp_1031_;
}
else
{
lean_object* v___x_1040_; uint8_t v_isShared_1041_; uint8_t v_isSharedCheck_1045_; 
lean_inc_ref(v_decl_1028_);
v_isSharedCheck_1045_ = !lean_is_exclusive(v_v_1027_);
if (v_isSharedCheck_1045_ == 0)
{
lean_object* v_unused_1046_; 
v_unused_1046_ = lean_ctor_get(v_v_1027_, 0);
lean_dec(v_unused_1046_);
v___x_1040_ = v_v_1027_;
v_isShared_1041_ = v_isSharedCheck_1045_;
goto v_resetjp_1039_;
}
else
{
lean_dec(v_v_1027_);
v___x_1040_ = lean_box(0);
v_isShared_1041_ = v_isSharedCheck_1045_;
goto v_resetjp_1039_;
}
v_resetjp_1039_:
{
lean_object* v___x_1043_; 
if (v_isShared_1041_ == 0)
{
v___x_1043_ = v___x_1040_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v_decl_1028_);
v___x_1043_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
lean_ctor_set_uint8(v___x_1043_, sizeof(void*)*1, v___x_1038_);
v___y_1032_ = v___x_1043_;
goto v___jp_1031_;
}
}
}
v___jp_1031_:
{
size_t v___x_1033_; size_t v___x_1034_; lean_object* v___x_1035_; 
v___x_1033_ = ((size_t)1ULL);
v___x_1034_ = lean_usize_add(v_i_1024_, v___x_1033_);
v___x_1035_ = lean_array_uset(v_bs_x27_1030_, v_i_1024_, v___y_1032_);
v_i_1024_ = v___x_1034_;
v_bs_1025_ = v___x_1035_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0___boxed(lean_object* v_fvarId_1047_, lean_object* v_sz_1048_, lean_object* v_i_1049_, lean_object* v_bs_1050_){
_start:
{
size_t v_sz_boxed_1051_; size_t v_i_boxed_1052_; lean_object* v_res_1053_; 
v_sz_boxed_1051_ = lean_unbox_usize(v_sz_1048_);
lean_dec(v_sz_1048_);
v_i_boxed_1052_ = lean_unbox_usize(v_i_1049_);
lean_dec(v_i_1049_);
v_res_1053_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(v_fvarId_1047_, v_sz_boxed_1051_, v_i_boxed_1052_, v_bs_1050_);
lean_dec(v_fvarId_1047_);
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___redArg(lean_object* v_fvarId_1054_, lean_object* v_a_1055_){
_start:
{
lean_object* v___x_1057_; lean_object* v_givenNames_1058_; lean_object* v_decls_1059_; lean_object* v_valueMap_1060_; lean_object* v___x_1062_; uint8_t v_isShared_1063_; uint8_t v_isSharedCheck_1073_; 
v___x_1057_ = lean_st_ref_take(v_a_1055_);
v_givenNames_1058_ = lean_ctor_get(v___x_1057_, 0);
v_decls_1059_ = lean_ctor_get(v___x_1057_, 1);
v_valueMap_1060_ = lean_ctor_get(v___x_1057_, 2);
v_isSharedCheck_1073_ = !lean_is_exclusive(v___x_1057_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1062_ = v___x_1057_;
v_isShared_1063_ = v_isSharedCheck_1073_;
goto v_resetjp_1061_;
}
else
{
lean_inc(v_valueMap_1060_);
lean_inc(v_decls_1059_);
lean_inc(v_givenNames_1058_);
lean_dec(v___x_1057_);
v___x_1062_ = lean_box(0);
v_isShared_1063_ = v_isSharedCheck_1073_;
goto v_resetjp_1061_;
}
v_resetjp_1061_:
{
lean_object* v___x_1064_; size_t v_sz_1065_; size_t v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1069_; 
v___x_1064_ = lean_box(0);
v_sz_1065_ = lean_array_size(v_decls_1059_);
v___x_1066_ = ((size_t)0ULL);
v___x_1067_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(v_fvarId_1054_, v_sz_1065_, v___x_1066_, v_decls_1059_);
if (v_isShared_1063_ == 0)
{
lean_ctor_set(v___x_1062_, 1, v___x_1067_);
v___x_1069_ = v___x_1062_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v_givenNames_1058_);
lean_ctor_set(v_reuseFailAlloc_1072_, 1, v___x_1067_);
lean_ctor_set(v_reuseFailAlloc_1072_, 2, v_valueMap_1060_);
v___x_1069_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1070_ = lean_st_ref_put(v_a_1055_, v___x_1069_);
v___x_1071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1071_, 0, v___x_1064_);
return v___x_1071_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___redArg___boxed(lean_object* v_fvarId_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_){
_start:
{
lean_object* v_res_1077_; 
v_res_1077_ = l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_fvarId_1074_, v_a_1075_);
lean_dec(v_a_1075_);
lean_dec(v_fvarId_1074_);
return v_res_1077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet(lean_object* v_fvarId_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_){
_start:
{
lean_object* v___x_1087_; 
v___x_1087_ = l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_fvarId_1078_, v_a_1081_);
return v___x_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___boxed(lean_object* v_fvarId_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_){
_start:
{
lean_object* v_res_1097_; 
v_res_1097_ = l_Lean_Meta_ExtractLets_ensureIsLet(v_fvarId_1088_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_);
lean_dec(v_a_1095_);
lean_dec_ref(v_a_1094_);
lean_dec(v_a_1093_);
lean_dec_ref(v_a_1092_);
lean_dec(v_a_1091_);
lean_dec(v_a_1090_);
lean_dec_ref(v_a_1089_);
lean_dec(v_fvarId_1088_);
return v_res_1097_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(size_t v_sz_1098_, size_t v_i_1099_, lean_object* v_bs_1100_){
_start:
{
uint8_t v___x_1101_; 
v___x_1101_ = lean_usize_dec_lt(v_i_1099_, v_sz_1098_);
if (v___x_1101_ == 0)
{
return v_bs_1100_;
}
else
{
lean_object* v_v_1102_; lean_object* v_decl_1103_; lean_object* v___x_1104_; lean_object* v_bs_x27_1105_; size_t v___x_1106_; size_t v___x_1107_; lean_object* v___x_1108_; 
v_v_1102_ = lean_array_uget_borrowed(v_bs_1100_, v_i_1099_);
v_decl_1103_ = lean_ctor_get(v_v_1102_, 0);
lean_inc_ref(v_decl_1103_);
v___x_1104_ = lean_unsigned_to_nat(0u);
v_bs_x27_1105_ = lean_array_uset(v_bs_1100_, v_i_1099_, v___x_1104_);
v___x_1106_ = ((size_t)1ULL);
v___x_1107_ = lean_usize_add(v_i_1099_, v___x_1106_);
v___x_1108_ = lean_array_uset(v_bs_x27_1105_, v_i_1099_, v_decl_1103_);
v_i_1099_ = v___x_1107_;
v_bs_1100_ = v___x_1108_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1___boxed(lean_object* v_sz_1110_, lean_object* v_i_1111_, lean_object* v_bs_1112_){
_start:
{
size_t v_sz_boxed_1113_; size_t v_i_boxed_1114_; lean_object* v_res_1115_; 
v_sz_boxed_1113_ = lean_unbox_usize(v_sz_1110_);
lean_dec(v_sz_1110_);
v_i_boxed_1114_ = lean_unbox_usize(v_i_1111_);
lean_dec(v_i_1111_);
v_res_1115_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_boxed_1113_, v_i_boxed_1114_, v_bs_1112_);
return v_res_1115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0(lean_object* v_x_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
lean_object* v___x_1125_; 
lean_inc(v___y_1119_);
lean_inc(v___y_1118_);
lean_inc_ref(v___y_1117_);
v___x_1125_ = lean_apply_8(v_x_1116_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, lean_box(0));
return v___x_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0___boxed(lean_object* v_x_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0(v_x_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_);
lean_dec(v___y_1129_);
lean_dec(v___y_1128_);
lean_dec_ref(v___y_1127_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(lean_object* v_decls_1136_, lean_object* v_x_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
lean_object* v___f_1146_; lean_object* v___x_1147_; 
lean_inc(v___y_1140_);
lean_inc(v___y_1139_);
lean_inc_ref(v___y_1138_);
v___f_1146_ = lean_alloc_closure((void*)(l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1146_, 0, v_x_1137_);
lean_closure_set(v___f_1146_, 1, v___y_1138_);
lean_closure_set(v___f_1146_, 2, v___y_1139_);
lean_closure_set(v___f_1146_, 3, v___y_1140_);
v___x_1147_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_1136_, v___f_1146_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_);
if (lean_obj_tag(v___x_1147_) == 0)
{
return v___x_1147_;
}
else
{
lean_object* v_a_1148_; lean_object* v___x_1150_; uint8_t v_isShared_1151_; uint8_t v_isSharedCheck_1155_; 
v_a_1148_ = lean_ctor_get(v___x_1147_, 0);
v_isSharedCheck_1155_ = !lean_is_exclusive(v___x_1147_);
if (v_isSharedCheck_1155_ == 0)
{
v___x_1150_ = v___x_1147_;
v_isShared_1151_ = v_isSharedCheck_1155_;
goto v_resetjp_1149_;
}
else
{
lean_inc(v_a_1148_);
lean_dec(v___x_1147_);
v___x_1150_ = lean_box(0);
v_isShared_1151_ = v_isSharedCheck_1155_;
goto v_resetjp_1149_;
}
v_resetjp_1149_:
{
lean_object* v___x_1153_; 
if (v_isShared_1151_ == 0)
{
v___x_1153_ = v___x_1150_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v_a_1148_);
v___x_1153_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
return v___x_1153_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___boxed(lean_object* v_decls_1156_, lean_object* v_x_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_){
_start:
{
lean_object* v_res_1166_; 
v_res_1166_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v_decls_1156_, v_x_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_);
lean_dec(v___y_1164_);
lean_dec_ref(v___y_1163_);
lean_dec(v___y_1162_);
lean_dec_ref(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec(v___y_1159_);
lean_dec_ref(v___y_1158_);
return v_res_1166_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(lean_object* v___x_1167_, lean_object* v_as_1168_, size_t v_i_1169_, size_t v_stop_1170_, lean_object* v_b_1171_){
_start:
{
lean_object* v___y_1173_; uint8_t v___x_1177_; 
v___x_1177_ = lean_usize_dec_eq(v_i_1169_, v_stop_1170_);
if (v___x_1177_ == 0)
{
lean_object* v___x_1178_; lean_object* v_decl_1179_; lean_object* v___x_1180_; uint8_t v___x_1181_; 
v___x_1178_ = lean_array_uget_borrowed(v_as_1168_, v_i_1169_);
v_decl_1179_ = lean_ctor_get(v___x_1178_, 0);
v___x_1180_ = l_Lean_LocalDecl_fvarId(v_decl_1179_);
v___x_1181_ = l_Lean_LocalContext_contains(v___x_1167_, v___x_1180_);
lean_dec(v___x_1180_);
if (v___x_1181_ == 0)
{
lean_object* v___x_1182_; 
lean_inc(v___x_1178_);
v___x_1182_ = lean_array_push(v_b_1171_, v___x_1178_);
v___y_1173_ = v___x_1182_;
goto v___jp_1172_;
}
else
{
v___y_1173_ = v_b_1171_;
goto v___jp_1172_;
}
}
else
{
return v_b_1171_;
}
v___jp_1172_:
{
size_t v___x_1174_; size_t v___x_1175_; 
v___x_1174_ = ((size_t)1ULL);
v___x_1175_ = lean_usize_add(v_i_1169_, v___x_1174_);
v_i_1169_ = v___x_1175_;
v_b_1171_ = v___y_1173_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3___boxed(lean_object* v___x_1183_, lean_object* v_as_1184_, lean_object* v_i_1185_, lean_object* v_stop_1186_, lean_object* v_b_1187_){
_start:
{
size_t v_i_boxed_1188_; size_t v_stop_boxed_1189_; lean_object* v_res_1190_; 
v_i_boxed_1188_ = lean_unbox_usize(v_i_1185_);
lean_dec(v_i_1185_);
v_stop_boxed_1189_ = lean_unbox_usize(v_stop_1186_);
lean_dec(v_stop_1186_);
v_res_1190_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(v___x_1183_, v_as_1184_, v_i_boxed_1188_, v_stop_boxed_1189_, v_b_1187_);
lean_dec_ref(v_as_1184_);
lean_dec_ref(v___x_1183_);
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(lean_object* v_decls_1191_, lean_object* v_k_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_){
_start:
{
lean_object* v___y_1202_; lean_object* v_lctx_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; uint8_t v___x_1212_; 
v_lctx_1208_ = lean_ctor_get(v___y_1196_, 2);
v___x_1209_ = lean_unsigned_to_nat(0u);
v___x_1210_ = lean_array_get_size(v_decls_1191_);
v___x_1211_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_1212_ = lean_nat_dec_lt(v___x_1209_, v___x_1210_);
if (v___x_1212_ == 0)
{
v___y_1202_ = v___x_1211_;
goto v___jp_1201_;
}
else
{
size_t v___x_1213_; size_t v___x_1214_; lean_object* v___x_1215_; 
v___x_1213_ = ((size_t)0ULL);
v___x_1214_ = lean_usize_of_nat(v___x_1210_);
v___x_1215_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(v_lctx_1208_, v_decls_1191_, v___x_1213_, v___x_1214_, v___x_1211_);
v___y_1202_ = v___x_1215_;
goto v___jp_1201_;
}
v___jp_1201_:
{
size_t v_sz_1203_; size_t v___x_1204_; lean_object* v_decls_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; 
v_sz_1203_ = lean_array_size(v___y_1202_);
v___x_1204_ = ((size_t)0ULL);
v_decls_1205_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_1203_, v___x_1204_, v___y_1202_);
v___x_1206_ = lean_array_to_list(v_decls_1205_);
v___x_1207_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v___x_1206_, v_k_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
return v___x_1207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg___boxed(lean_object* v_decls_1216_, lean_object* v_k_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_){
_start:
{
lean_object* v_res_1226_; 
v_res_1226_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v_decls_1216_, v_k_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_);
lean_dec(v___y_1224_);
lean_dec_ref(v___y_1223_);
lean_dec(v___y_1222_);
lean_dec_ref(v___y_1221_);
lean_dec(v___y_1220_);
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec_ref(v_decls_1216_);
return v_res_1226_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(lean_object* v_fvarId_1227_, lean_object* v_as_1228_, lean_object* v_j_1229_){
_start:
{
lean_object* v___x_1230_; uint8_t v___x_1231_; 
v___x_1230_ = lean_array_get_size(v_as_1228_);
v___x_1231_ = lean_nat_dec_lt(v_j_1229_, v___x_1230_);
if (v___x_1231_ == 0)
{
lean_object* v___x_1232_; 
lean_dec(v_j_1229_);
v___x_1232_ = lean_box(0);
return v___x_1232_;
}
else
{
lean_object* v___x_1233_; lean_object* v_decl_1234_; lean_object* v___x_1235_; uint8_t v___x_1236_; 
v___x_1233_ = lean_array_fget_borrowed(v_as_1228_, v_j_1229_);
v_decl_1234_ = lean_ctor_get(v___x_1233_, 0);
v___x_1235_ = l_Lean_LocalDecl_fvarId(v_decl_1234_);
v___x_1236_ = l_Lean_instBEqFVarId_beq(v___x_1235_, v_fvarId_1227_);
lean_dec(v___x_1235_);
if (v___x_1236_ == 0)
{
lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1237_ = lean_unsigned_to_nat(1u);
v___x_1238_ = lean_nat_add(v_j_1229_, v___x_1237_);
lean_dec(v_j_1229_);
v_j_1229_ = v___x_1238_;
goto _start;
}
else
{
lean_object* v___x_1240_; 
v___x_1240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1240_, 0, v_j_1229_);
return v___x_1240_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0___boxed(lean_object* v_fvarId_1241_, lean_object* v_as_1242_, lean_object* v_j_1243_){
_start:
{
lean_object* v_res_1244_; 
v_res_1244_ = l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(v_fvarId_1241_, v_as_1242_, v_j_1243_);
lean_dec_ref(v_as_1242_);
lean_dec(v_fvarId_1241_);
return v_res_1244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___redArg(lean_object* v_fvarId_1245_, lean_object* v_k_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_){
_start:
{
lean_object* v___x_1255_; lean_object* v_lctx_1256_; uint8_t v___x_1257_; 
v___x_1255_ = lean_st_ref_get(v_a_1249_);
v_lctx_1256_ = lean_ctor_get(v_a_1250_, 2);
v___x_1257_ = l_Lean_LocalContext_contains(v_lctx_1256_, v_fvarId_1245_);
if (v___x_1257_ == 0)
{
lean_object* v_decls_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; 
v_decls_1258_ = lean_ctor_get(v___x_1255_, 1);
lean_inc_ref(v_decls_1258_);
lean_dec(v___x_1255_);
v___x_1259_ = lean_unsigned_to_nat(0u);
v___x_1260_ = l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(v_fvarId_1245_, v_decls_1258_, v___x_1259_);
if (lean_obj_tag(v___x_1260_) == 1)
{
lean_object* v_val_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; 
v_val_1261_ = lean_ctor_get(v___x_1260_, 0);
lean_inc(v_val_1261_);
lean_dec_ref_known(v___x_1260_, 1);
v___x_1262_ = lean_unsigned_to_nat(1u);
v___x_1263_ = lean_nat_add(v_val_1261_, v___x_1262_);
lean_dec(v_val_1261_);
v___x_1264_ = l_Array_toSubarray___redArg(v_decls_1258_, v___x_1259_, v___x_1263_);
v___x_1265_ = l_Subarray_copy___redArg(v___x_1264_);
v___x_1266_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v___x_1265_, v_k_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_);
lean_dec_ref(v___x_1265_);
return v___x_1266_;
}
else
{
lean_object* v___x_1267_; 
lean_dec(v___x_1260_);
lean_dec_ref(v_decls_1258_);
lean_inc(v_a_1253_);
lean_inc_ref(v_a_1252_);
lean_inc(v_a_1251_);
lean_inc_ref(v_a_1250_);
lean_inc(v_a_1249_);
lean_inc(v_a_1248_);
lean_inc_ref(v_a_1247_);
v___x_1267_ = lean_apply_8(v_k_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, lean_box(0));
return v___x_1267_;
}
}
else
{
lean_object* v___x_1268_; 
lean_dec(v___x_1255_);
lean_inc(v_a_1253_);
lean_inc_ref(v_a_1252_);
lean_inc(v_a_1251_);
lean_inc_ref(v_a_1250_);
lean_inc(v_a_1249_);
lean_inc(v_a_1248_);
lean_inc_ref(v_a_1247_);
v___x_1268_ = lean_apply_8(v_k_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, lean_box(0));
return v___x_1268_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___redArg___boxed(lean_object* v_fvarId_1269_, lean_object* v_k_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_){
_start:
{
lean_object* v_res_1279_; 
v_res_1279_ = l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v_fvarId_1269_, v_k_1270_, v_a_1271_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_, v_a_1276_, v_a_1277_);
lean_dec(v_a_1277_);
lean_dec_ref(v_a_1276_);
lean_dec(v_a_1275_);
lean_dec_ref(v_a_1274_);
lean_dec(v_a_1273_);
lean_dec(v_a_1272_);
lean_dec_ref(v_a_1271_);
lean_dec(v_fvarId_1269_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext(lean_object* v_00_u03b1_1280_, lean_object* v_fvarId_1281_, lean_object* v_k_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v_fvarId_1281_, v_k_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_);
return v___x_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___boxed(lean_object* v_00_u03b1_1292_, lean_object* v_fvarId_1293_, lean_object* v_k_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_){
_start:
{
lean_object* v_res_1303_; 
v_res_1303_ = l_Lean_Meta_ExtractLets_withDeclInContext(v_00_u03b1_1292_, v_fvarId_1293_, v_k_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_);
lean_dec(v_a_1301_);
lean_dec_ref(v_a_1300_);
lean_dec(v_a_1299_);
lean_dec_ref(v_a_1298_);
lean_dec(v_a_1297_);
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
lean_dec(v_fvarId_1293_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2(lean_object* v_00_u03b1_1304_, lean_object* v_decls_1305_, lean_object* v_x_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
lean_object* v___x_1315_; 
v___x_1315_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v_decls_1305_, v_x_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_);
return v___x_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1316_, lean_object* v_decls_1317_, lean_object* v_x_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2(v_00_u03b1_1316_, v_decls_1317_, v_x_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec(v___y_1320_);
lean_dec_ref(v___y_1319_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1(lean_object* v_00_u03b1_1328_, lean_object* v_decls_1329_, lean_object* v_k_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_){
_start:
{
lean_object* v___x_1339_; 
v___x_1339_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v_decls_1329_, v_k_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_);
return v___x_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___boxed(lean_object* v_00_u03b1_1340_, lean_object* v_decls_1341_, lean_object* v_k_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_){
_start:
{
lean_object* v_res_1351_; 
v_res_1351_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1(v_00_u03b1_1340_, v_decls_1341_, v_k_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_);
lean_dec(v___y_1349_);
lean_dec_ref(v___y_1348_);
lean_dec(v___y_1347_);
lean_dec_ref(v___y_1346_);
lean_dec(v___y_1345_);
lean_dec(v___y_1344_);
lean_dec_ref(v___y_1343_);
lean_dec_ref(v_decls_1341_);
return v_res_1351_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(lean_object* v_e_1352_, lean_object* v___y_1353_){
_start:
{
uint8_t v___x_1355_; 
v___x_1355_ = l_Lean_Expr_hasMVar(v_e_1352_);
if (v___x_1355_ == 0)
{
lean_object* v___x_1356_; 
v___x_1356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1356_, 0, v_e_1352_);
return v___x_1356_;
}
else
{
lean_object* v___x_1357_; lean_object* v_mctx_1358_; lean_object* v___x_1359_; lean_object* v_fst_1360_; lean_object* v_snd_1361_; lean_object* v___x_1362_; lean_object* v_cache_1363_; lean_object* v_zetaDeltaFVarIds_1364_; lean_object* v_postponed_1365_; lean_object* v_diag_1366_; lean_object* v___x_1368_; uint8_t v_isShared_1369_; uint8_t v_isSharedCheck_1375_; 
v___x_1357_ = lean_st_ref_get(v___y_1353_);
v_mctx_1358_ = lean_ctor_get(v___x_1357_, 0);
lean_inc_ref(v_mctx_1358_);
lean_dec(v___x_1357_);
v___x_1359_ = l_Lean_instantiateMVarsCore(v_mctx_1358_, v_e_1352_);
v_fst_1360_ = lean_ctor_get(v___x_1359_, 0);
lean_inc(v_fst_1360_);
v_snd_1361_ = lean_ctor_get(v___x_1359_, 1);
lean_inc(v_snd_1361_);
lean_dec_ref(v___x_1359_);
v___x_1362_ = lean_st_ref_take(v___y_1353_);
v_cache_1363_ = lean_ctor_get(v___x_1362_, 1);
v_zetaDeltaFVarIds_1364_ = lean_ctor_get(v___x_1362_, 2);
v_postponed_1365_ = lean_ctor_get(v___x_1362_, 3);
v_diag_1366_ = lean_ctor_get(v___x_1362_, 4);
v_isSharedCheck_1375_ = !lean_is_exclusive(v___x_1362_);
if (v_isSharedCheck_1375_ == 0)
{
lean_object* v_unused_1376_; 
v_unused_1376_ = lean_ctor_get(v___x_1362_, 0);
lean_dec(v_unused_1376_);
v___x_1368_ = v___x_1362_;
v_isShared_1369_ = v_isSharedCheck_1375_;
goto v_resetjp_1367_;
}
else
{
lean_inc(v_diag_1366_);
lean_inc(v_postponed_1365_);
lean_inc(v_zetaDeltaFVarIds_1364_);
lean_inc(v_cache_1363_);
lean_dec(v___x_1362_);
v___x_1368_ = lean_box(0);
v_isShared_1369_ = v_isSharedCheck_1375_;
goto v_resetjp_1367_;
}
v_resetjp_1367_:
{
lean_object* v___x_1371_; 
if (v_isShared_1369_ == 0)
{
lean_ctor_set(v___x_1368_, 0, v_snd_1361_);
v___x_1371_ = v___x_1368_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v_snd_1361_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v_cache_1363_);
lean_ctor_set(v_reuseFailAlloc_1374_, 2, v_zetaDeltaFVarIds_1364_);
lean_ctor_set(v_reuseFailAlloc_1374_, 3, v_postponed_1365_);
lean_ctor_set(v_reuseFailAlloc_1374_, 4, v_diag_1366_);
v___x_1371_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1372_ = lean_st_ref_put(v___y_1353_, v___x_1371_);
v___x_1373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1373_, 0, v_fst_1360_);
return v___x_1373_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg___boxed(lean_object* v_e_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_){
_start:
{
lean_object* v_res_1380_; 
v_res_1380_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_1377_, v___y_1378_);
lean_dec(v___y_1378_);
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0(lean_object* v_e_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_){
_start:
{
lean_object* v___x_1390_; 
v___x_1390_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_1381_, v___y_1386_);
return v___x_1390_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___boxed(lean_object* v_e_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_){
_start:
{
lean_object* v_res_1400_; 
v_res_1400_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0(v_e_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_);
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
lean_dec(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec(v___y_1394_);
lean_dec(v___y_1393_);
lean_dec_ref(v___y_1392_);
return v_res_1400_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(lean_object* v_as_1401_, size_t v_i_1402_, size_t v_stop_1403_, lean_object* v_b_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_){
_start:
{
lean_object* v_a_1414_; uint8_t v___x_1420_; 
v___x_1420_ = lean_usize_dec_eq(v_i_1402_, v_stop_1403_);
if (v___x_1420_ == 0)
{
lean_object* v___x_1421_; 
v___x_1421_ = lean_array_uget_borrowed(v_as_1401_, v_i_1402_);
if (lean_obj_tag(v___x_1421_) == 0)
{
lean_object* v___x_1422_; 
v___x_1422_ = lean_box(0);
v_a_1414_ = v___x_1422_;
goto v___jp_1413_;
}
else
{
lean_object* v_val_1423_; uint8_t v___x_1424_; 
v_val_1423_ = lean_ctor_get(v___x_1421_, 0);
v___x_1424_ = l_Lean_LocalDecl_isLet(v_val_1423_, v___x_1420_);
if (v___x_1424_ == 0)
{
goto v___jp_1418_;
}
else
{
uint8_t v___x_1425_; 
v___x_1425_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1423_);
if (v___x_1425_ == 0)
{
lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1426_ = l_Lean_LocalDecl_value(v_val_1423_, v___x_1420_);
v___x_1427_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v___x_1426_, v___y_1409_);
if (lean_obj_tag(v___x_1427_) == 0)
{
lean_object* v_a_1428_; lean_object* v___x_1429_; lean_object* v_givenNames_1430_; lean_object* v_decls_1431_; lean_object* v_valueMap_1432_; lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1443_; 
v_a_1428_ = lean_ctor_get(v___x_1427_, 0);
lean_inc(v_a_1428_);
lean_dec_ref_known(v___x_1427_, 1);
v___x_1429_ = lean_st_ref_take(v___y_1407_);
v_givenNames_1430_ = lean_ctor_get(v___x_1429_, 0);
v_decls_1431_ = lean_ctor_get(v___x_1429_, 1);
v_valueMap_1432_ = lean_ctor_get(v___x_1429_, 2);
v_isSharedCheck_1443_ = !lean_is_exclusive(v___x_1429_);
if (v_isSharedCheck_1443_ == 0)
{
v___x_1434_ = v___x_1429_;
v_isShared_1435_ = v_isSharedCheck_1443_;
goto v_resetjp_1433_;
}
else
{
lean_inc(v_valueMap_1432_);
lean_inc(v_decls_1431_);
lean_inc(v_givenNames_1430_);
lean_dec(v___x_1429_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1443_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1440_; 
v___x_1436_ = lean_box(0);
v___x_1437_ = l_Lean_LocalDecl_fvarId(v_val_1423_);
v___x_1438_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_1432_, v_a_1428_, v___x_1437_);
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 2, v___x_1438_);
v___x_1440_ = v___x_1434_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v_givenNames_1430_);
lean_ctor_set(v_reuseFailAlloc_1442_, 1, v_decls_1431_);
lean_ctor_set(v_reuseFailAlloc_1442_, 2, v___x_1438_);
v___x_1440_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
lean_object* v___x_1441_; 
v___x_1441_ = lean_st_ref_put(v___y_1407_, v___x_1440_);
v_a_1414_ = v___x_1436_;
goto v___jp_1413_;
}
}
}
else
{
lean_object* v_a_1444_; lean_object* v___x_1446_; uint8_t v_isShared_1447_; uint8_t v_isSharedCheck_1451_; 
v_a_1444_ = lean_ctor_get(v___x_1427_, 0);
v_isSharedCheck_1451_ = !lean_is_exclusive(v___x_1427_);
if (v_isSharedCheck_1451_ == 0)
{
v___x_1446_ = v___x_1427_;
v_isShared_1447_ = v_isSharedCheck_1451_;
goto v_resetjp_1445_;
}
else
{
lean_inc(v_a_1444_);
lean_dec(v___x_1427_);
v___x_1446_ = lean_box(0);
v_isShared_1447_ = v_isSharedCheck_1451_;
goto v_resetjp_1445_;
}
v_resetjp_1445_:
{
lean_object* v___x_1449_; 
if (v_isShared_1447_ == 0)
{
v___x_1449_ = v___x_1446_;
goto v_reusejp_1448_;
}
else
{
lean_object* v_reuseFailAlloc_1450_; 
v_reuseFailAlloc_1450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1450_, 0, v_a_1444_);
v___x_1449_ = v_reuseFailAlloc_1450_;
goto v_reusejp_1448_;
}
v_reusejp_1448_:
{
return v___x_1449_;
}
}
}
}
else
{
goto v___jp_1418_;
}
}
}
}
else
{
lean_object* v___x_1452_; 
v___x_1452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1452_, 0, v_b_1404_);
return v___x_1452_;
}
v___jp_1413_:
{
size_t v___x_1415_; size_t v___x_1416_; 
v___x_1415_ = ((size_t)1ULL);
v___x_1416_ = lean_usize_add(v_i_1402_, v___x_1415_);
v_i_1402_ = v___x_1416_;
v_b_1404_ = v_a_1414_;
goto _start;
}
v___jp_1418_:
{
lean_object* v___x_1419_; 
v___x_1419_ = lean_box(0);
v_a_1414_ = v___x_1419_;
goto v___jp_1413_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6___boxed(lean_object* v_as_1453_, lean_object* v_i_1454_, lean_object* v_stop_1455_, lean_object* v_b_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_){
_start:
{
size_t v_i_boxed_1465_; size_t v_stop_boxed_1466_; lean_object* v_res_1467_; 
v_i_boxed_1465_ = lean_unbox_usize(v_i_1454_);
lean_dec(v_i_1454_);
v_stop_boxed_1466_ = lean_unbox_usize(v_stop_1455_);
lean_dec(v_stop_1455_);
v_res_1467_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(v_as_1453_, v_i_boxed_1465_, v_stop_boxed_1466_, v_b_1456_, v___y_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_);
lean_dec(v___y_1463_);
lean_dec_ref(v___y_1462_);
lean_dec(v___y_1461_);
lean_dec_ref(v___y_1460_);
lean_dec(v___y_1459_);
lean_dec(v___y_1458_);
lean_dec_ref(v___y_1457_);
lean_dec_ref(v_as_1453_);
return v_res_1467_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(lean_object* v_as_1468_, size_t v_i_1469_, size_t v_stop_1470_, lean_object* v_b_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_){
_start:
{
lean_object* v_a_1481_; uint8_t v___x_1487_; 
v___x_1487_ = lean_usize_dec_eq(v_i_1469_, v_stop_1470_);
if (v___x_1487_ == 0)
{
lean_object* v___x_1488_; 
v___x_1488_ = lean_array_uget_borrowed(v_as_1468_, v_i_1469_);
if (lean_obj_tag(v___x_1488_) == 0)
{
lean_object* v___x_1489_; 
v___x_1489_ = lean_box(0);
v_a_1481_ = v___x_1489_;
goto v___jp_1480_;
}
else
{
lean_object* v_val_1490_; uint8_t v___x_1491_; 
v_val_1490_ = lean_ctor_get(v___x_1488_, 0);
v___x_1491_ = l_Lean_LocalDecl_isLet(v_val_1490_, v___x_1487_);
if (v___x_1491_ == 0)
{
goto v___jp_1485_;
}
else
{
uint8_t v___x_1492_; 
v___x_1492_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1490_);
if (v___x_1492_ == 0)
{
lean_object* v___x_1493_; lean_object* v___x_1494_; 
v___x_1493_ = l_Lean_LocalDecl_value(v_val_1490_, v___x_1487_);
v___x_1494_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v___x_1493_, v___y_1476_);
if (lean_obj_tag(v___x_1494_) == 0)
{
lean_object* v_a_1495_; lean_object* v___x_1496_; lean_object* v_givenNames_1497_; lean_object* v_decls_1498_; lean_object* v_valueMap_1499_; lean_object* v___x_1501_; uint8_t v_isShared_1502_; uint8_t v_isSharedCheck_1510_; 
v_a_1495_ = lean_ctor_get(v___x_1494_, 0);
lean_inc(v_a_1495_);
lean_dec_ref_known(v___x_1494_, 1);
v___x_1496_ = lean_st_ref_take(v___y_1474_);
v_givenNames_1497_ = lean_ctor_get(v___x_1496_, 0);
v_decls_1498_ = lean_ctor_get(v___x_1496_, 1);
v_valueMap_1499_ = lean_ctor_get(v___x_1496_, 2);
v_isSharedCheck_1510_ = !lean_is_exclusive(v___x_1496_);
if (v_isSharedCheck_1510_ == 0)
{
v___x_1501_ = v___x_1496_;
v_isShared_1502_ = v_isSharedCheck_1510_;
goto v_resetjp_1500_;
}
else
{
lean_inc(v_valueMap_1499_);
lean_inc(v_decls_1498_);
lean_inc(v_givenNames_1497_);
lean_dec(v___x_1496_);
v___x_1501_ = lean_box(0);
v_isShared_1502_ = v_isSharedCheck_1510_;
goto v_resetjp_1500_;
}
v_resetjp_1500_:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1507_; 
v___x_1503_ = lean_box(0);
v___x_1504_ = l_Lean_LocalDecl_fvarId(v_val_1490_);
v___x_1505_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_1499_, v_a_1495_, v___x_1504_);
if (v_isShared_1502_ == 0)
{
lean_ctor_set(v___x_1501_, 2, v___x_1505_);
v___x_1507_ = v___x_1501_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v_givenNames_1497_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v_decls_1498_);
lean_ctor_set(v_reuseFailAlloc_1509_, 2, v___x_1505_);
v___x_1507_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
lean_object* v___x_1508_; 
v___x_1508_ = lean_st_ref_put(v___y_1474_, v___x_1507_);
v_a_1481_ = v___x_1503_;
goto v___jp_1480_;
}
}
}
else
{
lean_object* v_a_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1518_; 
v_a_1511_ = lean_ctor_get(v___x_1494_, 0);
v_isSharedCheck_1518_ = !lean_is_exclusive(v___x_1494_);
if (v_isSharedCheck_1518_ == 0)
{
v___x_1513_ = v___x_1494_;
v_isShared_1514_ = v_isSharedCheck_1518_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_a_1511_);
lean_dec(v___x_1494_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1518_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___x_1516_; 
if (v_isShared_1514_ == 0)
{
v___x_1516_ = v___x_1513_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v_a_1511_);
v___x_1516_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
return v___x_1516_;
}
}
}
}
else
{
goto v___jp_1485_;
}
}
}
}
else
{
lean_object* v___x_1519_; 
v___x_1519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1519_, 0, v_b_1471_);
return v___x_1519_;
}
v___jp_1480_:
{
size_t v___x_1482_; size_t v___x_1483_; lean_object* v___x_1484_; 
v___x_1482_ = ((size_t)1ULL);
v___x_1483_ = lean_usize_add(v_i_1469_, v___x_1482_);
v___x_1484_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(v_as_1468_, v___x_1483_, v_stop_1470_, v_a_1481_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
return v___x_1484_;
}
v___jp_1485_:
{
lean_object* v___x_1486_; 
v___x_1486_ = lean_box(0);
v_a_1481_ = v___x_1486_;
goto v___jp_1480_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3___boxed(lean_object* v_as_1520_, lean_object* v_i_1521_, lean_object* v_stop_1522_, lean_object* v_b_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_){
_start:
{
size_t v_i_boxed_1532_; size_t v_stop_boxed_1533_; lean_object* v_res_1534_; 
v_i_boxed_1532_ = lean_unbox_usize(v_i_1521_);
lean_dec(v_i_1521_);
v_stop_boxed_1533_ = lean_unbox_usize(v_stop_1522_);
lean_dec(v_stop_1522_);
v_res_1534_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_as_1520_, v_i_boxed_1532_, v_stop_boxed_1533_, v_b_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_);
lean_dec(v___y_1530_);
lean_dec_ref(v___y_1529_);
lean_dec(v___y_1528_);
lean_dec_ref(v___y_1527_);
lean_dec(v___y_1526_);
lean_dec(v___y_1525_);
lean_dec_ref(v___y_1524_);
lean_dec_ref(v_as_1520_);
return v_res_1534_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(lean_object* v_x_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_){
_start:
{
if (lean_obj_tag(v_x_1535_) == 0)
{
lean_object* v_cs_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1558_; 
v_cs_1544_ = lean_ctor_get(v_x_1535_, 0);
v_isSharedCheck_1558_ = !lean_is_exclusive(v_x_1535_);
if (v_isSharedCheck_1558_ == 0)
{
v___x_1546_ = v_x_1535_;
v_isShared_1547_ = v_isSharedCheck_1558_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_cs_1544_);
lean_dec(v_x_1535_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1558_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; uint8_t v___x_1551_; 
v___x_1548_ = lean_unsigned_to_nat(0u);
v___x_1549_ = lean_array_get_size(v_cs_1544_);
v___x_1550_ = lean_box(0);
v___x_1551_ = lean_nat_dec_lt(v___x_1548_, v___x_1549_);
if (v___x_1551_ == 0)
{
lean_object* v___x_1553_; 
lean_dec_ref(v_cs_1544_);
if (v_isShared_1547_ == 0)
{
lean_ctor_set(v___x_1546_, 0, v___x_1550_);
v___x_1553_ = v___x_1546_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v___x_1550_);
v___x_1553_ = v_reuseFailAlloc_1554_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
return v___x_1553_;
}
}
else
{
size_t v___x_1555_; size_t v___x_1556_; lean_object* v___x_1557_; 
lean_del_object(v___x_1546_);
v___x_1555_ = ((size_t)0ULL);
v___x_1556_ = lean_usize_of_nat(v___x_1549_);
v___x_1557_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_cs_1544_, v___x_1555_, v___x_1556_, v___x_1550_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_);
lean_dec_ref(v_cs_1544_);
return v___x_1557_;
}
}
}
else
{
lean_object* v_vs_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1573_; 
v_vs_1559_ = lean_ctor_get(v_x_1535_, 0);
v_isSharedCheck_1573_ = !lean_is_exclusive(v_x_1535_);
if (v_isSharedCheck_1573_ == 0)
{
v___x_1561_ = v_x_1535_;
v_isShared_1562_ = v_isSharedCheck_1573_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_vs_1559_);
lean_dec(v_x_1535_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1573_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; uint8_t v___x_1566_; 
v___x_1563_ = lean_unsigned_to_nat(0u);
v___x_1564_ = lean_array_get_size(v_vs_1559_);
v___x_1565_ = lean_box(0);
v___x_1566_ = lean_nat_dec_lt(v___x_1563_, v___x_1564_);
if (v___x_1566_ == 0)
{
lean_object* v___x_1568_; 
lean_dec_ref(v_vs_1559_);
if (v_isShared_1562_ == 0)
{
lean_ctor_set_tag(v___x_1561_, 0);
lean_ctor_set(v___x_1561_, 0, v___x_1565_);
v___x_1568_ = v___x_1561_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1569_; 
v_reuseFailAlloc_1569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1569_, 0, v___x_1565_);
v___x_1568_ = v_reuseFailAlloc_1569_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
return v___x_1568_;
}
}
else
{
size_t v___x_1570_; size_t v___x_1571_; lean_object* v___x_1572_; 
lean_del_object(v___x_1561_);
v___x_1570_ = ((size_t)0ULL);
v___x_1571_ = lean_usize_of_nat(v___x_1564_);
v___x_1572_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_vs_1559_, v___x_1570_, v___x_1571_, v___x_1565_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_);
lean_dec_ref(v_vs_1559_);
return v___x_1572_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(lean_object* v_as_1574_, size_t v_i_1575_, size_t v_stop_1576_, lean_object* v_b_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_){
_start:
{
uint8_t v___x_1586_; 
v___x_1586_ = lean_usize_dec_eq(v_i_1575_, v_stop_1576_);
if (v___x_1586_ == 0)
{
lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1587_ = lean_array_uget_borrowed(v_as_1574_, v_i_1575_);
lean_inc(v___x_1587_);
v___x_1588_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v___x_1587_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
if (lean_obj_tag(v___x_1588_) == 0)
{
lean_object* v_a_1589_; size_t v___x_1590_; size_t v___x_1591_; 
v_a_1589_ = lean_ctor_get(v___x_1588_, 0);
lean_inc(v_a_1589_);
lean_dec_ref_known(v___x_1588_, 1);
v___x_1590_ = ((size_t)1ULL);
v___x_1591_ = lean_usize_add(v_i_1575_, v___x_1590_);
v_i_1575_ = v___x_1591_;
v_b_1577_ = v_a_1589_;
goto _start;
}
else
{
return v___x_1588_;
}
}
else
{
lean_object* v___x_1593_; 
v___x_1593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1593_, 0, v_b_1577_);
return v___x_1593_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_as_1594_, lean_object* v_i_1595_, lean_object* v_stop_1596_, lean_object* v_b_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_){
_start:
{
size_t v_i_boxed_1606_; size_t v_stop_boxed_1607_; lean_object* v_res_1608_; 
v_i_boxed_1606_ = lean_unbox_usize(v_i_1595_);
lean_dec(v_i_1595_);
v_stop_boxed_1607_ = lean_unbox_usize(v_stop_1596_);
lean_dec(v_stop_1596_);
v_res_1608_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_as_1594_, v_i_boxed_1606_, v_stop_boxed_1607_, v_b_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_);
lean_dec(v___y_1604_);
lean_dec_ref(v___y_1603_);
lean_dec(v___y_1602_);
lean_dec_ref(v___y_1601_);
lean_dec(v___y_1600_);
lean_dec(v___y_1599_);
lean_dec_ref(v___y_1598_);
lean_dec_ref(v_as_1594_);
return v_res_1608_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3___boxed(lean_object* v_x_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_){
_start:
{
lean_object* v_res_1618_; 
v_res_1618_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v_x_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_);
lean_dec(v___y_1616_);
lean_dec_ref(v___y_1615_);
lean_dec(v___y_1614_);
lean_dec_ref(v___y_1613_);
lean_dec(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
return v_res_1618_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(lean_object* v_t_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_){
_start:
{
lean_object* v_root_1628_; lean_object* v_tail_1629_; lean_object* v___x_1630_; 
v_root_1628_ = lean_ctor_get(v_t_1619_, 0);
lean_inc_ref(v_root_1628_);
v_tail_1629_ = lean_ctor_get(v_t_1619_, 1);
lean_inc_ref(v_tail_1629_);
lean_dec_ref(v_t_1619_);
v___x_1630_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v_root_1628_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_);
if (lean_obj_tag(v___x_1630_) == 0)
{
lean_object* v___x_1632_; uint8_t v_isShared_1633_; uint8_t v_isSharedCheck_1644_; 
v_isSharedCheck_1644_ = !lean_is_exclusive(v___x_1630_);
if (v_isSharedCheck_1644_ == 0)
{
lean_object* v_unused_1645_; 
v_unused_1645_ = lean_ctor_get(v___x_1630_, 0);
lean_dec(v_unused_1645_);
v___x_1632_ = v___x_1630_;
v_isShared_1633_ = v_isSharedCheck_1644_;
goto v_resetjp_1631_;
}
else
{
lean_dec(v___x_1630_);
v___x_1632_ = lean_box(0);
v_isShared_1633_ = v_isSharedCheck_1644_;
goto v_resetjp_1631_;
}
v_resetjp_1631_:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; uint8_t v___x_1637_; 
v___x_1634_ = lean_unsigned_to_nat(0u);
v___x_1635_ = lean_array_get_size(v_tail_1629_);
v___x_1636_ = lean_box(0);
v___x_1637_ = lean_nat_dec_lt(v___x_1634_, v___x_1635_);
if (v___x_1637_ == 0)
{
lean_object* v___x_1639_; 
lean_dec_ref(v_tail_1629_);
if (v_isShared_1633_ == 0)
{
lean_ctor_set(v___x_1632_, 0, v___x_1636_);
v___x_1639_ = v___x_1632_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1636_);
v___x_1639_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
return v___x_1639_;
}
}
else
{
size_t v___x_1641_; size_t v___x_1642_; lean_object* v___x_1643_; 
lean_del_object(v___x_1632_);
v___x_1641_ = ((size_t)0ULL);
v___x_1642_ = lean_usize_of_nat(v___x_1635_);
v___x_1643_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1629_, v___x_1641_, v___x_1642_, v___x_1636_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_);
lean_dec_ref(v_tail_1629_);
return v___x_1643_;
}
}
}
else
{
lean_dec_ref(v_tail_1629_);
return v___x_1630_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4___boxed(lean_object* v_t_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_){
_start:
{
lean_object* v_res_1655_; 
v_res_1655_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(v_t_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_);
lean_dec(v___y_1653_);
lean_dec_ref(v___y_1652_);
lean_dec(v___y_1651_);
lean_dec_ref(v___y_1650_);
lean_dec(v___y_1649_);
lean_dec(v___y_1648_);
lean_dec_ref(v___y_1647_);
return v_res_1655_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1656_; 
v___x_1656_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1656_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(lean_object* v_x_1657_, size_t v_x_1658_, size_t v_x_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
if (lean_obj_tag(v_x_1657_) == 0)
{
lean_object* v_cs_1668_; lean_object* v___x_1669_; size_t v___x_1670_; lean_object* v_j_1671_; lean_object* v___x_1672_; size_t v___x_1673_; size_t v___x_1674_; size_t v___x_1675_; size_t v___x_1676_; size_t v___x_1677_; size_t v___x_1678_; lean_object* v___x_1679_; 
v_cs_1668_ = lean_ctor_get(v_x_1657_, 0);
lean_inc_ref(v_cs_1668_);
lean_dec_ref_known(v_x_1657_, 1);
v___x_1669_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0);
v___x_1670_ = lean_usize_shift_right(v_x_1658_, v_x_1659_);
v_j_1671_ = lean_usize_to_nat(v___x_1670_);
v___x_1672_ = lean_array_get_borrowed(v___x_1669_, v_cs_1668_, v_j_1671_);
v___x_1673_ = ((size_t)1ULL);
v___x_1674_ = lean_usize_shift_left(v___x_1673_, v_x_1659_);
v___x_1675_ = lean_usize_sub(v___x_1674_, v___x_1673_);
v___x_1676_ = lean_usize_land(v_x_1658_, v___x_1675_);
v___x_1677_ = ((size_t)5ULL);
v___x_1678_ = lean_usize_sub(v_x_1659_, v___x_1677_);
lean_inc(v___x_1672_);
v___x_1679_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v___x_1672_, v___x_1676_, v___x_1678_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_);
if (lean_obj_tag(v___x_1679_) == 0)
{
lean_object* v___x_1681_; uint8_t v_isShared_1682_; uint8_t v_isSharedCheck_1694_; 
v_isSharedCheck_1694_ = !lean_is_exclusive(v___x_1679_);
if (v_isSharedCheck_1694_ == 0)
{
lean_object* v_unused_1695_; 
v_unused_1695_ = lean_ctor_get(v___x_1679_, 0);
lean_dec(v_unused_1695_);
v___x_1681_ = v___x_1679_;
v_isShared_1682_ = v_isSharedCheck_1694_;
goto v_resetjp_1680_;
}
else
{
lean_dec(v___x_1679_);
v___x_1681_ = lean_box(0);
v_isShared_1682_ = v_isSharedCheck_1694_;
goto v_resetjp_1680_;
}
v_resetjp_1680_:
{
lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; uint8_t v___x_1687_; 
v___x_1683_ = lean_unsigned_to_nat(1u);
v___x_1684_ = lean_nat_add(v_j_1671_, v___x_1683_);
lean_dec(v_j_1671_);
v___x_1685_ = lean_array_get_size(v_cs_1668_);
v___x_1686_ = lean_box(0);
v___x_1687_ = lean_nat_dec_lt(v___x_1684_, v___x_1685_);
if (v___x_1687_ == 0)
{
lean_object* v___x_1689_; 
lean_dec(v___x_1684_);
lean_dec_ref(v_cs_1668_);
if (v_isShared_1682_ == 0)
{
lean_ctor_set(v___x_1681_, 0, v___x_1686_);
v___x_1689_ = v___x_1681_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v___x_1686_);
v___x_1689_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
return v___x_1689_;
}
}
else
{
size_t v___x_1691_; size_t v___x_1692_; lean_object* v___x_1693_; 
lean_del_object(v___x_1681_);
v___x_1691_ = lean_usize_of_nat(v___x_1684_);
lean_dec(v___x_1684_);
v___x_1692_ = lean_usize_of_nat(v___x_1685_);
v___x_1693_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_cs_1668_, v___x_1691_, v___x_1692_, v___x_1686_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_);
lean_dec_ref(v_cs_1668_);
return v___x_1693_;
}
}
}
else
{
lean_dec(v_j_1671_);
lean_dec_ref(v_cs_1668_);
return v___x_1679_;
}
}
else
{
lean_object* v_vs_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1710_; 
v_vs_1696_ = lean_ctor_get(v_x_1657_, 0);
v_isSharedCheck_1710_ = !lean_is_exclusive(v_x_1657_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1698_ = v_x_1657_;
v_isShared_1699_ = v_isSharedCheck_1710_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_vs_1696_);
lean_dec(v_x_1657_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1710_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; uint8_t v___x_1703_; 
v___x_1700_ = lean_usize_to_nat(v_x_1658_);
v___x_1701_ = lean_array_get_size(v_vs_1696_);
v___x_1702_ = lean_box(0);
v___x_1703_ = lean_nat_dec_lt(v___x_1700_, v___x_1701_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1705_; 
lean_dec(v___x_1700_);
lean_dec_ref(v_vs_1696_);
if (v_isShared_1699_ == 0)
{
lean_ctor_set_tag(v___x_1698_, 0);
lean_ctor_set(v___x_1698_, 0, v___x_1702_);
v___x_1705_ = v___x_1698_;
goto v_reusejp_1704_;
}
else
{
lean_object* v_reuseFailAlloc_1706_; 
v_reuseFailAlloc_1706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1706_, 0, v___x_1702_);
v___x_1705_ = v_reuseFailAlloc_1706_;
goto v_reusejp_1704_;
}
v_reusejp_1704_:
{
return v___x_1705_;
}
}
else
{
size_t v___x_1707_; size_t v___x_1708_; lean_object* v___x_1709_; 
lean_del_object(v___x_1698_);
v___x_1707_ = lean_usize_of_nat(v___x_1700_);
lean_dec(v___x_1700_);
v___x_1708_ = lean_usize_of_nat(v___x_1701_);
v___x_1709_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_vs_1696_, v___x_1707_, v___x_1708_, v___x_1702_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_);
lean_dec_ref(v_vs_1696_);
return v___x_1709_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___boxed(lean_object* v_x_1711_, lean_object* v_x_1712_, lean_object* v_x_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_){
_start:
{
size_t v_x_9267__boxed_1722_; size_t v_x_9268__boxed_1723_; lean_object* v_res_1724_; 
v_x_9267__boxed_1722_ = lean_unbox_usize(v_x_1712_);
lean_dec(v_x_1712_);
v_x_9268__boxed_1723_ = lean_unbox_usize(v_x_1713_);
lean_dec(v_x_1713_);
v_res_1724_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v_x_1711_, v_x_9267__boxed_1722_, v_x_9268__boxed_1723_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
lean_dec(v___y_1720_);
lean_dec_ref(v___y_1719_);
lean_dec(v___y_1718_);
lean_dec_ref(v___y_1717_);
lean_dec(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
return v_res_1724_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(lean_object* v_t_1725_, lean_object* v_start_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_){
_start:
{
lean_object* v___x_1735_; uint8_t v___x_1736_; 
v___x_1735_ = lean_unsigned_to_nat(0u);
v___x_1736_ = lean_nat_dec_eq(v_start_1726_, v___x_1735_);
if (v___x_1736_ == 0)
{
lean_object* v_root_1737_; lean_object* v_tail_1738_; size_t v_shift_1739_; lean_object* v_tailOff_1740_; uint8_t v___x_1741_; 
v_root_1737_ = lean_ctor_get(v_t_1725_, 0);
lean_inc_ref(v_root_1737_);
v_tail_1738_ = lean_ctor_get(v_t_1725_, 1);
lean_inc_ref(v_tail_1738_);
v_shift_1739_ = lean_ctor_get_usize(v_t_1725_, 4);
v_tailOff_1740_ = lean_ctor_get(v_t_1725_, 3);
lean_inc(v_tailOff_1740_);
lean_dec_ref(v_t_1725_);
v___x_1741_ = lean_nat_dec_le(v_tailOff_1740_, v_start_1726_);
if (v___x_1741_ == 0)
{
size_t v___x_1742_; lean_object* v___x_1743_; 
lean_dec(v_tailOff_1740_);
v___x_1742_ = lean_usize_of_nat(v_start_1726_);
v___x_1743_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v_root_1737_, v___x_1742_, v_shift_1739_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_);
if (lean_obj_tag(v___x_1743_) == 0)
{
lean_object* v___x_1745_; uint8_t v_isShared_1746_; uint8_t v_isSharedCheck_1756_; 
v_isSharedCheck_1756_ = !lean_is_exclusive(v___x_1743_);
if (v_isSharedCheck_1756_ == 0)
{
lean_object* v_unused_1757_; 
v_unused_1757_ = lean_ctor_get(v___x_1743_, 0);
lean_dec(v_unused_1757_);
v___x_1745_ = v___x_1743_;
v_isShared_1746_ = v_isSharedCheck_1756_;
goto v_resetjp_1744_;
}
else
{
lean_dec(v___x_1743_);
v___x_1745_ = lean_box(0);
v_isShared_1746_ = v_isSharedCheck_1756_;
goto v_resetjp_1744_;
}
v_resetjp_1744_:
{
lean_object* v___x_1747_; lean_object* v___x_1748_; uint8_t v___x_1749_; 
v___x_1747_ = lean_array_get_size(v_tail_1738_);
v___x_1748_ = lean_box(0);
v___x_1749_ = lean_nat_dec_lt(v___x_1735_, v___x_1747_);
if (v___x_1749_ == 0)
{
lean_object* v___x_1751_; 
lean_dec_ref(v_tail_1738_);
if (v_isShared_1746_ == 0)
{
lean_ctor_set(v___x_1745_, 0, v___x_1748_);
v___x_1751_ = v___x_1745_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v___x_1748_);
v___x_1751_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
return v___x_1751_;
}
}
else
{
size_t v___x_1753_; size_t v___x_1754_; lean_object* v___x_1755_; 
lean_del_object(v___x_1745_);
v___x_1753_ = ((size_t)0ULL);
v___x_1754_ = lean_usize_of_nat(v___x_1747_);
v___x_1755_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1738_, v___x_1753_, v___x_1754_, v___x_1748_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_);
lean_dec_ref(v_tail_1738_);
return v___x_1755_;
}
}
}
else
{
lean_dec_ref(v_tail_1738_);
return v___x_1743_;
}
}
else
{
lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; uint8_t v___x_1761_; 
lean_dec_ref(v_root_1737_);
v___x_1758_ = lean_nat_sub(v_start_1726_, v_tailOff_1740_);
lean_dec(v_tailOff_1740_);
v___x_1759_ = lean_array_get_size(v_tail_1738_);
v___x_1760_ = lean_box(0);
v___x_1761_ = lean_nat_dec_lt(v___x_1758_, v___x_1759_);
if (v___x_1761_ == 0)
{
lean_object* v___x_1762_; 
lean_dec(v___x_1758_);
lean_dec_ref(v_tail_1738_);
v___x_1762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1760_);
return v___x_1762_;
}
else
{
size_t v___x_1763_; size_t v___x_1764_; lean_object* v___x_1765_; 
v___x_1763_ = lean_usize_of_nat(v___x_1758_);
lean_dec(v___x_1758_);
v___x_1764_ = lean_usize_of_nat(v___x_1759_);
v___x_1765_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1738_, v___x_1763_, v___x_1764_, v___x_1760_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_);
lean_dec_ref(v_tail_1738_);
return v___x_1765_;
}
}
}
else
{
lean_object* v___x_1766_; 
v___x_1766_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(v_t_1725_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_);
return v___x_1766_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1___boxed(lean_object* v_t_1767_, lean_object* v_start_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_){
_start:
{
lean_object* v_res_1777_; 
v_res_1777_ = l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(v_t_1767_, v_start_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_);
lean_dec(v___y_1775_);
lean_dec_ref(v___y_1774_);
lean_dec(v___y_1773_);
lean_dec_ref(v___y_1772_);
lean_dec(v___y_1771_);
lean_dec(v___y_1770_);
lean_dec_ref(v___y_1769_);
lean_dec(v_start_1768_);
return v_res_1777_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(lean_object* v_lctx_1778_, lean_object* v_start_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_){
_start:
{
lean_object* v_decls_1788_; lean_object* v___x_1789_; 
v_decls_1788_ = lean_ctor_get(v_lctx_1778_, 1);
lean_inc_ref(v_decls_1788_);
lean_dec_ref(v_lctx_1778_);
v___x_1789_ = l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(v_decls_1788_, v_start_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1___boxed(lean_object* v_lctx_1790_, lean_object* v_start_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_){
_start:
{
lean_object* v_res_1800_; 
v_res_1800_ = l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(v_lctx_1790_, v_start_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_);
lean_dec(v___y_1798_);
lean_dec_ref(v___y_1797_);
lean_dec(v___y_1796_);
lean_dec_ref(v___y_1795_);
lean_dec(v___y_1794_);
lean_dec(v___y_1793_);
lean_dec_ref(v___y_1792_);
lean_dec(v_start_1791_);
return v_res_1800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_initializeValueMap(lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_){
_start:
{
lean_object* v_lctx_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; 
v_lctx_1809_ = lean_ctor_get(v_a_1804_, 2);
v___x_1810_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_lctx_1809_);
v___x_1811_ = l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(v_lctx_1809_, v___x_1810_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_);
return v___x_1811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_initializeValueMap___boxed(lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_){
_start:
{
lean_object* v_res_1820_; 
v_res_1820_ = l_Lean_Meta_ExtractLets_initializeValueMap(v_a_1812_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_);
lean_dec(v_a_1818_);
lean_dec_ref(v_a_1817_);
lean_dec(v_a_1816_);
lean_dec_ref(v_a_1815_);
lean_dec(v_a_1814_);
lean_dec(v_a_1813_);
lean_dec_ref(v_a_1812_);
return v_res_1820_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_containsLet(lean_object* v_e_1822_){
_start:
{
lean_object* v___f_1823_; lean_object* v___x_1824_; 
v___f_1823_ = ((lean_object*)(l_Lean_Meta_ExtractLets_containsLet___closed__0));
v___x_1824_ = lean_find_expr(v___f_1823_, v_e_1822_);
if (lean_obj_tag(v___x_1824_) == 0)
{
uint8_t v___x_1825_; 
v___x_1825_ = 0;
return v___x_1825_;
}
else
{
uint8_t v___x_1826_; 
lean_dec_ref_known(v___x_1824_, 1);
v___x_1826_ = 1;
return v___x_1826_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_containsLet___boxed(lean_object* v_e_1827_){
_start:
{
uint8_t v_res_1828_; lean_object* v_r_1829_; 
v_res_1828_ = l_Lean_Meta_ExtractLets_containsLet(v_e_1827_);
lean_dec_ref(v_e_1827_);
v_r_1829_ = lean_box(v_res_1828_);
return v_r_1829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0(lean_object* v_k_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v_b_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_){
_start:
{
lean_object* v___x_1840_; 
lean_inc(v___y_1838_);
lean_inc_ref(v___y_1837_);
lean_inc(v___y_1836_);
lean_inc_ref(v___y_1835_);
lean_inc(v___y_1833_);
lean_inc(v___y_1832_);
lean_inc_ref(v___y_1831_);
v___x_1840_ = lean_apply_9(v_k_1830_, v_b_1834_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, lean_box(0));
return v___x_1840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed(lean_object* v_k_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v_b_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_){
_start:
{
lean_object* v_res_1851_; 
v_res_1851_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0(v_k_1841_, v___y_1842_, v___y_1843_, v___y_1844_, v_b_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_);
lean_dec(v___y_1849_);
lean_dec_ref(v___y_1848_);
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
lean_dec(v___y_1844_);
lean_dec(v___y_1843_);
lean_dec_ref(v___y_1842_);
return v_res_1851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(lean_object* v_name_1852_, uint8_t v_bi_1853_, lean_object* v_type_1854_, lean_object* v_k_1855_, uint8_t v_kind_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_){
_start:
{
lean_object* v___f_1865_; lean_object* v___x_1866_; 
lean_inc(v___y_1859_);
lean_inc(v___y_1858_);
lean_inc_ref(v___y_1857_);
v___f_1865_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1865_, 0, v_k_1855_);
lean_closure_set(v___f_1865_, 1, v___y_1857_);
lean_closure_set(v___f_1865_, 2, v___y_1858_);
lean_closure_set(v___f_1865_, 3, v___y_1859_);
v___x_1866_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1852_, v_bi_1853_, v_type_1854_, v___f_1865_, v_kind_1856_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_);
if (lean_obj_tag(v___x_1866_) == 0)
{
return v___x_1866_;
}
else
{
lean_object* v_a_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1874_; 
v_a_1867_ = lean_ctor_get(v___x_1866_, 0);
v_isSharedCheck_1874_ = !lean_is_exclusive(v___x_1866_);
if (v_isSharedCheck_1874_ == 0)
{
v___x_1869_ = v___x_1866_;
v_isShared_1870_ = v_isSharedCheck_1874_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_a_1867_);
lean_dec(v___x_1866_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1874_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1872_; 
if (v_isShared_1870_ == 0)
{
v___x_1872_ = v___x_1869_;
goto v_reusejp_1871_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v_a_1867_);
v___x_1872_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1871_;
}
v_reusejp_1871_:
{
return v___x_1872_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___boxed(lean_object* v_name_1875_, lean_object* v_bi_1876_, lean_object* v_type_1877_, lean_object* v_k_1878_, lean_object* v_kind_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_){
_start:
{
uint8_t v_bi_boxed_1888_; uint8_t v_kind_boxed_1889_; lean_object* v_res_1890_; 
v_bi_boxed_1888_ = lean_unbox(v_bi_1876_);
v_kind_boxed_1889_ = lean_unbox(v_kind_1879_);
v_res_1890_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_name_1875_, v_bi_boxed_1888_, v_type_1877_, v_k_1878_, v_kind_boxed_1889_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_);
lean_dec(v___y_1886_);
lean_dec_ref(v___y_1885_);
lean_dec(v___y_1884_);
lean_dec_ref(v___y_1883_);
lean_dec(v___y_1882_);
lean_dec(v___y_1881_);
lean_dec_ref(v___y_1880_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0(lean_object* v_00_u03b1_1891_, lean_object* v_name_1892_, uint8_t v_bi_1893_, lean_object* v_type_1894_, lean_object* v_k_1895_, uint8_t v_kind_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_){
_start:
{
lean_object* v___x_1905_; 
v___x_1905_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_name_1892_, v_bi_1893_, v_type_1894_, v_k_1895_, v_kind_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_);
return v___x_1905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___boxed(lean_object* v_00_u03b1_1906_, lean_object* v_name_1907_, lean_object* v_bi_1908_, lean_object* v_type_1909_, lean_object* v_k_1910_, lean_object* v_kind_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_){
_start:
{
uint8_t v_bi_boxed_1920_; uint8_t v_kind_boxed_1921_; lean_object* v_res_1922_; 
v_bi_boxed_1920_ = lean_unbox(v_bi_1908_);
v_kind_boxed_1921_ = lean_unbox(v_kind_1911_);
v_res_1922_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0(v_00_u03b1_1906_, v_name_1907_, v_bi_boxed_1920_, v_type_1909_, v_k_1910_, v_kind_boxed_1921_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_);
lean_dec(v___y_1918_);
lean_dec_ref(v___y_1917_);
lean_dec(v___y_1916_);
lean_dec_ref(v___y_1915_);
lean_dec(v___y_1914_);
lean_dec(v___y_1913_);
lean_dec_ref(v___y_1912_);
return v_res_1922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__4(uint8_t v_types_1923_, lean_object* v_e_1924_, lean_object* v___f_1925_, lean_object* v_____r_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_){
_start:
{
if (v_types_1923_ == 0)
{
lean_object* v___x_1935_; 
lean_inc_ref(v_e_1924_);
v___x_1935_ = l_Lean_Meta_isType(v_e_1924_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
if (lean_obj_tag(v___x_1935_) == 0)
{
lean_object* v_a_1936_; lean_object* v___x_1938_; uint8_t v_isShared_1939_; uint8_t v_isSharedCheck_1946_; 
v_a_1936_ = lean_ctor_get(v___x_1935_, 0);
v_isSharedCheck_1946_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_1946_ == 0)
{
v___x_1938_ = v___x_1935_;
v_isShared_1939_ = v_isSharedCheck_1946_;
goto v_resetjp_1937_;
}
else
{
lean_inc(v_a_1936_);
lean_dec(v___x_1935_);
v___x_1938_ = lean_box(0);
v_isShared_1939_ = v_isSharedCheck_1946_;
goto v_resetjp_1937_;
}
v_resetjp_1937_:
{
uint8_t v___x_1940_; 
v___x_1940_ = lean_unbox(v_a_1936_);
lean_dec(v_a_1936_);
if (v___x_1940_ == 0)
{
lean_object* v___x_1941_; lean_object* v___x_1942_; 
lean_del_object(v___x_1938_);
lean_dec_ref(v_e_1924_);
v___x_1941_ = lean_box(0);
lean_inc(v___y_1933_);
lean_inc_ref(v___y_1932_);
lean_inc(v___y_1931_);
lean_inc_ref(v___y_1930_);
lean_inc(v___y_1929_);
lean_inc(v___y_1928_);
lean_inc_ref(v___y_1927_);
v___x_1942_ = lean_apply_9(v___f_1925_, v___x_1941_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_, lean_box(0));
return v___x_1942_;
}
else
{
lean_object* v___x_1944_; 
lean_dec_ref(v___f_1925_);
if (v_isShared_1939_ == 0)
{
lean_ctor_set(v___x_1938_, 0, v_e_1924_);
v___x_1944_ = v___x_1938_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v_e_1924_);
v___x_1944_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
return v___x_1944_;
}
}
}
}
else
{
lean_object* v_a_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1954_; 
lean_dec_ref(v___f_1925_);
lean_dec_ref(v_e_1924_);
v_a_1947_ = lean_ctor_get(v___x_1935_, 0);
v_isSharedCheck_1954_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_1954_ == 0)
{
v___x_1949_ = v___x_1935_;
v_isShared_1950_ = v_isSharedCheck_1954_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_a_1947_);
lean_dec(v___x_1935_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1954_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1952_; 
if (v_isShared_1950_ == 0)
{
v___x_1952_ = v___x_1949_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v_a_1947_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
return v___x_1952_;
}
}
}
}
else
{
lean_object* v___x_1955_; lean_object* v___x_1956_; 
lean_dec_ref(v_e_1924_);
v___x_1955_ = lean_box(0);
lean_inc(v___y_1933_);
lean_inc_ref(v___y_1932_);
lean_inc(v___y_1931_);
lean_inc_ref(v___y_1930_);
lean_inc(v___y_1929_);
lean_inc(v___y_1928_);
lean_inc_ref(v___y_1927_);
v___x_1956_ = lean_apply_9(v___f_1925_, v___x_1955_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_, lean_box(0));
return v___x_1956_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__4___boxed(lean_object* v_types_1957_, lean_object* v_e_1958_, lean_object* v___f_1959_, lean_object* v_____r_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_){
_start:
{
uint8_t v_types_boxed_1969_; lean_object* v_res_1970_; 
v_types_boxed_1969_ = lean_unbox(v_types_1957_);
v_res_1970_ = l_Lean_Meta_ExtractLets_extractCore___lam__4(v_types_boxed_1969_, v_e_1958_, v___f_1959_, v_____r_1960_, v___y_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_, v___y_1967_);
lean_dec(v___y_1967_);
lean_dec_ref(v___y_1966_);
lean_dec(v___y_1965_);
lean_dec_ref(v___y_1964_);
lean_dec(v___y_1963_);
lean_dec(v___y_1962_);
lean_dec_ref(v___y_1961_);
return v_res_1970_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0(uint8_t v___y_1971_, uint8_t v___y_1972_){
_start:
{
if (v___y_1972_ == 0)
{
if (v___y_1971_ == 0)
{
uint8_t v___x_1973_; 
v___x_1973_ = 1;
return v___x_1973_;
}
else
{
return v___y_1972_;
}
}
else
{
return v___y_1971_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0___boxed(lean_object* v___y_1974_, lean_object* v___y_1975_){
_start:
{
uint8_t v___y_41877__boxed_1976_; uint8_t v___y_41878__boxed_1977_; uint8_t v_res_1978_; lean_object* v_r_1979_; 
v___y_41877__boxed_1976_ = lean_unbox(v___y_1974_);
v___y_41878__boxed_1977_ = lean_unbox(v___y_1975_);
v_res_1978_ = l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0(v___y_41877__boxed_1976_, v___y_41878__boxed_1977_);
v_r_1979_ = lean_box(v_res_1978_);
return v_r_1979_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1980_; 
v___x_1980_ = l_instMonadEIO___redArg();
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(lean_object* v_msg_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_){
_start:
{
lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v_toApplicative_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2071_; 
v___x_1997_ = lean_box(0);
v___x_1998_ = lean_obj_once(&l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0, &l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0_once, _init_l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0);
v___x_1999_ = l_StateRefT_x27_instMonad___redArg(v___x_1998_);
v_toApplicative_2000_ = lean_ctor_get(v___x_1999_, 0);
v_isSharedCheck_2071_ = !lean_is_exclusive(v___x_1999_);
if (v_isSharedCheck_2071_ == 0)
{
lean_object* v_unused_2072_; 
v_unused_2072_ = lean_ctor_get(v___x_1999_, 1);
lean_dec(v_unused_2072_);
v___x_2002_ = v___x_1999_;
v_isShared_2003_ = v_isSharedCheck_2071_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_toApplicative_2000_);
lean_dec(v___x_1999_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2071_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
lean_object* v_toFunctor_2004_; lean_object* v_toSeq_2005_; lean_object* v_toSeqLeft_2006_; lean_object* v_toSeqRight_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2069_; 
v_toFunctor_2004_ = lean_ctor_get(v_toApplicative_2000_, 0);
v_toSeq_2005_ = lean_ctor_get(v_toApplicative_2000_, 2);
v_toSeqLeft_2006_ = lean_ctor_get(v_toApplicative_2000_, 3);
v_toSeqRight_2007_ = lean_ctor_get(v_toApplicative_2000_, 4);
v_isSharedCheck_2069_ = !lean_is_exclusive(v_toApplicative_2000_);
if (v_isSharedCheck_2069_ == 0)
{
lean_object* v_unused_2070_; 
v_unused_2070_ = lean_ctor_get(v_toApplicative_2000_, 1);
lean_dec(v_unused_2070_);
v___x_2009_ = v_toApplicative_2000_;
v_isShared_2010_ = v_isSharedCheck_2069_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_toSeqRight_2007_);
lean_inc(v_toSeqLeft_2006_);
lean_inc(v_toSeq_2005_);
lean_inc(v_toFunctor_2004_);
lean_dec(v_toApplicative_2000_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2069_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___f_2011_; lean_object* v___f_2012_; lean_object* v___f_2013_; lean_object* v___f_2014_; lean_object* v___x_2015_; lean_object* v___f_2016_; lean_object* v___f_2017_; lean_object* v___f_2018_; lean_object* v___x_2020_; 
v___f_2011_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__1));
v___f_2012_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__2));
lean_inc_ref(v_toFunctor_2004_);
v___f_2013_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2013_, 0, v_toFunctor_2004_);
v___f_2014_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2014_, 0, v_toFunctor_2004_);
v___x_2015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2015_, 0, v___f_2013_);
lean_ctor_set(v___x_2015_, 1, v___f_2014_);
v___f_2016_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2016_, 0, v_toSeqRight_2007_);
v___f_2017_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2017_, 0, v_toSeqLeft_2006_);
v___f_2018_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2018_, 0, v_toSeq_2005_);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 4, v___f_2016_);
lean_ctor_set(v___x_2009_, 3, v___f_2017_);
lean_ctor_set(v___x_2009_, 2, v___f_2018_);
lean_ctor_set(v___x_2009_, 1, v___f_2011_);
lean_ctor_set(v___x_2009_, 0, v___x_2015_);
v___x_2020_ = v___x_2009_;
goto v_reusejp_2019_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v___x_2015_);
lean_ctor_set(v_reuseFailAlloc_2068_, 1, v___f_2011_);
lean_ctor_set(v_reuseFailAlloc_2068_, 2, v___f_2018_);
lean_ctor_set(v_reuseFailAlloc_2068_, 3, v___f_2017_);
lean_ctor_set(v_reuseFailAlloc_2068_, 4, v___f_2016_);
v___x_2020_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2019_;
}
v_reusejp_2019_:
{
lean_object* v___x_2022_; 
if (v_isShared_2003_ == 0)
{
lean_ctor_set(v___x_2002_, 1, v___f_2012_);
lean_ctor_set(v___x_2002_, 0, v___x_2020_);
v___x_2022_ = v___x_2002_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2067_; 
v_reuseFailAlloc_2067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2067_, 0, v___x_2020_);
lean_ctor_set(v_reuseFailAlloc_2067_, 1, v___f_2012_);
v___x_2022_ = v_reuseFailAlloc_2067_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
lean_object* v___x_2023_; lean_object* v_toApplicative_2024_; lean_object* v___x_2026_; uint8_t v_isShared_2027_; uint8_t v_isSharedCheck_2065_; 
v___x_2023_ = l_StateRefT_x27_instMonad___redArg(v___x_2022_);
v_toApplicative_2024_ = lean_ctor_get(v___x_2023_, 0);
v_isSharedCheck_2065_ = !lean_is_exclusive(v___x_2023_);
if (v_isSharedCheck_2065_ == 0)
{
lean_object* v_unused_2066_; 
v_unused_2066_ = lean_ctor_get(v___x_2023_, 1);
lean_dec(v_unused_2066_);
v___x_2026_ = v___x_2023_;
v_isShared_2027_ = v_isSharedCheck_2065_;
goto v_resetjp_2025_;
}
else
{
lean_inc(v_toApplicative_2024_);
lean_dec(v___x_2023_);
v___x_2026_ = lean_box(0);
v_isShared_2027_ = v_isSharedCheck_2065_;
goto v_resetjp_2025_;
}
v_resetjp_2025_:
{
lean_object* v_toFunctor_2028_; lean_object* v_toSeq_2029_; lean_object* v_toSeqLeft_2030_; lean_object* v_toSeqRight_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2063_; 
v_toFunctor_2028_ = lean_ctor_get(v_toApplicative_2024_, 0);
v_toSeq_2029_ = lean_ctor_get(v_toApplicative_2024_, 2);
v_toSeqLeft_2030_ = lean_ctor_get(v_toApplicative_2024_, 3);
v_toSeqRight_2031_ = lean_ctor_get(v_toApplicative_2024_, 4);
v_isSharedCheck_2063_ = !lean_is_exclusive(v_toApplicative_2024_);
if (v_isSharedCheck_2063_ == 0)
{
lean_object* v_unused_2064_; 
v_unused_2064_ = lean_ctor_get(v_toApplicative_2024_, 1);
lean_dec(v_unused_2064_);
v___x_2033_ = v_toApplicative_2024_;
v_isShared_2034_ = v_isSharedCheck_2063_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_toSeqRight_2031_);
lean_inc(v_toSeqLeft_2030_);
lean_inc(v_toSeq_2029_);
lean_inc(v_toFunctor_2028_);
lean_dec(v_toApplicative_2024_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2063_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v___f_2035_; lean_object* v___f_2036_; lean_object* v___x_2037_; lean_object* v___f_2038_; lean_object* v___f_2039_; lean_object* v___x_2040_; lean_object* v___f_2041_; lean_object* v___f_2042_; lean_object* v___f_2043_; lean_object* v___f_2044_; lean_object* v___f_2045_; lean_object* v___x_2046_; lean_object* v___f_2047_; lean_object* v___f_2048_; lean_object* v___f_2049_; lean_object* v___x_2051_; 
v___f_2035_ = lean_alloc_closure((void*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0___boxed), 2, 0);
v___f_2036_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2036_, 0, v___f_2035_);
v___x_2037_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__3));
v___f_2038_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2038_, 0, v___f_2036_);
lean_closure_set(v___f_2038_, 1, v___x_2037_);
v___f_2039_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__4));
v___x_2040_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__5));
v___f_2041_ = lean_alloc_closure((void*)(l_instHashableProd___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2041_, 0, v___f_2039_);
lean_closure_set(v___f_2041_, 1, v___x_2040_);
v___f_2042_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__6));
v___f_2043_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__7));
lean_inc_ref(v_toFunctor_2028_);
v___f_2044_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2044_, 0, v_toFunctor_2028_);
v___f_2045_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2045_, 0, v_toFunctor_2028_);
v___x_2046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2046_, 0, v___f_2044_);
lean_ctor_set(v___x_2046_, 1, v___f_2045_);
v___f_2047_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2047_, 0, v_toSeqRight_2031_);
v___f_2048_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2048_, 0, v_toSeqLeft_2030_);
v___f_2049_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2049_, 0, v_toSeq_2029_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 4, v___f_2047_);
lean_ctor_set(v___x_2033_, 3, v___f_2048_);
lean_ctor_set(v___x_2033_, 2, v___f_2049_);
lean_ctor_set(v___x_2033_, 1, v___f_2042_);
lean_ctor_set(v___x_2033_, 0, v___x_2046_);
v___x_2051_ = v___x_2033_;
goto v_reusejp_2050_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v___x_2046_);
lean_ctor_set(v_reuseFailAlloc_2062_, 1, v___f_2042_);
lean_ctor_set(v_reuseFailAlloc_2062_, 2, v___f_2049_);
lean_ctor_set(v_reuseFailAlloc_2062_, 3, v___f_2048_);
lean_ctor_set(v_reuseFailAlloc_2062_, 4, v___f_2047_);
v___x_2051_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2050_;
}
v_reusejp_2050_:
{
lean_object* v___x_2053_; 
if (v_isShared_2027_ == 0)
{
lean_ctor_set(v___x_2026_, 1, v___f_2043_);
lean_ctor_set(v___x_2026_, 0, v___x_2051_);
v___x_2053_ = v___x_2026_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v___x_2051_);
lean_ctor_set(v_reuseFailAlloc_2061_, 1, v___f_2043_);
v___x_2053_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___f_2058_; lean_object* v___x_38719__overap_2059_; lean_object* v___x_2060_; 
v___x_2054_ = l_StateRefT_x27_instMonad___redArg(v___x_2053_);
v___x_2055_ = l_Lean_MonadCacheT_instMonad___redArg(v___x_1997_, v___f_2038_, v___f_2041_, v___x_2054_);
v___x_2056_ = l_Lean_instInhabitedExpr;
v___x_2057_ = l_instInhabitedOfMonad___redArg(v___x_2055_, v___x_2056_);
v___f_2058_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2058_, 0, v___x_2057_);
v___x_38719__overap_2059_ = lean_panic_fn_borrowed(v___f_2058_, v_msg_1988_);
lean_dec_ref(v___f_2058_);
lean_inc(v___y_1995_);
lean_inc_ref(v___y_1994_);
lean_inc(v___y_1993_);
lean_inc_ref(v___y_1992_);
lean_inc(v___y_1991_);
lean_inc(v___y_1990_);
lean_inc_ref(v___y_1989_);
v___x_2060_ = lean_apply_8(v___x_38719__overap_2059_, v___y_1989_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, lean_box(0));
return v___x_2060_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___boxed(lean_object* v_msg_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_){
_start:
{
lean_object* v_res_2082_; 
v_res_2082_ = l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(v_msg_2073_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
lean_dec(v___y_2080_);
lean_dec_ref(v___y_2079_);
lean_dec(v___y_2078_);
lean_dec_ref(v___y_2077_);
lean_dec(v___y_2076_);
lean_dec(v___y_2075_);
lean_dec_ref(v___y_2074_);
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0(lean_object* v_binderType_2083_, lean_object* v_binderName_2084_, uint8_t v_binderInfo_2085_, lean_object* v_body_2086_, lean_object* v_e_2087_, lean_object* v_t_2088_, lean_object* v_b_2089_){
_start:
{
size_t v___x_2090_; size_t v___x_2091_; uint8_t v___x_2092_; 
v___x_2090_ = lean_ptr_addr(v_binderType_2083_);
v___x_2091_ = lean_ptr_addr(v_t_2088_);
v___x_2092_ = lean_usize_dec_eq(v___x_2090_, v___x_2091_);
if (v___x_2092_ == 0)
{
lean_object* v___x_2093_; 
v___x_2093_ = l_Lean_Expr_lam___override(v_binderName_2084_, v_t_2088_, v_b_2089_, v_binderInfo_2085_);
return v___x_2093_;
}
else
{
size_t v___x_2094_; size_t v___x_2095_; uint8_t v___x_2096_; 
v___x_2094_ = lean_ptr_addr(v_body_2086_);
v___x_2095_ = lean_ptr_addr(v_b_2089_);
v___x_2096_ = lean_usize_dec_eq(v___x_2094_, v___x_2095_);
if (v___x_2096_ == 0)
{
lean_object* v___x_2097_; 
v___x_2097_ = l_Lean_Expr_lam___override(v_binderName_2084_, v_t_2088_, v_b_2089_, v_binderInfo_2085_);
return v___x_2097_;
}
else
{
uint8_t v___x_2098_; 
v___x_2098_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2085_, v_binderInfo_2085_);
if (v___x_2098_ == 0)
{
lean_object* v___x_2099_; 
v___x_2099_ = l_Lean_Expr_lam___override(v_binderName_2084_, v_t_2088_, v_b_2089_, v_binderInfo_2085_);
return v___x_2099_;
}
else
{
lean_dec_ref(v_b_2089_);
lean_dec_ref(v_t_2088_);
lean_dec(v_binderName_2084_);
lean_inc_ref(v_e_2087_);
return v_e_2087_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0___boxed(lean_object* v_binderType_2100_, lean_object* v_binderName_2101_, lean_object* v_binderInfo_2102_, lean_object* v_body_2103_, lean_object* v_e_2104_, lean_object* v_t_2105_, lean_object* v_b_2106_){
_start:
{
uint8_t v_binderInfo_42065__boxed_2107_; lean_object* v_res_2108_; 
v_binderInfo_42065__boxed_2107_ = lean_unbox(v_binderInfo_2102_);
v_res_2108_ = l_Lean_Meta_ExtractLets_extractCore___lam__0(v_binderType_2100_, v_binderName_2101_, v_binderInfo_42065__boxed_2107_, v_body_2103_, v_e_2104_, v_t_2105_, v_b_2106_);
lean_dec_ref(v_e_2104_);
lean_dec_ref(v_body_2103_);
lean_dec_ref(v_binderType_2100_);
return v_res_2108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1(lean_object* v_binderType_2109_, lean_object* v_binderName_2110_, uint8_t v_binderInfo_2111_, lean_object* v_body_2112_, lean_object* v_e_2113_, lean_object* v_t_2114_, lean_object* v_b_2115_){
_start:
{
size_t v___x_2116_; size_t v___x_2117_; uint8_t v___x_2118_; 
v___x_2116_ = lean_ptr_addr(v_binderType_2109_);
v___x_2117_ = lean_ptr_addr(v_t_2114_);
v___x_2118_ = lean_usize_dec_eq(v___x_2116_, v___x_2117_);
if (v___x_2118_ == 0)
{
lean_object* v___x_2119_; 
v___x_2119_ = l_Lean_Expr_forallE___override(v_binderName_2110_, v_t_2114_, v_b_2115_, v_binderInfo_2111_);
return v___x_2119_;
}
else
{
size_t v___x_2120_; size_t v___x_2121_; uint8_t v___x_2122_; 
v___x_2120_ = lean_ptr_addr(v_body_2112_);
v___x_2121_ = lean_ptr_addr(v_b_2115_);
v___x_2122_ = lean_usize_dec_eq(v___x_2120_, v___x_2121_);
if (v___x_2122_ == 0)
{
lean_object* v___x_2123_; 
v___x_2123_ = l_Lean_Expr_forallE___override(v_binderName_2110_, v_t_2114_, v_b_2115_, v_binderInfo_2111_);
return v___x_2123_;
}
else
{
uint8_t v___x_2124_; 
v___x_2124_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2111_, v_binderInfo_2111_);
if (v___x_2124_ == 0)
{
lean_object* v___x_2125_; 
v___x_2125_ = l_Lean_Expr_forallE___override(v_binderName_2110_, v_t_2114_, v_b_2115_, v_binderInfo_2111_);
return v___x_2125_;
}
else
{
lean_dec_ref(v_b_2115_);
lean_dec_ref(v_t_2114_);
lean_dec(v_binderName_2110_);
lean_inc_ref(v_e_2113_);
return v_e_2113_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1___boxed(lean_object* v_binderType_2126_, lean_object* v_binderName_2127_, lean_object* v_binderInfo_2128_, lean_object* v_body_2129_, lean_object* v_e_2130_, lean_object* v_t_2131_, lean_object* v_b_2132_){
_start:
{
uint8_t v_binderInfo_42097__boxed_2133_; lean_object* v_res_2134_; 
v_binderInfo_42097__boxed_2133_ = lean_unbox(v_binderInfo_2128_);
v_res_2134_ = l_Lean_Meta_ExtractLets_extractCore___lam__1(v_binderType_2126_, v_binderName_2127_, v_binderInfo_42097__boxed_2133_, v_body_2129_, v_e_2130_, v_t_2131_, v_b_2132_);
lean_dec_ref(v_e_2130_);
lean_dec_ref(v_body_2129_);
lean_dec_ref(v_binderType_2126_);
return v_res_2134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(lean_object* v_name_2135_, lean_object* v_type_2136_, lean_object* v_val_2137_, lean_object* v_k_2138_, uint8_t v_nondep_2139_, uint8_t v_kind_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_){
_start:
{
lean_object* v___f_2149_; lean_object* v___x_2150_; 
lean_inc(v___y_2143_);
lean_inc(v___y_2142_);
lean_inc_ref(v___y_2141_);
v___f_2149_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_2149_, 0, v_k_2138_);
lean_closure_set(v___f_2149_, 1, v___y_2141_);
lean_closure_set(v___f_2149_, 2, v___y_2142_);
lean_closure_set(v___f_2149_, 3, v___y_2143_);
v___x_2150_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_2135_, v_type_2136_, v_val_2137_, v___f_2149_, v_nondep_2139_, v_kind_2140_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
if (lean_obj_tag(v___x_2150_) == 0)
{
return v___x_2150_;
}
else
{
lean_object* v_a_2151_; lean_object* v___x_2153_; uint8_t v_isShared_2154_; uint8_t v_isSharedCheck_2158_; 
v_a_2151_ = lean_ctor_get(v___x_2150_, 0);
v_isSharedCheck_2158_ = !lean_is_exclusive(v___x_2150_);
if (v_isSharedCheck_2158_ == 0)
{
v___x_2153_ = v___x_2150_;
v_isShared_2154_ = v_isSharedCheck_2158_;
goto v_resetjp_2152_;
}
else
{
lean_inc(v_a_2151_);
lean_dec(v___x_2150_);
v___x_2153_ = lean_box(0);
v_isShared_2154_ = v_isSharedCheck_2158_;
goto v_resetjp_2152_;
}
v_resetjp_2152_:
{
lean_object* v___x_2156_; 
if (v_isShared_2154_ == 0)
{
v___x_2156_ = v___x_2153_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v_a_2151_);
v___x_2156_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
return v___x_2156_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg___boxed(lean_object* v_name_2159_, lean_object* v_type_2160_, lean_object* v_val_2161_, lean_object* v_k_2162_, lean_object* v_nondep_2163_, lean_object* v_kind_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_){
_start:
{
uint8_t v_nondep_boxed_2173_; uint8_t v_kind_boxed_2174_; lean_object* v_res_2175_; 
v_nondep_boxed_2173_ = lean_unbox(v_nondep_2163_);
v_kind_boxed_2174_ = lean_unbox(v_kind_2164_);
v_res_2175_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v_name_2159_, v_type_2160_, v_val_2161_, v_k_2162_, v_nondep_boxed_2173_, v_kind_boxed_2174_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_, v___y_2170_, v___y_2171_);
lean_dec(v___y_2171_);
lean_dec_ref(v___y_2170_);
lean_dec(v___y_2169_);
lean_dec_ref(v___y_2168_);
lean_dec(v___y_2167_);
lean_dec(v___y_2166_);
lean_dec_ref(v___y_2165_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(lean_object* v_msg_2176_){
_start:
{
lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2177_ = l_Lean_instInhabitedExpr;
v___x_2178_ = lean_panic_fn_borrowed(v___x_2177_, v_msg_2176_);
return v___x_2178_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(lean_object* v_a_2179_, lean_object* v_x_2180_){
_start:
{
if (lean_obj_tag(v_x_2180_) == 0)
{
lean_object* v___x_2181_; 
v___x_2181_ = lean_box(0);
return v___x_2181_;
}
else
{
lean_object* v_key_2182_; lean_object* v_value_2183_; lean_object* v_tail_2184_; uint8_t v___x_2185_; 
v_key_2182_ = lean_ctor_get(v_x_2180_, 0);
v_value_2183_ = lean_ctor_get(v_x_2180_, 1);
v_tail_2184_ = lean_ctor_get(v_x_2180_, 2);
v___x_2185_ = l_Lean_ExprStructEq_beq(v_key_2182_, v_a_2179_);
if (v___x_2185_ == 0)
{
v_x_2180_ = v_tail_2184_;
goto _start;
}
else
{
lean_object* v___x_2187_; 
lean_inc(v_value_2183_);
v___x_2187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2187_, 0, v_value_2183_);
return v___x_2187_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg___boxed(lean_object* v_a_2188_, lean_object* v_x_2189_){
_start:
{
lean_object* v_res_2190_; 
v_res_2190_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_2188_, v_x_2189_);
lean_dec(v_x_2189_);
lean_dec_ref(v_a_2188_);
return v_res_2190_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(lean_object* v_m_2191_, lean_object* v_a_2192_){
_start:
{
lean_object* v_buckets_2193_; lean_object* v___x_2194_; uint64_t v___x_2195_; uint64_t v___x_2196_; uint64_t v___x_2197_; uint64_t v_fold_2198_; uint64_t v___x_2199_; uint64_t v___x_2200_; uint64_t v___x_2201_; size_t v___x_2202_; size_t v___x_2203_; size_t v___x_2204_; size_t v___x_2205_; size_t v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; 
v_buckets_2193_ = lean_ctor_get(v_m_2191_, 1);
v___x_2194_ = lean_array_get_size(v_buckets_2193_);
v___x_2195_ = l_Lean_ExprStructEq_hash(v_a_2192_);
v___x_2196_ = 32ULL;
v___x_2197_ = lean_uint64_shift_right(v___x_2195_, v___x_2196_);
v_fold_2198_ = lean_uint64_xor(v___x_2195_, v___x_2197_);
v___x_2199_ = 16ULL;
v___x_2200_ = lean_uint64_shift_right(v_fold_2198_, v___x_2199_);
v___x_2201_ = lean_uint64_xor(v_fold_2198_, v___x_2200_);
v___x_2202_ = lean_uint64_to_usize(v___x_2201_);
v___x_2203_ = lean_usize_of_nat(v___x_2194_);
v___x_2204_ = ((size_t)1ULL);
v___x_2205_ = lean_usize_sub(v___x_2203_, v___x_2204_);
v___x_2206_ = lean_usize_land(v___x_2202_, v___x_2205_);
v___x_2207_ = lean_array_uget_borrowed(v_buckets_2193_, v___x_2206_);
v___x_2208_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_2192_, v___x_2207_);
return v___x_2208_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg___boxed(lean_object* v_m_2209_, lean_object* v_a_2210_){
_start:
{
lean_object* v_res_2211_; 
v_res_2211_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_m_2209_, v_a_2210_);
lean_dec_ref(v_a_2210_);
lean_dec_ref(v_m_2209_);
return v_res_2211_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(lean_object* v_a_2212_, lean_object* v_x_2213_){
_start:
{
if (lean_obj_tag(v_x_2213_) == 0)
{
uint8_t v___x_2214_; 
v___x_2214_ = 0;
return v___x_2214_;
}
else
{
lean_object* v_key_2215_; lean_object* v_tail_2216_; lean_object* v_fst_2217_; lean_object* v_snd_2218_; lean_object* v_fst_2219_; lean_object* v_snd_2220_; uint8_t v___x_2224_; 
v_key_2215_ = lean_ctor_get(v_x_2213_, 0);
v_tail_2216_ = lean_ctor_get(v_x_2213_, 2);
v_fst_2217_ = lean_ctor_get(v_key_2215_, 0);
v_snd_2218_ = lean_ctor_get(v_key_2215_, 1);
v_fst_2219_ = lean_ctor_get(v_a_2212_, 0);
v_snd_2220_ = lean_ctor_get(v_a_2212_, 1);
v___x_2224_ = lean_unbox(v_fst_2219_);
if (v___x_2224_ == 0)
{
uint8_t v___x_2225_; 
v___x_2225_ = lean_unbox(v_fst_2217_);
if (v___x_2225_ == 0)
{
goto v___jp_2221_;
}
else
{
v_x_2213_ = v_tail_2216_;
goto _start;
}
}
else
{
uint8_t v___x_2227_; 
v___x_2227_ = lean_unbox(v_fst_2217_);
if (v___x_2227_ == 0)
{
v_x_2213_ = v_tail_2216_;
goto _start;
}
else
{
goto v___jp_2221_;
}
}
v___jp_2221_:
{
uint8_t v___x_2222_; 
v___x_2222_ = l_Lean_ExprStructEq_beq(v_snd_2218_, v_snd_2220_);
if (v___x_2222_ == 0)
{
v_x_2213_ = v_tail_2216_;
goto _start;
}
else
{
return v___x_2222_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg___boxed(lean_object* v_a_2229_, lean_object* v_x_2230_){
_start:
{
uint8_t v_res_2231_; lean_object* v_r_2232_; 
v_res_2231_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_2229_, v_x_2230_);
lean_dec(v_x_2230_);
lean_dec_ref(v_a_2229_);
v_r_2232_ = lean_box(v_res_2231_);
return v_r_2232_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(lean_object* v_a_2233_, lean_object* v_b_2234_, lean_object* v_x_2235_){
_start:
{
if (lean_obj_tag(v_x_2235_) == 0)
{
lean_dec(v_b_2234_);
lean_dec_ref(v_a_2233_);
return v_x_2235_;
}
else
{
lean_object* v_key_2236_; lean_object* v_value_2237_; lean_object* v_tail_2238_; lean_object* v___x_2240_; uint8_t v_isShared_2241_; uint8_t v_isSharedCheck_2257_; 
v_key_2236_ = lean_ctor_get(v_x_2235_, 0);
v_value_2237_ = lean_ctor_get(v_x_2235_, 1);
v_tail_2238_ = lean_ctor_get(v_x_2235_, 2);
v_isSharedCheck_2257_ = !lean_is_exclusive(v_x_2235_);
if (v_isSharedCheck_2257_ == 0)
{
v___x_2240_ = v_x_2235_;
v_isShared_2241_ = v_isSharedCheck_2257_;
goto v_resetjp_2239_;
}
else
{
lean_inc(v_tail_2238_);
lean_inc(v_value_2237_);
lean_inc(v_key_2236_);
lean_dec(v_x_2235_);
v___x_2240_ = lean_box(0);
v_isShared_2241_ = v_isSharedCheck_2257_;
goto v_resetjp_2239_;
}
v_resetjp_2239_:
{
lean_object* v_fst_2247_; lean_object* v_snd_2248_; lean_object* v_fst_2249_; lean_object* v_snd_2250_; uint8_t v___x_2254_; 
v_fst_2247_ = lean_ctor_get(v_key_2236_, 0);
v_snd_2248_ = lean_ctor_get(v_key_2236_, 1);
v_fst_2249_ = lean_ctor_get(v_a_2233_, 0);
v_snd_2250_ = lean_ctor_get(v_a_2233_, 1);
v___x_2254_ = lean_unbox(v_fst_2249_);
if (v___x_2254_ == 0)
{
uint8_t v___x_2255_; 
v___x_2255_ = lean_unbox(v_fst_2247_);
if (v___x_2255_ == 0)
{
goto v___jp_2251_;
}
else
{
goto v___jp_2242_;
}
}
else
{
uint8_t v___x_2256_; 
v___x_2256_ = lean_unbox(v_fst_2247_);
if (v___x_2256_ == 0)
{
goto v___jp_2242_;
}
else
{
goto v___jp_2251_;
}
}
v___jp_2242_:
{
lean_object* v___x_2243_; lean_object* v___x_2245_; 
v___x_2243_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_2233_, v_b_2234_, v_tail_2238_);
if (v_isShared_2241_ == 0)
{
lean_ctor_set(v___x_2240_, 2, v___x_2243_);
v___x_2245_ = v___x_2240_;
goto v_reusejp_2244_;
}
else
{
lean_object* v_reuseFailAlloc_2246_; 
v_reuseFailAlloc_2246_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2246_, 0, v_key_2236_);
lean_ctor_set(v_reuseFailAlloc_2246_, 1, v_value_2237_);
lean_ctor_set(v_reuseFailAlloc_2246_, 2, v___x_2243_);
v___x_2245_ = v_reuseFailAlloc_2246_;
goto v_reusejp_2244_;
}
v_reusejp_2244_:
{
return v___x_2245_;
}
}
v___jp_2251_:
{
uint8_t v___x_2252_; 
v___x_2252_ = l_Lean_ExprStructEq_beq(v_snd_2248_, v_snd_2250_);
if (v___x_2252_ == 0)
{
goto v___jp_2242_;
}
else
{
lean_object* v___x_2253_; 
lean_del_object(v___x_2240_);
lean_dec(v_value_2237_);
lean_dec(v_key_2236_);
v___x_2253_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2253_, 0, v_a_2233_);
lean_ctor_set(v___x_2253_, 1, v_b_2234_);
lean_ctor_set(v___x_2253_, 2, v_tail_2238_);
return v___x_2253_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(lean_object* v_x_2258_, lean_object* v_x_2259_){
_start:
{
if (lean_obj_tag(v_x_2259_) == 0)
{
return v_x_2258_;
}
else
{
lean_object* v_key_2260_; lean_object* v_value_2261_; lean_object* v_tail_2262_; lean_object* v___x_2264_; uint8_t v_isShared_2265_; uint8_t v_isSharedCheck_2293_; 
v_key_2260_ = lean_ctor_get(v_x_2259_, 0);
v_value_2261_ = lean_ctor_get(v_x_2259_, 1);
v_tail_2262_ = lean_ctor_get(v_x_2259_, 2);
v_isSharedCheck_2293_ = !lean_is_exclusive(v_x_2259_);
if (v_isSharedCheck_2293_ == 0)
{
v___x_2264_ = v_x_2259_;
v_isShared_2265_ = v_isSharedCheck_2293_;
goto v_resetjp_2263_;
}
else
{
lean_inc(v_tail_2262_);
lean_inc(v_value_2261_);
lean_inc(v_key_2260_);
lean_dec(v_x_2259_);
v___x_2264_ = lean_box(0);
v_isShared_2265_ = v_isSharedCheck_2293_;
goto v_resetjp_2263_;
}
v_resetjp_2263_:
{
lean_object* v_fst_2266_; lean_object* v_snd_2267_; lean_object* v___x_2268_; uint64_t v___y_2270_; uint8_t v___x_2290_; 
v_fst_2266_ = lean_ctor_get(v_key_2260_, 0);
v_snd_2267_ = lean_ctor_get(v_key_2260_, 1);
v___x_2268_ = lean_array_get_size(v_x_2258_);
v___x_2290_ = lean_unbox(v_fst_2266_);
if (v___x_2290_ == 0)
{
uint64_t v___x_2291_; 
v___x_2291_ = 13ULL;
v___y_2270_ = v___x_2291_;
goto v___jp_2269_;
}
else
{
uint64_t v___x_2292_; 
v___x_2292_ = 11ULL;
v___y_2270_ = v___x_2292_;
goto v___jp_2269_;
}
v___jp_2269_:
{
uint64_t v___x_2271_; uint64_t v___x_2272_; uint64_t v___x_2273_; uint64_t v___x_2274_; uint64_t v_fold_2275_; uint64_t v___x_2276_; uint64_t v___x_2277_; uint64_t v___x_2278_; size_t v___x_2279_; size_t v___x_2280_; size_t v___x_2281_; size_t v___x_2282_; size_t v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2286_; 
v___x_2271_ = l_Lean_ExprStructEq_hash(v_snd_2267_);
v___x_2272_ = lean_uint64_mix_hash(v___y_2270_, v___x_2271_);
v___x_2273_ = 32ULL;
v___x_2274_ = lean_uint64_shift_right(v___x_2272_, v___x_2273_);
v_fold_2275_ = lean_uint64_xor(v___x_2272_, v___x_2274_);
v___x_2276_ = 16ULL;
v___x_2277_ = lean_uint64_shift_right(v_fold_2275_, v___x_2276_);
v___x_2278_ = lean_uint64_xor(v_fold_2275_, v___x_2277_);
v___x_2279_ = lean_uint64_to_usize(v___x_2278_);
v___x_2280_ = lean_usize_of_nat(v___x_2268_);
v___x_2281_ = ((size_t)1ULL);
v___x_2282_ = lean_usize_sub(v___x_2280_, v___x_2281_);
v___x_2283_ = lean_usize_land(v___x_2279_, v___x_2282_);
v___x_2284_ = lean_array_uget_borrowed(v_x_2258_, v___x_2283_);
lean_inc(v___x_2284_);
if (v_isShared_2265_ == 0)
{
lean_ctor_set(v___x_2264_, 2, v___x_2284_);
v___x_2286_ = v___x_2264_;
goto v_reusejp_2285_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v_key_2260_);
lean_ctor_set(v_reuseFailAlloc_2289_, 1, v_value_2261_);
lean_ctor_set(v_reuseFailAlloc_2289_, 2, v___x_2284_);
v___x_2286_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2285_;
}
v_reusejp_2285_:
{
lean_object* v___x_2287_; 
v___x_2287_ = lean_array_uset(v_x_2258_, v___x_2283_, v___x_2286_);
v_x_2258_ = v___x_2287_;
v_x_2259_ = v_tail_2262_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(lean_object* v_i_2294_, lean_object* v_source_2295_, lean_object* v_target_2296_){
_start:
{
lean_object* v___x_2297_; uint8_t v___x_2298_; 
v___x_2297_ = lean_array_get_size(v_source_2295_);
v___x_2298_ = lean_nat_dec_lt(v_i_2294_, v___x_2297_);
if (v___x_2298_ == 0)
{
lean_dec_ref(v_source_2295_);
lean_dec(v_i_2294_);
return v_target_2296_;
}
else
{
lean_object* v_es_2299_; lean_object* v___x_2300_; lean_object* v_source_2301_; lean_object* v_target_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; 
v_es_2299_ = lean_array_fget(v_source_2295_, v_i_2294_);
v___x_2300_ = lean_box(0);
v_source_2301_ = lean_array_fset(v_source_2295_, v_i_2294_, v___x_2300_);
v_target_2302_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(v_target_2296_, v_es_2299_);
v___x_2303_ = lean_unsigned_to_nat(1u);
v___x_2304_ = lean_nat_add(v_i_2294_, v___x_2303_);
lean_dec(v_i_2294_);
v_i_2294_ = v___x_2304_;
v_source_2295_ = v_source_2301_;
v_target_2296_ = v_target_2302_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(lean_object* v_data_2306_){
_start:
{
lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v_nbuckets_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2307_ = lean_array_get_size(v_data_2306_);
v___x_2308_ = lean_unsigned_to_nat(2u);
v_nbuckets_2309_ = lean_nat_mul(v___x_2307_, v___x_2308_);
v___x_2310_ = lean_unsigned_to_nat(0u);
v___x_2311_ = lean_box(0);
v___x_2312_ = lean_mk_array(v_nbuckets_2309_, v___x_2311_);
v___x_2313_ = lean_array_propagate_mark(v_data_2306_, v___x_2312_);
v___x_2314_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(v___x_2310_, v_data_2306_, v___x_2313_);
return v___x_2314_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(lean_object* v_m_2315_, lean_object* v_a_2316_, lean_object* v_b_2317_){
_start:
{
lean_object* v_size_2318_; lean_object* v_buckets_2319_; lean_object* v___x_2321_; uint8_t v_isShared_2322_; uint8_t v_isSharedCheck_2370_; 
v_size_2318_ = lean_ctor_get(v_m_2315_, 0);
v_buckets_2319_ = lean_ctor_get(v_m_2315_, 1);
v_isSharedCheck_2370_ = !lean_is_exclusive(v_m_2315_);
if (v_isSharedCheck_2370_ == 0)
{
v___x_2321_ = v_m_2315_;
v_isShared_2322_ = v_isSharedCheck_2370_;
goto v_resetjp_2320_;
}
else
{
lean_inc(v_buckets_2319_);
lean_inc(v_size_2318_);
lean_dec(v_m_2315_);
v___x_2321_ = lean_box(0);
v_isShared_2322_ = v_isSharedCheck_2370_;
goto v_resetjp_2320_;
}
v_resetjp_2320_:
{
lean_object* v_fst_2323_; lean_object* v_snd_2324_; lean_object* v___x_2325_; uint64_t v___y_2327_; uint8_t v___x_2367_; 
v_fst_2323_ = lean_ctor_get(v_a_2316_, 0);
v_snd_2324_ = lean_ctor_get(v_a_2316_, 1);
v___x_2325_ = lean_array_get_size(v_buckets_2319_);
v___x_2367_ = lean_unbox(v_fst_2323_);
if (v___x_2367_ == 0)
{
uint64_t v___x_2368_; 
v___x_2368_ = 13ULL;
v___y_2327_ = v___x_2368_;
goto v___jp_2326_;
}
else
{
uint64_t v___x_2369_; 
v___x_2369_ = 11ULL;
v___y_2327_ = v___x_2369_;
goto v___jp_2326_;
}
v___jp_2326_:
{
uint64_t v___x_2328_; uint64_t v___x_2329_; uint64_t v___x_2330_; uint64_t v___x_2331_; uint64_t v_fold_2332_; uint64_t v___x_2333_; uint64_t v___x_2334_; uint64_t v___x_2335_; size_t v___x_2336_; size_t v___x_2337_; size_t v___x_2338_; size_t v___x_2339_; size_t v___x_2340_; lean_object* v_bkt_2341_; uint8_t v___x_2342_; 
v___x_2328_ = l_Lean_ExprStructEq_hash(v_snd_2324_);
v___x_2329_ = lean_uint64_mix_hash(v___y_2327_, v___x_2328_);
v___x_2330_ = 32ULL;
v___x_2331_ = lean_uint64_shift_right(v___x_2329_, v___x_2330_);
v_fold_2332_ = lean_uint64_xor(v___x_2329_, v___x_2331_);
v___x_2333_ = 16ULL;
v___x_2334_ = lean_uint64_shift_right(v_fold_2332_, v___x_2333_);
v___x_2335_ = lean_uint64_xor(v_fold_2332_, v___x_2334_);
v___x_2336_ = lean_uint64_to_usize(v___x_2335_);
v___x_2337_ = lean_usize_of_nat(v___x_2325_);
v___x_2338_ = ((size_t)1ULL);
v___x_2339_ = lean_usize_sub(v___x_2337_, v___x_2338_);
v___x_2340_ = lean_usize_land(v___x_2336_, v___x_2339_);
v_bkt_2341_ = lean_array_uget_borrowed(v_buckets_2319_, v___x_2340_);
v___x_2342_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_2316_, v_bkt_2341_);
if (v___x_2342_ == 0)
{
lean_object* v___x_2343_; lean_object* v_size_x27_2344_; lean_object* v___x_2345_; lean_object* v_buckets_x27_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; uint8_t v___x_2352_; 
v___x_2343_ = lean_unsigned_to_nat(1u);
v_size_x27_2344_ = lean_nat_add(v_size_2318_, v___x_2343_);
lean_dec(v_size_2318_);
lean_inc(v_bkt_2341_);
v___x_2345_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2345_, 0, v_a_2316_);
lean_ctor_set(v___x_2345_, 1, v_b_2317_);
lean_ctor_set(v___x_2345_, 2, v_bkt_2341_);
v_buckets_x27_2346_ = lean_array_uset(v_buckets_2319_, v___x_2340_, v___x_2345_);
v___x_2347_ = lean_unsigned_to_nat(4u);
v___x_2348_ = lean_nat_mul(v_size_x27_2344_, v___x_2347_);
v___x_2349_ = lean_unsigned_to_nat(3u);
v___x_2350_ = lean_nat_div(v___x_2348_, v___x_2349_);
lean_dec(v___x_2348_);
v___x_2351_ = lean_array_get_size(v_buckets_x27_2346_);
v___x_2352_ = lean_nat_dec_le(v___x_2350_, v___x_2351_);
lean_dec(v___x_2350_);
if (v___x_2352_ == 0)
{
lean_object* v_val_2353_; lean_object* v___x_2355_; 
v_val_2353_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(v_buckets_x27_2346_);
if (v_isShared_2322_ == 0)
{
lean_ctor_set(v___x_2321_, 1, v_val_2353_);
lean_ctor_set(v___x_2321_, 0, v_size_x27_2344_);
v___x_2355_ = v___x_2321_;
goto v_reusejp_2354_;
}
else
{
lean_object* v_reuseFailAlloc_2356_; 
v_reuseFailAlloc_2356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2356_, 0, v_size_x27_2344_);
lean_ctor_set(v_reuseFailAlloc_2356_, 1, v_val_2353_);
v___x_2355_ = v_reuseFailAlloc_2356_;
goto v_reusejp_2354_;
}
v_reusejp_2354_:
{
return v___x_2355_;
}
}
else
{
lean_object* v___x_2358_; 
if (v_isShared_2322_ == 0)
{
lean_ctor_set(v___x_2321_, 1, v_buckets_x27_2346_);
lean_ctor_set(v___x_2321_, 0, v_size_x27_2344_);
v___x_2358_ = v___x_2321_;
goto v_reusejp_2357_;
}
else
{
lean_object* v_reuseFailAlloc_2359_; 
v_reuseFailAlloc_2359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2359_, 0, v_size_x27_2344_);
lean_ctor_set(v_reuseFailAlloc_2359_, 1, v_buckets_x27_2346_);
v___x_2358_ = v_reuseFailAlloc_2359_;
goto v_reusejp_2357_;
}
v_reusejp_2357_:
{
return v___x_2358_;
}
}
}
else
{
lean_object* v___x_2360_; lean_object* v_buckets_x27_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2365_; 
lean_inc(v_bkt_2341_);
v___x_2360_ = lean_box(0);
v_buckets_x27_2361_ = lean_array_uset(v_buckets_2319_, v___x_2340_, v___x_2360_);
v___x_2362_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_2316_, v_b_2317_, v_bkt_2341_);
v___x_2363_ = lean_array_uset(v_buckets_x27_2361_, v___x_2340_, v___x_2362_);
if (v_isShared_2322_ == 0)
{
lean_ctor_set(v___x_2321_, 1, v___x_2363_);
v___x_2365_ = v___x_2321_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2366_; 
v_reuseFailAlloc_2366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2366_, 0, v_size_2318_);
lean_ctor_set(v_reuseFailAlloc_2366_, 1, v___x_2363_);
v___x_2365_ = v_reuseFailAlloc_2366_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
return v___x_2365_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(lean_object* v_a_2371_, lean_object* v_x_2372_){
_start:
{
if (lean_obj_tag(v_x_2372_) == 0)
{
lean_object* v___x_2373_; 
v___x_2373_ = lean_box(0);
return v___x_2373_;
}
else
{
lean_object* v_key_2374_; lean_object* v_value_2375_; lean_object* v_tail_2376_; lean_object* v_fst_2377_; lean_object* v_snd_2378_; lean_object* v_fst_2379_; lean_object* v_snd_2380_; uint8_t v___x_2385_; 
v_key_2374_ = lean_ctor_get(v_x_2372_, 0);
v_value_2375_ = lean_ctor_get(v_x_2372_, 1);
v_tail_2376_ = lean_ctor_get(v_x_2372_, 2);
v_fst_2377_ = lean_ctor_get(v_key_2374_, 0);
v_snd_2378_ = lean_ctor_get(v_key_2374_, 1);
v_fst_2379_ = lean_ctor_get(v_a_2371_, 0);
v_snd_2380_ = lean_ctor_get(v_a_2371_, 1);
v___x_2385_ = lean_unbox(v_fst_2379_);
if (v___x_2385_ == 0)
{
uint8_t v___x_2386_; 
v___x_2386_ = lean_unbox(v_fst_2377_);
if (v___x_2386_ == 0)
{
goto v___jp_2381_;
}
else
{
v_x_2372_ = v_tail_2376_;
goto _start;
}
}
else
{
uint8_t v___x_2388_; 
v___x_2388_ = lean_unbox(v_fst_2377_);
if (v___x_2388_ == 0)
{
v_x_2372_ = v_tail_2376_;
goto _start;
}
else
{
goto v___jp_2381_;
}
}
v___jp_2381_:
{
uint8_t v___x_2382_; 
v___x_2382_ = l_Lean_ExprStructEq_beq(v_snd_2378_, v_snd_2380_);
if (v___x_2382_ == 0)
{
v_x_2372_ = v_tail_2376_;
goto _start;
}
else
{
lean_object* v___x_2384_; 
lean_inc(v_value_2375_);
v___x_2384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2384_, 0, v_value_2375_);
return v___x_2384_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg___boxed(lean_object* v_a_2390_, lean_object* v_x_2391_){
_start:
{
lean_object* v_res_2392_; 
v_res_2392_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_2390_, v_x_2391_);
lean_dec(v_x_2391_);
lean_dec_ref(v_a_2390_);
return v_res_2392_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(lean_object* v_m_2393_, lean_object* v_a_2394_){
_start:
{
lean_object* v_buckets_2395_; lean_object* v_fst_2396_; lean_object* v_snd_2397_; lean_object* v___x_2398_; uint64_t v___y_2400_; uint8_t v___x_2416_; 
v_buckets_2395_ = lean_ctor_get(v_m_2393_, 1);
v_fst_2396_ = lean_ctor_get(v_a_2394_, 0);
v_snd_2397_ = lean_ctor_get(v_a_2394_, 1);
v___x_2398_ = lean_array_get_size(v_buckets_2395_);
v___x_2416_ = lean_unbox(v_fst_2396_);
if (v___x_2416_ == 0)
{
uint64_t v___x_2417_; 
v___x_2417_ = 13ULL;
v___y_2400_ = v___x_2417_;
goto v___jp_2399_;
}
else
{
uint64_t v___x_2418_; 
v___x_2418_ = 11ULL;
v___y_2400_ = v___x_2418_;
goto v___jp_2399_;
}
v___jp_2399_:
{
uint64_t v___x_2401_; uint64_t v___x_2402_; uint64_t v___x_2403_; uint64_t v___x_2404_; uint64_t v_fold_2405_; uint64_t v___x_2406_; uint64_t v___x_2407_; uint64_t v___x_2408_; size_t v___x_2409_; size_t v___x_2410_; size_t v___x_2411_; size_t v___x_2412_; size_t v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; 
v___x_2401_ = l_Lean_ExprStructEq_hash(v_snd_2397_);
v___x_2402_ = lean_uint64_mix_hash(v___y_2400_, v___x_2401_);
v___x_2403_ = 32ULL;
v___x_2404_ = lean_uint64_shift_right(v___x_2402_, v___x_2403_);
v_fold_2405_ = lean_uint64_xor(v___x_2402_, v___x_2404_);
v___x_2406_ = 16ULL;
v___x_2407_ = lean_uint64_shift_right(v_fold_2405_, v___x_2406_);
v___x_2408_ = lean_uint64_xor(v_fold_2405_, v___x_2407_);
v___x_2409_ = lean_uint64_to_usize(v___x_2408_);
v___x_2410_ = lean_usize_of_nat(v___x_2398_);
v___x_2411_ = ((size_t)1ULL);
v___x_2412_ = lean_usize_sub(v___x_2410_, v___x_2411_);
v___x_2413_ = lean_usize_land(v___x_2409_, v___x_2412_);
v___x_2414_ = lean_array_uget_borrowed(v_buckets_2395_, v___x_2413_);
v___x_2415_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_2394_, v___x_2414_);
return v___x_2415_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg___boxed(lean_object* v_m_2419_, lean_object* v_a_2420_){
_start:
{
lean_object* v_res_2421_; 
v_res_2421_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v_m_2419_, v_a_2420_);
lean_dec_ref(v_a_2420_);
lean_dec_ref(v_m_2419_);
return v_res_2421_;
}
}
static lean_object* _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0(void){
_start:
{
lean_object* v___x_2422_; lean_object* v_dummy_2423_; 
v___x_2422_ = lean_box(0);
v_dummy_2423_ = l_Lean_Expr_sort___override(v___x_2422_);
return v_dummy_2423_;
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
if (lean_obj_tag(v___x_2451_) == 0)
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
if (lean_obj_tag(v___x_2480_) == 0)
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
if (lean_obj_tag(v___x_2506_) == 0)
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
if (lean_obj_tag(v___x_2509_) == 0)
{
lean_object* v_a_2510_; lean_object* v___x_2511_; 
v_a_2510_ = lean_ctor_get(v___x_2509_, 0);
lean_inc(v_a_2510_);
lean_dec_ref_known(v___x_2509_, 1);
v___x_2511_ = l_Lean_Meta_instantiateForallWithParamInfos(v_a_2510_, v_args_2496_, v___x_2505_, v_a_2500_, v_a_2501_, v_a_2502_, v_a_2503_);
if (lean_obj_tag(v___x_2511_) == 0)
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
if (lean_obj_tag(v___x_2516_) == 0)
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
if (lean_obj_tag(v___x_2545_) == 0)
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0(lean_object* v_fvars_2575_, lean_object* v_b_2576_, uint8_t v___x_2577_, lean_object* v_mk_2578_, lean_object* v_a_2579_, lean_object* v_x_2580_, lean_object* v___y_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_){
_start:
{
lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; 
lean_inc_ref(v_x_2580_);
v___x_2589_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2589_, 0, v_x_2580_);
lean_ctor_set(v___x_2589_, 1, v_fvars_2575_);
v___x_2590_ = lean_expr_instantiate1(v_b_2576_, v_x_2580_);
v___x_2591_ = l_Lean_Meta_ExtractLets_extractCore(v___x_2589_, v___x_2590_, v___x_2577_, v___y_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
if (lean_obj_tag(v___x_2591_) == 0)
{
uint8_t v_lift_2592_; 
v_lift_2592_ = lean_ctor_get_uint8(v___y_2581_, 10);
if (v_lift_2592_ == 0)
{
lean_object* v_a_2593_; lean_object* v___x_2595_; uint8_t v_isShared_2596_; uint8_t v_isSharedCheck_2605_; 
v_a_2593_ = lean_ctor_get(v___x_2591_, 0);
v_isSharedCheck_2605_ = !lean_is_exclusive(v___x_2591_);
if (v_isSharedCheck_2605_ == 0)
{
v___x_2595_ = v___x_2591_;
v_isShared_2596_ = v_isSharedCheck_2605_;
goto v_resetjp_2594_;
}
else
{
lean_inc(v_a_2593_);
lean_dec(v___x_2591_);
v___x_2595_ = lean_box(0);
v_isShared_2596_ = v_isSharedCheck_2605_;
goto v_resetjp_2594_;
}
v_resetjp_2594_:
{
lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2603_; 
v___x_2597_ = lean_unsigned_to_nat(1u);
v___x_2598_ = lean_mk_empty_array_with_capacity(v___x_2597_);
v___x_2599_ = lean_array_push(v___x_2598_, v_x_2580_);
v___x_2600_ = lean_expr_abstract(v_a_2593_, v___x_2599_);
lean_dec_ref(v___x_2599_);
lean_dec(v_a_2593_);
v___x_2601_ = lean_apply_2(v_mk_2578_, v_a_2579_, v___x_2600_);
if (v_isShared_2596_ == 0)
{
lean_ctor_set(v___x_2595_, 0, v___x_2601_);
v___x_2603_ = v___x_2595_;
goto v_reusejp_2602_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v___x_2601_);
v___x_2603_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2602_;
}
v_reusejp_2602_:
{
return v___x_2603_;
}
}
}
else
{
lean_object* v_a_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; 
v_a_2606_ = lean_ctor_get(v___x_2591_, 0);
lean_inc(v_a_2606_);
lean_dec_ref_known(v___x_2591_, 1);
v___x_2607_ = l_Lean_Expr_fvarId_x21(v_x_2580_);
v___x_2608_ = l_Lean_Meta_ExtractLets_flushDecls(v___x_2607_, v___y_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
if (lean_obj_tag(v___x_2608_) == 0)
{
lean_object* v_a_2609_; lean_object* v___x_2611_; uint8_t v_isShared_2612_; uint8_t v_isSharedCheck_2622_; 
v_a_2609_ = lean_ctor_get(v___x_2608_, 0);
v_isSharedCheck_2622_ = !lean_is_exclusive(v___x_2608_);
if (v_isSharedCheck_2622_ == 0)
{
v___x_2611_ = v___x_2608_;
v_isShared_2612_ = v_isSharedCheck_2622_;
goto v_resetjp_2610_;
}
else
{
lean_inc(v_a_2609_);
lean_dec(v___x_2608_);
v___x_2611_ = lean_box(0);
v_isShared_2612_ = v_isSharedCheck_2622_;
goto v_resetjp_2610_;
}
v_resetjp_2610_:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2620_; 
v___x_2613_ = l_Lean_Meta_ExtractLets_mkLetDecls(v_a_2609_, v_a_2606_);
lean_dec(v_a_2609_);
v___x_2614_ = lean_unsigned_to_nat(1u);
v___x_2615_ = lean_mk_empty_array_with_capacity(v___x_2614_);
v___x_2616_ = lean_array_push(v___x_2615_, v_x_2580_);
v___x_2617_ = lean_expr_abstract(v___x_2613_, v___x_2616_);
lean_dec_ref(v___x_2616_);
lean_dec_ref(v___x_2613_);
v___x_2618_ = lean_apply_2(v_mk_2578_, v_a_2579_, v___x_2617_);
if (v_isShared_2612_ == 0)
{
lean_ctor_set(v___x_2611_, 0, v___x_2618_);
v___x_2620_ = v___x_2611_;
goto v_reusejp_2619_;
}
else
{
lean_object* v_reuseFailAlloc_2621_; 
v_reuseFailAlloc_2621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2621_, 0, v___x_2618_);
v___x_2620_ = v_reuseFailAlloc_2621_;
goto v_reusejp_2619_;
}
v_reusejp_2619_:
{
return v___x_2620_;
}
}
}
else
{
lean_object* v_a_2623_; lean_object* v___x_2625_; uint8_t v_isShared_2626_; uint8_t v_isSharedCheck_2630_; 
lean_dec(v_a_2606_);
lean_dec_ref(v_x_2580_);
lean_dec_ref(v_a_2579_);
lean_dec_ref(v_mk_2578_);
v_a_2623_ = lean_ctor_get(v___x_2608_, 0);
v_isSharedCheck_2630_ = !lean_is_exclusive(v___x_2608_);
if (v_isSharedCheck_2630_ == 0)
{
v___x_2625_ = v___x_2608_;
v_isShared_2626_ = v_isSharedCheck_2630_;
goto v_resetjp_2624_;
}
else
{
lean_inc(v_a_2623_);
lean_dec(v___x_2608_);
v___x_2625_ = lean_box(0);
v_isShared_2626_ = v_isSharedCheck_2630_;
goto v_resetjp_2624_;
}
v_resetjp_2624_:
{
lean_object* v___x_2628_; 
if (v_isShared_2626_ == 0)
{
v___x_2628_ = v___x_2625_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2629_; 
v_reuseFailAlloc_2629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2629_, 0, v_a_2623_);
v___x_2628_ = v_reuseFailAlloc_2629_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
return v___x_2628_;
}
}
}
}
}
else
{
lean_dec_ref(v_x_2580_);
lean_dec_ref(v_a_2579_);
lean_dec_ref(v_mk_2578_);
return v___x_2591_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0___boxed(lean_object* v_fvars_2631_, lean_object* v_b_2632_, lean_object* v___x_2633_, lean_object* v_mk_2634_, lean_object* v_a_2635_, lean_object* v_x_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_){
_start:
{
uint8_t v___x_42686__boxed_2645_; lean_object* v_res_2646_; 
v___x_42686__boxed_2645_ = lean_unbox(v___x_2633_);
v_res_2646_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0(v_fvars_2631_, v_b_2632_, v___x_42686__boxed_2645_, v_mk_2634_, v_a_2635_, v_x_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_, v___y_2643_);
lean_dec(v___y_2643_);
lean_dec_ref(v___y_2642_);
lean_dec(v___y_2641_);
lean_dec_ref(v___y_2640_);
lean_dec(v___y_2639_);
lean_dec(v___y_2638_);
lean_dec_ref(v___y_2637_);
lean_dec_ref(v_b_2632_);
return v_res_2646_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder(lean_object* v_fvars_2647_, lean_object* v_n_2648_, lean_object* v_t_2649_, lean_object* v_b_2650_, uint8_t v_i_2651_, lean_object* v_mk_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_){
_start:
{
uint8_t v___x_2661_; lean_object* v___x_2662_; 
v___x_2661_ = 0;
lean_inc(v_fvars_2647_);
v___x_2662_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2647_, v_t_2649_, v___x_2661_, v_a_2653_, v_a_2654_, v_a_2655_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_);
if (lean_obj_tag(v___x_2662_) == 0)
{
uint8_t v_underBinder_2663_; 
v_underBinder_2663_ = lean_ctor_get_uint8(v_a_2653_, 4);
if (v_underBinder_2663_ == 0)
{
lean_object* v_a_2664_; lean_object* v___x_2666_; uint8_t v_isShared_2667_; uint8_t v_isSharedCheck_2672_; 
lean_dec(v_n_2648_);
lean_dec(v_fvars_2647_);
v_a_2664_ = lean_ctor_get(v___x_2662_, 0);
v_isSharedCheck_2672_ = !lean_is_exclusive(v___x_2662_);
if (v_isSharedCheck_2672_ == 0)
{
v___x_2666_ = v___x_2662_;
v_isShared_2667_ = v_isSharedCheck_2672_;
goto v_resetjp_2665_;
}
else
{
lean_inc(v_a_2664_);
lean_dec(v___x_2662_);
v___x_2666_ = lean_box(0);
v_isShared_2667_ = v_isSharedCheck_2672_;
goto v_resetjp_2665_;
}
v_resetjp_2665_:
{
lean_object* v___x_2668_; lean_object* v___x_2670_; 
v___x_2668_ = lean_apply_2(v_mk_2652_, v_a_2664_, v_b_2650_);
if (v_isShared_2667_ == 0)
{
lean_ctor_set(v___x_2666_, 0, v___x_2668_);
v___x_2670_ = v___x_2666_;
goto v_reusejp_2669_;
}
else
{
lean_object* v_reuseFailAlloc_2671_; 
v_reuseFailAlloc_2671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2671_, 0, v___x_2668_);
v___x_2670_ = v_reuseFailAlloc_2671_;
goto v_reusejp_2669_;
}
v_reusejp_2669_:
{
return v___x_2670_;
}
}
}
else
{
lean_object* v_a_2673_; lean_object* v___x_2674_; lean_object* v___f_2675_; uint8_t v___x_2676_; lean_object* v___x_2677_; 
v_a_2673_ = lean_ctor_get(v___x_2662_, 0);
lean_inc_n(v_a_2673_, 2);
lean_dec_ref_known(v___x_2662_, 1);
v___x_2674_ = lean_box(v___x_2661_);
v___f_2675_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0___boxed), 14, 5);
lean_closure_set(v___f_2675_, 0, v_fvars_2647_);
lean_closure_set(v___f_2675_, 1, v_b_2650_);
lean_closure_set(v___f_2675_, 2, v___x_2674_);
lean_closure_set(v___f_2675_, 3, v_mk_2652_);
lean_closure_set(v___f_2675_, 4, v_a_2673_);
v___x_2676_ = 0;
v___x_2677_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_n_2648_, v_i_2651_, v_a_2673_, v___f_2675_, v___x_2676_, v_a_2653_, v_a_2654_, v_a_2655_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_);
return v___x_2677_;
}
}
else
{
lean_dec_ref(v_mk_2652_);
lean_dec_ref(v_b_2650_);
lean_dec(v_n_2648_);
lean_dec(v_fvars_2647_);
return v___x_2662_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed(lean_object* v_fvars_2678_, lean_object* v_n_2679_, lean_object* v_t_2680_, lean_object* v_b_2681_, lean_object* v_i_2682_, lean_object* v_mk_2683_, lean_object* v_a_2684_, lean_object* v_a_2685_, lean_object* v_a_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_){
_start:
{
uint8_t v_i_boxed_2692_; lean_object* v_res_2693_; 
v_i_boxed_2692_ = lean_unbox(v_i_2682_);
v_res_2693_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder(v_fvars_2678_, v_n_2679_, v_t_2680_, v_b_2681_, v_i_boxed_2692_, v_mk_2683_, v_a_2684_, v_a_2685_, v_a_2686_, v_a_2687_, v_a_2688_, v_a_2689_, v_a_2690_);
lean_dec(v_a_2690_);
lean_dec_ref(v_a_2689_);
lean_dec(v_a_2688_);
lean_dec_ref(v_a_2687_);
lean_dec(v_a_2686_);
lean_dec(v_a_2685_);
lean_dec_ref(v_a_2684_);
return v_res_2693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___boxed(lean_object* v_fvars_2694_, lean_object* v_e_2695_, lean_object* v_topLevel_2696_, lean_object* v_a_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_, lean_object* v_a_2701_, lean_object* v_a_2702_, lean_object* v_a_2703_, lean_object* v_a_2704_){
_start:
{
uint8_t v_topLevel_boxed_2705_; lean_object* v_res_2706_; 
v_topLevel_boxed_2705_ = lean_unbox(v_topLevel_2696_);
v_res_2706_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2694_, v_e_2695_, v_topLevel_boxed_2705_, v_a_2697_, v_a_2698_, v_a_2699_, v_a_2700_, v_a_2701_, v_a_2702_, v_a_2703_);
lean_dec(v_a_2703_);
lean_dec_ref(v_a_2702_);
lean_dec(v_a_2701_);
lean_dec_ref(v_a_2700_);
lean_dec(v_a_2699_);
lean_dec(v_a_2698_);
lean_dec_ref(v_a_2697_);
return v_res_2706_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; 
v___x_2710_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__2));
v___x_2711_ = lean_unsigned_to_nat(27u);
v___x_2712_ = lean_unsigned_to_nat(2082u);
v___x_2713_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__1));
v___x_2714_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__0));
v___x_2715_ = l_mkPanicMessageWithDecl(v___x_2714_, v___x_2713_, v___x_2712_, v___x_2711_, v___x_2710_);
return v___x_2715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0(uint8_t v_fst_2716_, lean_object* v_fvars_2717_, lean_object* v_b_2718_, uint8_t v___x_2719_, lean_object* v_e_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, uint8_t v_isLet_2723_, uint8_t v_topLevel_2724_, lean_object* v_x_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_){
_start:
{
if (v_fst_2716_ == 0)
{
lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; 
lean_inc_ref(v_x_2725_);
v___x_2734_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2734_, 0, v_x_2725_);
lean_ctor_set(v___x_2734_, 1, v_fvars_2717_);
v___x_2735_ = lean_expr_instantiate1(v_b_2718_, v_x_2725_);
v___x_2736_ = l_Lean_Meta_ExtractLets_extractCore(v___x_2734_, v___x_2735_, v___x_2719_, v___y_2726_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_);
if (lean_obj_tag(v___x_2736_) == 0)
{
if (lean_obj_tag(v_e_2720_) == 8)
{
lean_object* v_a_2737_; lean_object* v___x_2739_; uint8_t v_isShared_2740_; uint8_t v_isSharedCheck_2774_; 
v_a_2737_ = lean_ctor_get(v___x_2736_, 0);
v_isSharedCheck_2774_ = !lean_is_exclusive(v___x_2736_);
if (v_isSharedCheck_2774_ == 0)
{
v___x_2739_ = v___x_2736_;
v_isShared_2740_ = v_isSharedCheck_2774_;
goto v_resetjp_2738_;
}
else
{
lean_inc(v_a_2737_);
lean_dec(v___x_2736_);
v___x_2739_ = lean_box(0);
v_isShared_2740_ = v_isSharedCheck_2774_;
goto v_resetjp_2738_;
}
v_resetjp_2738_:
{
lean_object* v_declName_2741_; lean_object* v_type_2742_; lean_object* v_value_2743_; lean_object* v_body_2744_; uint8_t v_nondep_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; size_t v___x_2750_; size_t v___x_2751_; uint8_t v___x_2752_; 
v_declName_2741_ = lean_ctor_get(v_e_2720_, 0);
v_type_2742_ = lean_ctor_get(v_e_2720_, 1);
v_value_2743_ = lean_ctor_get(v_e_2720_, 2);
v_body_2744_ = lean_ctor_get(v_e_2720_, 3);
v_nondep_2745_ = lean_ctor_get_uint8(v_e_2720_, sizeof(void*)*4 + 8);
v___x_2746_ = lean_unsigned_to_nat(1u);
v___x_2747_ = lean_mk_empty_array_with_capacity(v___x_2746_);
v___x_2748_ = lean_array_push(v___x_2747_, v_x_2725_);
v___x_2749_ = lean_expr_abstract(v_a_2737_, v___x_2748_);
lean_dec_ref(v___x_2748_);
lean_dec(v_a_2737_);
v___x_2750_ = lean_ptr_addr(v_type_2742_);
v___x_2751_ = lean_ptr_addr(v_a_2721_);
v___x_2752_ = lean_usize_dec_eq(v___x_2750_, v___x_2751_);
if (v___x_2752_ == 0)
{
lean_object* v___x_2753_; lean_object* v___x_2755_; 
lean_inc(v_declName_2741_);
lean_dec_ref_known(v_e_2720_, 4);
v___x_2753_ = l_Lean_Expr_letE___override(v_declName_2741_, v_a_2721_, v_a_2722_, v___x_2749_, v_nondep_2745_);
if (v_isShared_2740_ == 0)
{
lean_ctor_set(v___x_2739_, 0, v___x_2753_);
v___x_2755_ = v___x_2739_;
goto v_reusejp_2754_;
}
else
{
lean_object* v_reuseFailAlloc_2756_; 
v_reuseFailAlloc_2756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2756_, 0, v___x_2753_);
v___x_2755_ = v_reuseFailAlloc_2756_;
goto v_reusejp_2754_;
}
v_reusejp_2754_:
{
return v___x_2755_;
}
}
else
{
size_t v___x_2757_; size_t v___x_2758_; uint8_t v___x_2759_; 
v___x_2757_ = lean_ptr_addr(v_value_2743_);
v___x_2758_ = lean_ptr_addr(v_a_2722_);
v___x_2759_ = lean_usize_dec_eq(v___x_2757_, v___x_2758_);
if (v___x_2759_ == 0)
{
lean_object* v___x_2760_; lean_object* v___x_2762_; 
lean_inc(v_declName_2741_);
lean_dec_ref_known(v_e_2720_, 4);
v___x_2760_ = l_Lean_Expr_letE___override(v_declName_2741_, v_a_2721_, v_a_2722_, v___x_2749_, v_nondep_2745_);
if (v_isShared_2740_ == 0)
{
lean_ctor_set(v___x_2739_, 0, v___x_2760_);
v___x_2762_ = v___x_2739_;
goto v_reusejp_2761_;
}
else
{
lean_object* v_reuseFailAlloc_2763_; 
v_reuseFailAlloc_2763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2763_, 0, v___x_2760_);
v___x_2762_ = v_reuseFailAlloc_2763_;
goto v_reusejp_2761_;
}
v_reusejp_2761_:
{
return v___x_2762_;
}
}
else
{
size_t v___x_2764_; size_t v___x_2765_; uint8_t v___x_2766_; 
v___x_2764_ = lean_ptr_addr(v_body_2744_);
v___x_2765_ = lean_ptr_addr(v___x_2749_);
v___x_2766_ = lean_usize_dec_eq(v___x_2764_, v___x_2765_);
if (v___x_2766_ == 0)
{
lean_object* v___x_2767_; lean_object* v___x_2769_; 
lean_inc(v_declName_2741_);
lean_dec_ref_known(v_e_2720_, 4);
v___x_2767_ = l_Lean_Expr_letE___override(v_declName_2741_, v_a_2721_, v_a_2722_, v___x_2749_, v_nondep_2745_);
if (v_isShared_2740_ == 0)
{
lean_ctor_set(v___x_2739_, 0, v___x_2767_);
v___x_2769_ = v___x_2739_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2770_; 
v_reuseFailAlloc_2770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2770_, 0, v___x_2767_);
v___x_2769_ = v_reuseFailAlloc_2770_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
return v___x_2769_;
}
}
else
{
lean_object* v___x_2772_; 
lean_dec_ref(v___x_2749_);
lean_dec_ref(v_a_2722_);
lean_dec_ref(v_a_2721_);
if (v_isShared_2740_ == 0)
{
lean_ctor_set(v___x_2739_, 0, v_e_2720_);
v___x_2772_ = v___x_2739_;
goto v_reusejp_2771_;
}
else
{
lean_object* v_reuseFailAlloc_2773_; 
v_reuseFailAlloc_2773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2773_, 0, v_e_2720_);
v___x_2772_ = v_reuseFailAlloc_2773_;
goto v_reusejp_2771_;
}
v_reusejp_2771_:
{
return v___x_2772_;
}
}
}
}
}
}
else
{
lean_object* v___x_2776_; uint8_t v_isShared_2777_; uint8_t v_isSharedCheck_2783_; 
lean_dec_ref(v_x_2725_);
lean_dec_ref(v_a_2722_);
lean_dec_ref(v_a_2721_);
lean_dec_ref(v_e_2720_);
v_isSharedCheck_2783_ = !lean_is_exclusive(v___x_2736_);
if (v_isSharedCheck_2783_ == 0)
{
lean_object* v_unused_2784_; 
v_unused_2784_ = lean_ctor_get(v___x_2736_, 0);
lean_dec(v_unused_2784_);
v___x_2776_ = v___x_2736_;
v_isShared_2777_ = v_isSharedCheck_2783_;
goto v_resetjp_2775_;
}
else
{
lean_dec(v___x_2736_);
v___x_2776_ = lean_box(0);
v_isShared_2777_ = v_isSharedCheck_2783_;
goto v_resetjp_2775_;
}
v_resetjp_2775_:
{
lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2781_; 
v___x_2778_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3);
v___x_2779_ = l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(v___x_2778_);
if (v_isShared_2777_ == 0)
{
lean_ctor_set(v___x_2776_, 0, v___x_2779_);
v___x_2781_ = v___x_2776_;
goto v_reusejp_2780_;
}
else
{
lean_object* v_reuseFailAlloc_2782_; 
v_reuseFailAlloc_2782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2782_, 0, v___x_2779_);
v___x_2781_ = v_reuseFailAlloc_2782_;
goto v_reusejp_2780_;
}
v_reusejp_2780_:
{
return v___x_2781_;
}
}
}
}
else
{
lean_dec_ref(v_x_2725_);
lean_dec_ref(v_a_2722_);
lean_dec_ref(v_a_2721_);
lean_dec_ref(v_e_2720_);
return v___x_2736_;
}
}
else
{
lean_object* v___x_2785_; lean_object* v___x_2786_; 
lean_dec_ref(v_a_2722_);
lean_dec_ref(v_a_2721_);
lean_dec_ref(v_e_2720_);
v___x_2785_ = l_Lean_Expr_fvarId_x21(v_x_2725_);
v___x_2786_ = l_Lean_FVarId_getDecl___redArg(v___x_2785_, v___y_2729_, v___y_2731_, v___y_2732_);
if (lean_obj_tag(v___x_2786_) == 0)
{
lean_object* v_a_2787_; lean_object* v___x_2788_; 
v_a_2787_ = lean_ctor_get(v___x_2786_, 0);
lean_inc(v_a_2787_);
lean_dec_ref_known(v___x_2786_, 1);
v___x_2788_ = l_Lean_Meta_ExtractLets_addDecl___redArg(v_a_2787_, v_isLet_2723_, v___y_2726_, v___y_2728_);
if (lean_obj_tag(v___x_2788_) == 0)
{
lean_object* v___x_2789_; lean_object* v___x_2790_; 
lean_dec_ref_known(v___x_2788_, 1);
v___x_2789_ = lean_expr_instantiate1(v_b_2718_, v_x_2725_);
lean_dec_ref(v_x_2725_);
v___x_2790_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2717_, v___x_2789_, v_topLevel_2724_, v___y_2726_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_);
return v___x_2790_;
}
else
{
lean_object* v_a_2791_; lean_object* v___x_2793_; uint8_t v_isShared_2794_; uint8_t v_isSharedCheck_2798_; 
lean_dec_ref(v_x_2725_);
lean_dec(v_fvars_2717_);
v_a_2791_ = lean_ctor_get(v___x_2788_, 0);
v_isSharedCheck_2798_ = !lean_is_exclusive(v___x_2788_);
if (v_isSharedCheck_2798_ == 0)
{
v___x_2793_ = v___x_2788_;
v_isShared_2794_ = v_isSharedCheck_2798_;
goto v_resetjp_2792_;
}
else
{
lean_inc(v_a_2791_);
lean_dec(v___x_2788_);
v___x_2793_ = lean_box(0);
v_isShared_2794_ = v_isSharedCheck_2798_;
goto v_resetjp_2792_;
}
v_resetjp_2792_:
{
lean_object* v___x_2796_; 
if (v_isShared_2794_ == 0)
{
v___x_2796_ = v___x_2793_;
goto v_reusejp_2795_;
}
else
{
lean_object* v_reuseFailAlloc_2797_; 
v_reuseFailAlloc_2797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2797_, 0, v_a_2791_);
v___x_2796_ = v_reuseFailAlloc_2797_;
goto v_reusejp_2795_;
}
v_reusejp_2795_:
{
return v___x_2796_;
}
}
}
}
else
{
lean_object* v_a_2799_; lean_object* v___x_2801_; uint8_t v_isShared_2802_; uint8_t v_isSharedCheck_2806_; 
lean_dec_ref(v_x_2725_);
lean_dec(v_fvars_2717_);
v_a_2799_ = lean_ctor_get(v___x_2786_, 0);
v_isSharedCheck_2806_ = !lean_is_exclusive(v___x_2786_);
if (v_isSharedCheck_2806_ == 0)
{
v___x_2801_ = v___x_2786_;
v_isShared_2802_ = v_isSharedCheck_2806_;
goto v_resetjp_2800_;
}
else
{
lean_inc(v_a_2799_);
lean_dec(v___x_2786_);
v___x_2801_ = lean_box(0);
v_isShared_2802_ = v_isSharedCheck_2806_;
goto v_resetjp_2800_;
}
v_resetjp_2800_:
{
lean_object* v___x_2804_; 
if (v_isShared_2802_ == 0)
{
v___x_2804_ = v___x_2801_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2805_; 
v_reuseFailAlloc_2805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2805_, 0, v_a_2799_);
v___x_2804_ = v_reuseFailAlloc_2805_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
return v___x_2804_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___boxed(lean_object** _args){
lean_object* v_fst_2807_ = _args[0];
lean_object* v_fvars_2808_ = _args[1];
lean_object* v_b_2809_ = _args[2];
lean_object* v___x_2810_ = _args[3];
lean_object* v_e_2811_ = _args[4];
lean_object* v_a_2812_ = _args[5];
lean_object* v_a_2813_ = _args[6];
lean_object* v_isLet_2814_ = _args[7];
lean_object* v_topLevel_2815_ = _args[8];
lean_object* v_x_2816_ = _args[9];
lean_object* v___y_2817_ = _args[10];
lean_object* v___y_2818_ = _args[11];
lean_object* v___y_2819_ = _args[12];
lean_object* v___y_2820_ = _args[13];
lean_object* v___y_2821_ = _args[14];
lean_object* v___y_2822_ = _args[15];
lean_object* v___y_2823_ = _args[16];
lean_object* v___y_2824_ = _args[17];
_start:
{
uint8_t v_fst_42831__boxed_2825_; uint8_t v___x_42832__boxed_2826_; uint8_t v_isLet_boxed_2827_; uint8_t v_topLevel_boxed_2828_; lean_object* v_res_2829_; 
v_fst_42831__boxed_2825_ = lean_unbox(v_fst_2807_);
v___x_42832__boxed_2826_ = lean_unbox(v___x_2810_);
v_isLet_boxed_2827_ = lean_unbox(v_isLet_2814_);
v_topLevel_boxed_2828_ = lean_unbox(v_topLevel_2815_);
v_res_2829_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0(v_fst_42831__boxed_2825_, v_fvars_2808_, v_b_2809_, v___x_42832__boxed_2826_, v_e_2811_, v_a_2812_, v_a_2813_, v_isLet_boxed_2827_, v_topLevel_boxed_2828_, v_x_2816_, v___y_2817_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_, v___y_2822_, v___y_2823_);
lean_dec(v___y_2823_);
lean_dec_ref(v___y_2822_);
lean_dec(v___y_2821_);
lean_dec_ref(v___y_2820_);
lean_dec(v___y_2819_);
lean_dec(v___y_2818_);
lean_dec_ref(v___y_2817_);
lean_dec_ref(v_b_2809_);
return v_res_2829_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(lean_object* v_fvars_2830_, lean_object* v_e_2831_, uint8_t v_isLet_2832_, lean_object* v_n_2833_, lean_object* v_t_2834_, lean_object* v_v_2835_, lean_object* v_b_2836_, uint8_t v_topLevel_2837_, lean_object* v_a_2838_, lean_object* v_a_2839_, lean_object* v_a_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_, lean_object* v_a_2843_, lean_object* v_a_2844_){
_start:
{
lean_object* v___y_2847_; lean_object* v___y_2848_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; lean_object* v___y_2852_; lean_object* v___y_2853_; lean_object* v___y_2854_; uint8_t v___x_2860_; lean_object* v___x_2861_; 
v___x_2860_ = 0;
lean_inc(v_fvars_2830_);
v___x_2861_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2830_, v_t_2834_, v___x_2860_, v_a_2838_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_, v_a_2844_);
if (lean_obj_tag(v___x_2861_) == 0)
{
lean_object* v_a_2862_; lean_object* v___x_2863_; 
v_a_2862_ = lean_ctor_get(v___x_2861_, 0);
lean_inc(v_a_2862_);
lean_dec_ref_known(v___x_2861_, 1);
lean_inc(v_fvars_2830_);
v___x_2863_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2830_, v_v_2835_, v___x_2860_, v_a_2838_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_, v_a_2844_);
if (lean_obj_tag(v___x_2863_) == 0)
{
lean_object* v_a_2864_; lean_object* v___x_2866_; uint8_t v_isShared_2867_; uint8_t v_isSharedCheck_2975_; 
v_a_2864_ = lean_ctor_get(v___x_2863_, 0);
v_isSharedCheck_2975_ = !lean_is_exclusive(v___x_2863_);
if (v_isSharedCheck_2975_ == 0)
{
v___x_2866_ = v___x_2863_;
v_isShared_2867_ = v_isSharedCheck_2975_;
goto v_resetjp_2865_;
}
else
{
lean_inc(v_a_2864_);
lean_dec(v___x_2863_);
v___x_2866_ = lean_box(0);
v_isShared_2867_ = v_isSharedCheck_2975_;
goto v_resetjp_2865_;
}
v_resetjp_2865_:
{
lean_object* v___y_2904_; lean_object* v___y_2905_; lean_object* v___y_2906_; lean_object* v___y_2907_; lean_object* v___y_2908_; lean_object* v___y_2909_; lean_object* v___y_2910_; lean_object* v___y_2911_; lean_object* v___y_2912_; uint8_t v_descend_2915_; uint8_t v_underBinder_2916_; uint8_t v_usedOnly_2917_; uint8_t v_merge_2918_; uint8_t v_lift_2919_; lean_object* v___y_2921_; lean_object* v___y_2922_; lean_object* v___y_2923_; lean_object* v___y_2924_; lean_object* v___y_2925_; lean_object* v___y_2926_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; uint8_t v___y_2931_; lean_object* v___y_2932_; lean_object* v___y_2933_; lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; uint8_t v___y_2957_; 
v_descend_2915_ = lean_ctor_get_uint8(v_a_2838_, 3);
v_underBinder_2916_ = lean_ctor_get_uint8(v_a_2838_, 4);
v_usedOnly_2917_ = lean_ctor_get_uint8(v_a_2838_, 5);
v_merge_2918_ = lean_ctor_get_uint8(v_a_2838_, 6);
v_lift_2919_ = lean_ctor_get_uint8(v_a_2838_, 10);
if (v_usedOnly_2917_ == 0)
{
v___y_2957_ = v___x_2860_;
goto v___jp_2956_;
}
else
{
uint8_t v___x_2973_; 
v___x_2973_ = l_Lean_Expr_hasLooseBVars(v_b_2836_);
if (v___x_2973_ == 0)
{
lean_object* v___x_2974_; 
lean_del_object(v___x_2866_);
lean_dec(v_a_2864_);
lean_dec(v_a_2862_);
lean_dec(v_n_2833_);
lean_dec_ref(v_e_2831_);
v___x_2974_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2830_, v_b_2836_, v_topLevel_2837_, v_a_2838_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_, v_a_2844_);
return v___x_2974_;
}
else
{
v___y_2957_ = v___x_2860_;
goto v___jp_2956_;
}
}
v___jp_2868_:
{
if (lean_obj_tag(v_e_2831_) == 8)
{
lean_object* v_declName_2869_; lean_object* v_type_2870_; lean_object* v_value_2871_; lean_object* v_body_2872_; uint8_t v_nondep_2873_; size_t v___x_2874_; size_t v___x_2875_; uint8_t v___x_2876_; 
v_declName_2869_ = lean_ctor_get(v_e_2831_, 0);
v_type_2870_ = lean_ctor_get(v_e_2831_, 1);
v_value_2871_ = lean_ctor_get(v_e_2831_, 2);
v_body_2872_ = lean_ctor_get(v_e_2831_, 3);
v_nondep_2873_ = lean_ctor_get_uint8(v_e_2831_, sizeof(void*)*4 + 8);
v___x_2874_ = lean_ptr_addr(v_type_2870_);
v___x_2875_ = lean_ptr_addr(v_a_2862_);
v___x_2876_ = lean_usize_dec_eq(v___x_2874_, v___x_2875_);
if (v___x_2876_ == 0)
{
lean_object* v___x_2877_; lean_object* v___x_2879_; 
lean_inc(v_declName_2869_);
lean_dec_ref_known(v_e_2831_, 4);
v___x_2877_ = l_Lean_Expr_letE___override(v_declName_2869_, v_a_2862_, v_a_2864_, v_b_2836_, v_nondep_2873_);
if (v_isShared_2867_ == 0)
{
lean_ctor_set(v___x_2866_, 0, v___x_2877_);
v___x_2879_ = v___x_2866_;
goto v_reusejp_2878_;
}
else
{
lean_object* v_reuseFailAlloc_2880_; 
v_reuseFailAlloc_2880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2880_, 0, v___x_2877_);
v___x_2879_ = v_reuseFailAlloc_2880_;
goto v_reusejp_2878_;
}
v_reusejp_2878_:
{
return v___x_2879_;
}
}
else
{
size_t v___x_2881_; size_t v___x_2882_; uint8_t v___x_2883_; 
v___x_2881_ = lean_ptr_addr(v_value_2871_);
v___x_2882_ = lean_ptr_addr(v_a_2864_);
v___x_2883_ = lean_usize_dec_eq(v___x_2881_, v___x_2882_);
if (v___x_2883_ == 0)
{
lean_object* v___x_2884_; lean_object* v___x_2886_; 
lean_inc(v_declName_2869_);
lean_dec_ref_known(v_e_2831_, 4);
v___x_2884_ = l_Lean_Expr_letE___override(v_declName_2869_, v_a_2862_, v_a_2864_, v_b_2836_, v_nondep_2873_);
if (v_isShared_2867_ == 0)
{
lean_ctor_set(v___x_2866_, 0, v___x_2884_);
v___x_2886_ = v___x_2866_;
goto v_reusejp_2885_;
}
else
{
lean_object* v_reuseFailAlloc_2887_; 
v_reuseFailAlloc_2887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2887_, 0, v___x_2884_);
v___x_2886_ = v_reuseFailAlloc_2887_;
goto v_reusejp_2885_;
}
v_reusejp_2885_:
{
return v___x_2886_;
}
}
else
{
size_t v___x_2888_; size_t v___x_2889_; uint8_t v___x_2890_; 
v___x_2888_ = lean_ptr_addr(v_body_2872_);
v___x_2889_ = lean_ptr_addr(v_b_2836_);
v___x_2890_ = lean_usize_dec_eq(v___x_2888_, v___x_2889_);
if (v___x_2890_ == 0)
{
lean_object* v___x_2891_; lean_object* v___x_2893_; 
lean_inc(v_declName_2869_);
lean_dec_ref_known(v_e_2831_, 4);
v___x_2891_ = l_Lean_Expr_letE___override(v_declName_2869_, v_a_2862_, v_a_2864_, v_b_2836_, v_nondep_2873_);
if (v_isShared_2867_ == 0)
{
lean_ctor_set(v___x_2866_, 0, v___x_2891_);
v___x_2893_ = v___x_2866_;
goto v_reusejp_2892_;
}
else
{
lean_object* v_reuseFailAlloc_2894_; 
v_reuseFailAlloc_2894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2894_, 0, v___x_2891_);
v___x_2893_ = v_reuseFailAlloc_2894_;
goto v_reusejp_2892_;
}
v_reusejp_2892_:
{
return v___x_2893_;
}
}
else
{
lean_object* v___x_2896_; 
lean_dec(v_a_2864_);
lean_dec(v_a_2862_);
lean_dec_ref(v_b_2836_);
if (v_isShared_2867_ == 0)
{
lean_ctor_set(v___x_2866_, 0, v_e_2831_);
v___x_2896_ = v___x_2866_;
goto v_reusejp_2895_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v_e_2831_);
v___x_2896_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2895_;
}
v_reusejp_2895_:
{
return v___x_2896_;
}
}
}
}
}
else
{
lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2901_; 
lean_dec(v_a_2864_);
lean_dec(v_a_2862_);
lean_dec_ref(v_b_2836_);
lean_dec_ref(v_e_2831_);
v___x_2898_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3);
v___x_2899_ = l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(v___x_2898_);
if (v_isShared_2867_ == 0)
{
lean_ctor_set(v___x_2866_, 0, v___x_2899_);
v___x_2901_ = v___x_2866_;
goto v_reusejp_2900_;
}
else
{
lean_object* v_reuseFailAlloc_2902_; 
v_reuseFailAlloc_2902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2902_, 0, v___x_2899_);
v___x_2901_ = v_reuseFailAlloc_2902_;
goto v_reusejp_2900_;
}
v_reusejp_2900_:
{
return v___x_2901_;
}
}
}
v___jp_2903_:
{
uint8_t v___x_2913_; lean_object* v___x_2914_; 
v___x_2913_ = 0;
v___x_2914_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v___y_2906_, v_a_2862_, v_a_2864_, v___y_2909_, v___x_2860_, v___x_2913_, v___y_2908_, v___y_2911_, v___y_2910_, v___y_2912_, v___y_2905_, v___y_2907_, v___y_2904_);
return v___x_2914_;
}
v___jp_2920_:
{
if (v_underBinder_2916_ == 0)
{
lean_dec_ref(v___y_2925_);
lean_dec(v___y_2923_);
goto v___jp_2868_;
}
else
{
if (v_descend_2915_ == 0)
{
lean_dec_ref(v___y_2925_);
lean_dec(v___y_2923_);
goto v___jp_2868_;
}
else
{
lean_del_object(v___x_2866_);
lean_dec_ref(v_b_2836_);
lean_dec_ref(v_e_2831_);
v___y_2904_ = v___y_2921_;
v___y_2905_ = v___y_2922_;
v___y_2906_ = v___y_2923_;
v___y_2907_ = v___y_2924_;
v___y_2908_ = v___y_2926_;
v___y_2909_ = v___y_2925_;
v___y_2910_ = v___y_2928_;
v___y_2911_ = v___y_2927_;
v___y_2912_ = v___y_2929_;
goto v___jp_2903_;
}
}
}
v___jp_2930_:
{
lean_object* v___x_2939_; 
lean_inc(v_fvars_2830_);
v___x_2939_ = l_Lean_Meta_ExtractLets_isExtractableLet___redArg(v_fvars_2830_, v_n_2833_, v_a_2862_, v_a_2864_, v___y_2932_, v___y_2934_, v___y_2937_, v___y_2938_);
if (lean_obj_tag(v___x_2939_) == 0)
{
lean_object* v_a_2940_; lean_object* v_fst_2941_; lean_object* v_snd_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___f_2946_; uint8_t v___x_2947_; 
v_a_2940_ = lean_ctor_get(v___x_2939_, 0);
lean_inc(v_a_2940_);
lean_dec_ref_known(v___x_2939_, 1);
v_fst_2941_ = lean_ctor_get(v_a_2940_, 0);
lean_inc_n(v_fst_2941_, 2);
v_snd_2942_ = lean_ctor_get(v_a_2940_, 1);
lean_inc(v_snd_2942_);
lean_dec(v_a_2940_);
v___x_2943_ = lean_box(v___x_2860_);
v___x_2944_ = lean_box(v_isLet_2832_);
v___x_2945_ = lean_box(v_topLevel_2837_);
lean_inc(v_a_2864_);
lean_inc(v_a_2862_);
lean_inc_ref(v_e_2831_);
lean_inc_ref(v_b_2836_);
v___f_2946_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___boxed), 18, 9);
lean_closure_set(v___f_2946_, 0, v_fst_2941_);
lean_closure_set(v___f_2946_, 1, v_fvars_2830_);
lean_closure_set(v___f_2946_, 2, v_b_2836_);
lean_closure_set(v___f_2946_, 3, v___x_2943_);
lean_closure_set(v___f_2946_, 4, v_e_2831_);
lean_closure_set(v___f_2946_, 5, v_a_2862_);
lean_closure_set(v___f_2946_, 6, v_a_2864_);
lean_closure_set(v___f_2946_, 7, v___x_2944_);
lean_closure_set(v___f_2946_, 8, v___x_2945_);
v___x_2947_ = lean_unbox(v_fst_2941_);
lean_dec(v_fst_2941_);
if (v___x_2947_ == 0)
{
v___y_2921_ = v___y_2938_;
v___y_2922_ = v___y_2936_;
v___y_2923_ = v_snd_2942_;
v___y_2924_ = v___y_2937_;
v___y_2925_ = v___f_2946_;
v___y_2926_ = v___y_2932_;
v___y_2927_ = v___y_2933_;
v___y_2928_ = v___y_2934_;
v___y_2929_ = v___y_2935_;
goto v___jp_2920_;
}
else
{
if (v___y_2931_ == 0)
{
lean_del_object(v___x_2866_);
lean_dec_ref(v_b_2836_);
lean_dec_ref(v_e_2831_);
v___y_2904_ = v___y_2938_;
v___y_2905_ = v___y_2936_;
v___y_2906_ = v_snd_2942_;
v___y_2907_ = v___y_2937_;
v___y_2908_ = v___y_2932_;
v___y_2909_ = v___f_2946_;
v___y_2910_ = v___y_2934_;
v___y_2911_ = v___y_2933_;
v___y_2912_ = v___y_2935_;
goto v___jp_2903_;
}
else
{
v___y_2921_ = v___y_2938_;
v___y_2922_ = v___y_2936_;
v___y_2923_ = v_snd_2942_;
v___y_2924_ = v___y_2937_;
v___y_2925_ = v___f_2946_;
v___y_2926_ = v___y_2932_;
v___y_2927_ = v___y_2933_;
v___y_2928_ = v___y_2934_;
v___y_2929_ = v___y_2935_;
goto v___jp_2920_;
}
}
}
else
{
lean_object* v_a_2948_; lean_object* v___x_2950_; uint8_t v_isShared_2951_; uint8_t v_isSharedCheck_2955_; 
lean_del_object(v___x_2866_);
lean_dec(v_a_2864_);
lean_dec(v_a_2862_);
lean_dec_ref(v_b_2836_);
lean_dec_ref(v_e_2831_);
lean_dec(v_fvars_2830_);
v_a_2948_ = lean_ctor_get(v___x_2939_, 0);
v_isSharedCheck_2955_ = !lean_is_exclusive(v___x_2939_);
if (v_isSharedCheck_2955_ == 0)
{
v___x_2950_ = v___x_2939_;
v_isShared_2951_ = v_isSharedCheck_2955_;
goto v_resetjp_2949_;
}
else
{
lean_inc(v_a_2948_);
lean_dec(v___x_2939_);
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
v___jp_2956_:
{
if (v_merge_2918_ == 0)
{
v___y_2931_ = v___y_2957_;
v___y_2932_ = v_a_2838_;
v___y_2933_ = v_a_2839_;
v___y_2934_ = v_a_2840_;
v___y_2935_ = v_a_2841_;
v___y_2936_ = v_a_2842_;
v___y_2937_ = v_a_2843_;
v___y_2938_ = v_a_2844_;
goto v___jp_2930_;
}
else
{
lean_object* v___x_2958_; lean_object* v_valueMap_2959_; lean_object* v___x_2960_; 
v___x_2958_ = lean_st_ref_get(v_a_2840_);
v_valueMap_2959_ = lean_ctor_get(v___x_2958_, 2);
lean_inc_ref(v_valueMap_2959_);
lean_dec(v___x_2958_);
v___x_2960_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_valueMap_2959_, v_a_2864_);
lean_dec_ref(v_valueMap_2959_);
if (lean_obj_tag(v___x_2960_) == 1)
{
lean_del_object(v___x_2866_);
lean_dec(v_a_2864_);
lean_dec(v_a_2862_);
lean_dec(v_n_2833_);
lean_dec_ref(v_e_2831_);
if (v_isLet_2832_ == 0)
{
lean_object* v_val_2961_; 
v_val_2961_ = lean_ctor_get(v___x_2960_, 0);
lean_inc(v_val_2961_);
lean_dec_ref_known(v___x_2960_, 1);
v___y_2847_ = v_val_2961_;
v___y_2848_ = v_a_2838_;
v___y_2849_ = v_a_2839_;
v___y_2850_ = v_a_2840_;
v___y_2851_ = v_a_2841_;
v___y_2852_ = v_a_2842_;
v___y_2853_ = v_a_2843_;
v___y_2854_ = v_a_2844_;
goto v___jp_2846_;
}
else
{
if (v_lift_2919_ == 0)
{
lean_object* v_val_2962_; 
v_val_2962_ = lean_ctor_get(v___x_2960_, 0);
lean_inc(v_val_2962_);
lean_dec_ref_known(v___x_2960_, 1);
v___y_2847_ = v_val_2962_;
v___y_2848_ = v_a_2838_;
v___y_2849_ = v_a_2839_;
v___y_2850_ = v_a_2840_;
v___y_2851_ = v_a_2841_;
v___y_2852_ = v_a_2842_;
v___y_2853_ = v_a_2843_;
v___y_2854_ = v_a_2844_;
goto v___jp_2846_;
}
else
{
lean_object* v_val_2963_; lean_object* v___x_2964_; 
v_val_2963_ = lean_ctor_get(v___x_2960_, 0);
lean_inc(v_val_2963_);
lean_dec_ref_known(v___x_2960_, 1);
v___x_2964_ = l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_val_2963_, v_a_2840_);
if (lean_obj_tag(v___x_2964_) == 0)
{
lean_dec_ref_known(v___x_2964_, 1);
v___y_2847_ = v_val_2963_;
v___y_2848_ = v_a_2838_;
v___y_2849_ = v_a_2839_;
v___y_2850_ = v_a_2840_;
v___y_2851_ = v_a_2841_;
v___y_2852_ = v_a_2842_;
v___y_2853_ = v_a_2843_;
v___y_2854_ = v_a_2844_;
goto v___jp_2846_;
}
else
{
lean_object* v_a_2965_; lean_object* v___x_2967_; uint8_t v_isShared_2968_; uint8_t v_isSharedCheck_2972_; 
lean_dec(v_val_2963_);
lean_dec_ref(v_b_2836_);
lean_dec(v_fvars_2830_);
v_a_2965_ = lean_ctor_get(v___x_2964_, 0);
v_isSharedCheck_2972_ = !lean_is_exclusive(v___x_2964_);
if (v_isSharedCheck_2972_ == 0)
{
v___x_2967_ = v___x_2964_;
v_isShared_2968_ = v_isSharedCheck_2972_;
goto v_resetjp_2966_;
}
else
{
lean_inc(v_a_2965_);
lean_dec(v___x_2964_);
v___x_2967_ = lean_box(0);
v_isShared_2968_ = v_isSharedCheck_2972_;
goto v_resetjp_2966_;
}
v_resetjp_2966_:
{
lean_object* v___x_2970_; 
if (v_isShared_2968_ == 0)
{
v___x_2970_ = v___x_2967_;
goto v_reusejp_2969_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v_a_2965_);
v___x_2970_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2969_;
}
v_reusejp_2969_:
{
return v___x_2970_;
}
}
}
}
}
}
else
{
lean_dec(v___x_2960_);
v___y_2931_ = v___y_2957_;
v___y_2932_ = v_a_2838_;
v___y_2933_ = v_a_2839_;
v___y_2934_ = v_a_2840_;
v___y_2935_ = v_a_2841_;
v___y_2936_ = v_a_2842_;
v___y_2937_ = v_a_2843_;
v___y_2938_ = v_a_2844_;
goto v___jp_2930_;
}
}
}
}
}
else
{
lean_dec(v_a_2862_);
lean_dec_ref(v_b_2836_);
lean_dec(v_n_2833_);
lean_dec_ref(v_e_2831_);
lean_dec(v_fvars_2830_);
return v___x_2863_;
}
}
else
{
lean_dec_ref(v_b_2836_);
lean_dec_ref(v_v_2835_);
lean_dec(v_n_2833_);
lean_dec_ref(v_e_2831_);
lean_dec(v_fvars_2830_);
return v___x_2861_;
}
v___jp_2846_:
{
lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; 
lean_inc(v___y_2847_);
v___x_2855_ = l_Lean_Expr_fvar___override(v___y_2847_);
v___x_2856_ = lean_expr_instantiate1(v_b_2836_, v___x_2855_);
lean_dec_ref(v___x_2855_);
lean_dec_ref(v_b_2836_);
v___x_2857_ = lean_box(v_topLevel_2837_);
v___x_2858_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___boxed), 11, 3);
lean_closure_set(v___x_2858_, 0, v_fvars_2830_);
lean_closure_set(v___x_2858_, 1, v___x_2856_);
lean_closure_set(v___x_2858_, 2, v___x_2857_);
v___x_2859_ = l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v___y_2847_, v___x_2858_, v___y_2848_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_, v___y_2854_);
lean_dec(v___y_2847_);
return v___x_2859_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__2___boxed(lean_object* v_fvars_2976_, lean_object* v_struct_2977_, lean_object* v___y_2978_, lean_object* v_typeName_2979_, lean_object* v_idx_2980_, lean_object* v_e_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_){
_start:
{
uint8_t v___y_42607__boxed_2990_; lean_object* v_res_2991_; 
v___y_42607__boxed_2990_ = lean_unbox(v___y_2978_);
v_res_2991_ = l_Lean_Meta_ExtractLets_extractCore___lam__2(v_fvars_2976_, v_struct_2977_, v___y_42607__boxed_2990_, v_typeName_2979_, v_idx_2980_, v_e_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_, v___y_2988_);
lean_dec(v___y_2988_);
lean_dec_ref(v___y_2987_);
lean_dec(v___y_2986_);
lean_dec_ref(v___y_2985_);
lean_dec(v___y_2984_);
lean_dec(v___y_2983_);
lean_dec_ref(v___y_2982_);
return v_res_2991_;
}
}
static lean_object* _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4(void){
_start:
{
lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; 
v___x_2995_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__3));
v___x_2996_ = lean_unsigned_to_nat(75u);
v___x_2997_ = lean_unsigned_to_nat(229u);
v___x_2998_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__2));
v___x_2999_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__1));
v___x_3000_ = l_mkPanicMessageWithDecl(v___x_2999_, v___x_2998_, v___x_2997_, v___x_2996_, v___x_2995_);
return v___x_3000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3(uint8_t v_descend_3001_, lean_object* v_e_3002_, lean_object* v_fvars_3003_, uint8_t v___x_3004_, uint8_t v_topLevel_3005_, uint8_t v___y_3006_, lean_object* v_____r_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_){
_start:
{
lean_object* v_k_3017_; 
switch(lean_obj_tag(v_e_3002_))
{
case 5:
{
lean_object* v___x_3020_; lean_object* v_dummy_3021_; lean_object* v_nargs_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; 
v___x_3020_ = l_Lean_Expr_getAppFn(v_e_3002_);
v_dummy_3021_ = lean_obj_once(&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0, &l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0_once, _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0);
v_nargs_3022_ = l_Lean_Expr_getAppNumArgs(v_e_3002_);
lean_inc(v_nargs_3022_);
v___x_3023_ = lean_mk_array(v_nargs_3022_, v_dummy_3021_);
v___x_3024_ = lean_unsigned_to_nat(1u);
v___x_3025_ = lean_nat_sub(v_nargs_3022_, v___x_3024_);
lean_dec(v_nargs_3022_);
lean_inc_ref(v_e_3002_);
v___x_3026_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_3002_, v___x_3023_, v___x_3025_);
v___x_3027_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp___boxed), 11, 3);
lean_closure_set(v___x_3027_, 0, v_fvars_3003_);
lean_closure_set(v___x_3027_, 1, v___x_3020_);
lean_closure_set(v___x_3027_, 2, v___x_3026_);
v_k_3017_ = v___x_3027_;
goto v___jp_3016_;
}
case 6:
{
lean_object* v_binderName_3028_; lean_object* v_binderType_3029_; lean_object* v_body_3030_; uint8_t v_binderInfo_3031_; lean_object* v___x_3032_; lean_object* v___f_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; 
v_binderName_3028_ = lean_ctor_get(v_e_3002_, 0);
v_binderType_3029_ = lean_ctor_get(v_e_3002_, 1);
v_body_3030_ = lean_ctor_get(v_e_3002_, 2);
v_binderInfo_3031_ = lean_ctor_get_uint8(v_e_3002_, sizeof(void*)*3 + 8);
v___x_3032_ = lean_box(v_binderInfo_3031_);
lean_inc_ref(v_e_3002_);
lean_inc_ref_n(v_body_3030_, 2);
lean_inc_n(v_binderName_3028_, 2);
lean_inc_ref_n(v_binderType_3029_, 2);
v___f_3033_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__0___boxed), 7, 5);
lean_closure_set(v___f_3033_, 0, v_binderType_3029_);
lean_closure_set(v___f_3033_, 1, v_binderName_3028_);
lean_closure_set(v___f_3033_, 2, v___x_3032_);
lean_closure_set(v___f_3033_, 3, v_body_3030_);
lean_closure_set(v___f_3033_, 4, v_e_3002_);
v___x_3034_ = lean_box(v_binderInfo_3031_);
v___x_3035_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed), 14, 6);
lean_closure_set(v___x_3035_, 0, v_fvars_3003_);
lean_closure_set(v___x_3035_, 1, v_binderName_3028_);
lean_closure_set(v___x_3035_, 2, v_binderType_3029_);
lean_closure_set(v___x_3035_, 3, v_body_3030_);
lean_closure_set(v___x_3035_, 4, v___x_3034_);
lean_closure_set(v___x_3035_, 5, v___f_3033_);
v_k_3017_ = v___x_3035_;
goto v___jp_3016_;
}
case 7:
{
lean_object* v_binderName_3036_; lean_object* v_binderType_3037_; lean_object* v_body_3038_; uint8_t v_binderInfo_3039_; lean_object* v___x_3040_; lean_object* v___f_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; 
v_binderName_3036_ = lean_ctor_get(v_e_3002_, 0);
v_binderType_3037_ = lean_ctor_get(v_e_3002_, 1);
v_body_3038_ = lean_ctor_get(v_e_3002_, 2);
v_binderInfo_3039_ = lean_ctor_get_uint8(v_e_3002_, sizeof(void*)*3 + 8);
v___x_3040_ = lean_box(v_binderInfo_3039_);
lean_inc_ref(v_e_3002_);
lean_inc_ref_n(v_body_3038_, 2);
lean_inc_n(v_binderName_3036_, 2);
lean_inc_ref_n(v_binderType_3037_, 2);
v___f_3041_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__1___boxed), 7, 5);
lean_closure_set(v___f_3041_, 0, v_binderType_3037_);
lean_closure_set(v___f_3041_, 1, v_binderName_3036_);
lean_closure_set(v___f_3041_, 2, v___x_3040_);
lean_closure_set(v___f_3041_, 3, v_body_3038_);
lean_closure_set(v___f_3041_, 4, v_e_3002_);
v___x_3042_ = lean_box(v_binderInfo_3039_);
v___x_3043_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed), 14, 6);
lean_closure_set(v___x_3043_, 0, v_fvars_3003_);
lean_closure_set(v___x_3043_, 1, v_binderName_3036_);
lean_closure_set(v___x_3043_, 2, v_binderType_3037_);
lean_closure_set(v___x_3043_, 3, v_body_3038_);
lean_closure_set(v___x_3043_, 4, v___x_3042_);
lean_closure_set(v___x_3043_, 5, v___f_3041_);
v_k_3017_ = v___x_3043_;
goto v___jp_3016_;
}
case 8:
{
uint8_t v_nondep_3044_; 
v_nondep_3044_ = lean_ctor_get_uint8(v_e_3002_, sizeof(void*)*4 + 8);
if (v_nondep_3044_ == 0)
{
lean_object* v_declName_3045_; lean_object* v_type_3046_; lean_object* v_value_3047_; lean_object* v_body_3048_; lean_object* v___x_3049_; 
v_declName_3045_ = lean_ctor_get(v_e_3002_, 0);
lean_inc(v_declName_3045_);
v_type_3046_ = lean_ctor_get(v_e_3002_, 1);
lean_inc_ref(v_type_3046_);
v_value_3047_ = lean_ctor_get(v_e_3002_, 2);
lean_inc_ref(v_value_3047_);
v_body_3048_ = lean_ctor_get(v_e_3002_, 3);
lean_inc_ref(v_body_3048_);
v___x_3049_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_3003_, v_e_3002_, v___x_3004_, v_declName_3045_, v_type_3046_, v_value_3047_, v_body_3048_, v_topLevel_3005_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_);
return v___x_3049_;
}
else
{
lean_object* v_declName_3050_; lean_object* v_type_3051_; lean_object* v_value_3052_; lean_object* v_body_3053_; lean_object* v___x_3054_; 
v_declName_3050_ = lean_ctor_get(v_e_3002_, 0);
lean_inc(v_declName_3050_);
v_type_3051_ = lean_ctor_get(v_e_3002_, 1);
lean_inc_ref(v_type_3051_);
v_value_3052_ = lean_ctor_get(v_e_3002_, 2);
lean_inc_ref(v_value_3052_);
v_body_3053_ = lean_ctor_get(v_e_3002_, 3);
lean_inc_ref(v_body_3053_);
v___x_3054_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_3003_, v_e_3002_, v___y_3006_, v_declName_3050_, v_type_3051_, v_value_3052_, v_body_3053_, v_topLevel_3005_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_);
return v___x_3054_;
}
}
case 10:
{
lean_object* v_data_3055_; lean_object* v_expr_3056_; lean_object* v___x_3057_; 
v_data_3055_ = lean_ctor_get(v_e_3002_, 0);
v_expr_3056_ = lean_ctor_get(v_e_3002_, 1);
lean_inc_ref(v_expr_3056_);
v___x_3057_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_3003_, v_expr_3056_, v_topLevel_3005_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_);
if (lean_obj_tag(v___x_3057_) == 0)
{
lean_object* v_a_3058_; lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3072_; 
v_a_3058_ = lean_ctor_get(v___x_3057_, 0);
v_isSharedCheck_3072_ = !lean_is_exclusive(v___x_3057_);
if (v_isSharedCheck_3072_ == 0)
{
v___x_3060_ = v___x_3057_;
v_isShared_3061_ = v_isSharedCheck_3072_;
goto v_resetjp_3059_;
}
else
{
lean_inc(v_a_3058_);
lean_dec(v___x_3057_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3072_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
size_t v___x_3062_; size_t v___x_3063_; uint8_t v___x_3064_; 
v___x_3062_ = lean_ptr_addr(v_expr_3056_);
v___x_3063_ = lean_ptr_addr(v_a_3058_);
v___x_3064_ = lean_usize_dec_eq(v___x_3062_, v___x_3063_);
if (v___x_3064_ == 0)
{
lean_object* v___x_3065_; lean_object* v___x_3067_; 
lean_inc(v_data_3055_);
lean_dec_ref_known(v_e_3002_, 2);
v___x_3065_ = l_Lean_Expr_mdata___override(v_data_3055_, v_a_3058_);
if (v_isShared_3061_ == 0)
{
lean_ctor_set(v___x_3060_, 0, v___x_3065_);
v___x_3067_ = v___x_3060_;
goto v_reusejp_3066_;
}
else
{
lean_object* v_reuseFailAlloc_3068_; 
v_reuseFailAlloc_3068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3068_, 0, v___x_3065_);
v___x_3067_ = v_reuseFailAlloc_3068_;
goto v_reusejp_3066_;
}
v_reusejp_3066_:
{
return v___x_3067_;
}
}
else
{
lean_object* v___x_3070_; 
lean_dec(v_a_3058_);
if (v_isShared_3061_ == 0)
{
lean_ctor_set(v___x_3060_, 0, v_e_3002_);
v___x_3070_ = v___x_3060_;
goto v_reusejp_3069_;
}
else
{
lean_object* v_reuseFailAlloc_3071_; 
v_reuseFailAlloc_3071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3071_, 0, v_e_3002_);
v___x_3070_ = v_reuseFailAlloc_3071_;
goto v_reusejp_3069_;
}
v_reusejp_3069_:
{
return v___x_3070_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3002_, 2);
return v___x_3057_;
}
}
case 11:
{
lean_object* v_typeName_3073_; lean_object* v_idx_3074_; lean_object* v_struct_3075_; lean_object* v___x_3076_; lean_object* v___f_3077_; 
v_typeName_3073_ = lean_ctor_get(v_e_3002_, 0);
v_idx_3074_ = lean_ctor_get(v_e_3002_, 1);
v_struct_3075_ = lean_ctor_get(v_e_3002_, 2);
v___x_3076_ = lean_box(v___y_3006_);
lean_inc_ref(v_e_3002_);
lean_inc(v_idx_3074_);
lean_inc(v_typeName_3073_);
lean_inc_ref(v_struct_3075_);
v___f_3077_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__2___boxed), 14, 6);
lean_closure_set(v___f_3077_, 0, v_fvars_3003_);
lean_closure_set(v___f_3077_, 1, v_struct_3075_);
lean_closure_set(v___f_3077_, 2, v___x_3076_);
lean_closure_set(v___f_3077_, 3, v_typeName_3073_);
lean_closure_set(v___f_3077_, 4, v_idx_3074_);
lean_closure_set(v___f_3077_, 5, v_e_3002_);
v_k_3017_ = v___f_3077_;
goto v___jp_3016_;
}
default: 
{
lean_object* v___x_3078_; lean_object* v___x_3079_; 
lean_dec(v_fvars_3003_);
lean_dec_ref(v_e_3002_);
v___x_3078_ = lean_obj_once(&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4, &l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4_once, _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4);
v___x_3079_ = l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(v___x_3078_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_);
return v___x_3079_;
}
}
v___jp_3016_:
{
if (v_descend_3001_ == 0)
{
lean_object* v___x_3018_; 
lean_dec_ref(v_k_3017_);
v___x_3018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3018_, 0, v_e_3002_);
return v___x_3018_;
}
else
{
lean_object* v___x_3019_; 
lean_dec_ref(v_e_3002_);
lean_inc(v___y_3014_);
lean_inc_ref(v___y_3013_);
lean_inc(v___y_3012_);
lean_inc_ref(v___y_3011_);
lean_inc(v___y_3010_);
lean_inc(v___y_3009_);
lean_inc_ref(v___y_3008_);
v___x_3019_ = lean_apply_8(v_k_3017_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_, lean_box(0));
return v___x_3019_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___boxed(lean_object* v_descend_3080_, lean_object* v_e_3081_, lean_object* v_fvars_3082_, lean_object* v___x_3083_, lean_object* v_topLevel_3084_, lean_object* v___y_3085_, lean_object* v_____r_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_){
_start:
{
uint8_t v_descend_boxed_3095_; uint8_t v___x_42760__boxed_3096_; uint8_t v_topLevel_boxed_3097_; uint8_t v___y_42761__boxed_3098_; lean_object* v_res_3099_; 
v_descend_boxed_3095_ = lean_unbox(v_descend_3080_);
v___x_42760__boxed_3096_ = lean_unbox(v___x_3083_);
v_topLevel_boxed_3097_ = lean_unbox(v_topLevel_3084_);
v___y_42761__boxed_3098_ = lean_unbox(v___y_3085_);
v_res_3099_ = l_Lean_Meta_ExtractLets_extractCore___lam__3(v_descend_boxed_3095_, v_e_3081_, v_fvars_3082_, v___x_42760__boxed_3096_, v_topLevel_boxed_3097_, v___y_42761__boxed_3098_, v_____r_3086_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_, v___y_3091_, v___y_3092_, v___y_3093_);
lean_dec(v___y_3093_);
lean_dec_ref(v___y_3092_);
lean_dec(v___y_3091_);
lean_dec_ref(v___y_3090_);
lean_dec(v___y_3089_);
lean_dec(v___y_3088_);
lean_dec_ref(v___y_3087_);
return v_res_3099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore(lean_object* v_fvars_3100_, lean_object* v_e_3101_, uint8_t v_topLevel_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_){
_start:
{
lean_object* v___y_3112_; lean_object* v_a_3113_; lean_object* v___y_3119_; lean_object* v___y_3120_; lean_object* v___y_3123_; lean_object* v___y_3124_; uint8_t v___x_3127_; 
v___x_3127_ = l_Lean_Expr_isAtomic(v_e_3101_);
if (v___x_3127_ == 0)
{
uint8_t v_proofs_3128_; uint8_t v_types_3129_; uint8_t v_descend_3130_; lean_object* v___y_3132_; lean_object* v___y_3133_; uint8_t v___y_3150_; 
v_proofs_3128_ = lean_ctor_get_uint8(v_a_3103_, 0);
v_types_3129_ = lean_ctor_get_uint8(v_a_3103_, 1);
v_descend_3130_ = lean_ctor_get_uint8(v_a_3103_, 3);
if (v_descend_3130_ == 0)
{
if (v_topLevel_3102_ == 0)
{
lean_object* v___x_3173_; 
lean_dec(v_fvars_3100_);
v___x_3173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3173_, 0, v_e_3101_);
return v___x_3173_;
}
else
{
v___y_3150_ = v___x_3127_;
goto v___jp_3149_;
}
}
else
{
v___y_3150_ = v___x_3127_;
goto v___jp_3149_;
}
v___jp_3131_:
{
if (v_proofs_3128_ == 0)
{
lean_object* v___x_3134_; 
lean_inc_ref(v_e_3101_);
v___x_3134_ = l_Lean_Meta_isProof(v_e_3101_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_);
if (lean_obj_tag(v___x_3134_) == 0)
{
lean_object* v_a_3135_; uint8_t v___x_3136_; 
v_a_3135_ = lean_ctor_get(v___x_3134_, 0);
lean_inc(v_a_3135_);
lean_dec_ref_known(v___x_3134_, 1);
v___x_3136_ = lean_unbox(v_a_3135_);
lean_dec(v_a_3135_);
if (v___x_3136_ == 0)
{
lean_object* v___x_3137_; lean_object* v___x_3138_; 
lean_dec_ref(v_e_3101_);
v___x_3137_ = lean_box(0);
lean_inc(v_a_3109_);
lean_inc_ref(v_a_3108_);
lean_inc(v_a_3107_);
lean_inc_ref(v_a_3106_);
lean_inc(v_a_3105_);
lean_inc(v_a_3104_);
lean_inc_ref(v_a_3103_);
v___x_3138_ = lean_apply_9(v___y_3133_, v___x_3137_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, lean_box(0));
v___y_3119_ = v___y_3132_;
v___y_3120_ = v___x_3138_;
goto v___jp_3118_;
}
else
{
lean_dec_ref(v___y_3133_);
v___y_3112_ = v___y_3132_;
v_a_3113_ = v_e_3101_;
goto v___jp_3111_;
}
}
else
{
lean_object* v_a_3139_; lean_object* v___x_3141_; uint8_t v_isShared_3142_; uint8_t v_isSharedCheck_3146_; 
lean_dec_ref(v___y_3133_);
lean_dec_ref(v___y_3132_);
lean_dec_ref(v_e_3101_);
v_a_3139_ = lean_ctor_get(v___x_3134_, 0);
v_isSharedCheck_3146_ = !lean_is_exclusive(v___x_3134_);
if (v_isSharedCheck_3146_ == 0)
{
v___x_3141_ = v___x_3134_;
v_isShared_3142_ = v_isSharedCheck_3146_;
goto v_resetjp_3140_;
}
else
{
lean_inc(v_a_3139_);
lean_dec(v___x_3134_);
v___x_3141_ = lean_box(0);
v_isShared_3142_ = v_isSharedCheck_3146_;
goto v_resetjp_3140_;
}
v_resetjp_3140_:
{
lean_object* v___x_3144_; 
if (v_isShared_3142_ == 0)
{
v___x_3144_ = v___x_3141_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3145_; 
v_reuseFailAlloc_3145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3145_, 0, v_a_3139_);
v___x_3144_ = v_reuseFailAlloc_3145_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
return v___x_3144_;
}
}
}
}
else
{
lean_object* v___x_3147_; lean_object* v___x_3148_; 
lean_dec_ref(v_e_3101_);
v___x_3147_ = lean_box(0);
lean_inc(v_a_3109_);
lean_inc_ref(v_a_3108_);
lean_inc(v_a_3107_);
lean_inc_ref(v_a_3106_);
lean_inc(v_a_3105_);
lean_inc(v_a_3104_);
lean_inc_ref(v_a_3103_);
v___x_3148_ = lean_apply_9(v___y_3133_, v___x_3147_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, lean_box(0));
v___y_3119_ = v___y_3132_;
v___y_3120_ = v___x_3148_;
goto v___jp_3118_;
}
}
v___jp_3149_:
{
lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; 
v___x_3151_ = lean_box(v_topLevel_3102_);
lean_inc_ref(v_e_3101_);
v___x_3152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3152_, 0, v___x_3151_);
lean_ctor_set(v___x_3152_, 1, v_e_3101_);
v___x_3153_ = lean_st_ref_get(v_a_3104_);
v___x_3154_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v___x_3153_, v___x_3152_);
lean_dec(v___x_3153_);
if (lean_obj_tag(v___x_3154_) == 0)
{
uint8_t v___x_3155_; 
v___x_3155_ = l_Lean_Meta_ExtractLets_containsLet(v_e_3101_);
if (v___x_3155_ == 0)
{
lean_dec(v_fvars_3100_);
v___y_3112_ = v___x_3152_;
v_a_3113_ = v_e_3101_;
goto v___jp_3111_;
}
else
{
lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___f_3160_; lean_object* v___x_3161_; lean_object* v___f_3162_; 
v___x_3156_ = lean_box(v_descend_3130_);
v___x_3157_ = lean_box(v___x_3155_);
v___x_3158_ = lean_box(v_topLevel_3102_);
v___x_3159_ = lean_box(v___y_3150_);
lean_inc_ref_n(v_e_3101_, 2);
v___f_3160_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___boxed), 15, 6);
lean_closure_set(v___f_3160_, 0, v___x_3156_);
lean_closure_set(v___f_3160_, 1, v_e_3101_);
lean_closure_set(v___f_3160_, 2, v_fvars_3100_);
lean_closure_set(v___f_3160_, 3, v___x_3157_);
lean_closure_set(v___f_3160_, 4, v___x_3158_);
lean_closure_set(v___f_3160_, 5, v___x_3159_);
v___x_3161_ = lean_box(v_types_3129_);
lean_inc_ref(v___f_3160_);
v___f_3162_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__4___boxed), 12, 3);
lean_closure_set(v___f_3162_, 0, v___x_3161_);
lean_closure_set(v___f_3162_, 1, v_e_3101_);
lean_closure_set(v___f_3162_, 2, v___f_3160_);
if (v_topLevel_3102_ == 0)
{
lean_dec_ref(v___f_3160_);
v___y_3132_ = v___x_3152_;
v___y_3133_ = v___f_3162_;
goto v___jp_3131_;
}
else
{
uint8_t v___x_3163_; 
v___x_3163_ = l_Lean_Expr_isLet(v_e_3101_);
if (v___x_3163_ == 0)
{
uint8_t v___x_3164_; 
v___x_3164_ = l_Lean_Expr_isMData(v_e_3101_);
if (v___x_3164_ == 0)
{
lean_dec_ref(v___f_3160_);
v___y_3132_ = v___x_3152_;
v___y_3133_ = v___f_3162_;
goto v___jp_3131_;
}
else
{
lean_dec_ref(v___f_3162_);
lean_dec_ref(v_e_3101_);
v___y_3123_ = v___x_3152_;
v___y_3124_ = v___f_3160_;
goto v___jp_3122_;
}
}
else
{
lean_dec_ref(v___f_3162_);
lean_dec_ref(v_e_3101_);
v___y_3123_ = v___x_3152_;
v___y_3124_ = v___f_3160_;
goto v___jp_3122_;
}
}
}
}
else
{
lean_object* v_val_3165_; lean_object* v___x_3167_; uint8_t v_isShared_3168_; uint8_t v_isSharedCheck_3172_; 
lean_dec_ref_known(v___x_3152_, 2);
lean_dec_ref(v_e_3101_);
lean_dec(v_fvars_3100_);
v_val_3165_ = lean_ctor_get(v___x_3154_, 0);
v_isSharedCheck_3172_ = !lean_is_exclusive(v___x_3154_);
if (v_isSharedCheck_3172_ == 0)
{
v___x_3167_ = v___x_3154_;
v_isShared_3168_ = v_isSharedCheck_3172_;
goto v_resetjp_3166_;
}
else
{
lean_inc(v_val_3165_);
lean_dec(v___x_3154_);
v___x_3167_ = lean_box(0);
v_isShared_3168_ = v_isSharedCheck_3172_;
goto v_resetjp_3166_;
}
v_resetjp_3166_:
{
lean_object* v___x_3170_; 
if (v_isShared_3168_ == 0)
{
lean_ctor_set_tag(v___x_3167_, 0);
v___x_3170_ = v___x_3167_;
goto v_reusejp_3169_;
}
else
{
lean_object* v_reuseFailAlloc_3171_; 
v_reuseFailAlloc_3171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3171_, 0, v_val_3165_);
v___x_3170_ = v_reuseFailAlloc_3171_;
goto v_reusejp_3169_;
}
v_reusejp_3169_:
{
return v___x_3170_;
}
}
}
}
}
else
{
lean_object* v___x_3174_; 
lean_dec(v_fvars_3100_);
v___x_3174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3174_, 0, v_e_3101_);
return v___x_3174_;
}
v___jp_3111_:
{
lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; 
v___x_3114_ = lean_st_ref_take(v_a_3104_);
lean_inc_ref(v_a_3113_);
v___x_3115_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(v___x_3114_, v___y_3112_, v_a_3113_);
v___x_3116_ = lean_st_ref_put(v_a_3104_, v___x_3115_);
v___x_3117_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3117_, 0, v_a_3113_);
return v___x_3117_;
}
v___jp_3118_:
{
if (lean_obj_tag(v___y_3120_) == 0)
{
lean_object* v_a_3121_; 
v_a_3121_ = lean_ctor_get(v___y_3120_, 0);
lean_inc(v_a_3121_);
lean_dec_ref_known(v___y_3120_, 1);
v___y_3112_ = v___y_3119_;
v_a_3113_ = v_a_3121_;
goto v___jp_3111_;
}
else
{
lean_dec_ref(v___y_3119_);
return v___y_3120_;
}
}
v___jp_3122_:
{
lean_object* v___x_3125_; lean_object* v___x_3126_; 
v___x_3125_ = lean_box(0);
lean_inc(v_a_3109_);
lean_inc_ref(v_a_3108_);
lean_inc(v_a_3107_);
lean_inc_ref(v_a_3106_);
lean_inc(v_a_3105_);
lean_inc(v_a_3104_);
lean_inc_ref(v_a_3103_);
v___x_3126_ = lean_apply_9(v___y_3124_, v___x_3125_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, lean_box(0));
v___y_3119_ = v___y_3123_;
v___y_3120_ = v___x_3126_;
goto v___jp_3118_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__2(lean_object* v_fvars_3175_, lean_object* v_struct_3176_, uint8_t v___y_3177_, lean_object* v_typeName_3178_, lean_object* v_idx_3179_, lean_object* v_e_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_){
_start:
{
lean_object* v___x_3189_; 
lean_inc_ref(v_struct_3176_);
v___x_3189_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_3175_, v_struct_3176_, v___y_3177_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_);
if (lean_obj_tag(v___x_3189_) == 0)
{
lean_object* v_a_3190_; lean_object* v___x_3192_; uint8_t v_isShared_3193_; uint8_t v_isSharedCheck_3204_; 
v_a_3190_ = lean_ctor_get(v___x_3189_, 0);
v_isSharedCheck_3204_ = !lean_is_exclusive(v___x_3189_);
if (v_isSharedCheck_3204_ == 0)
{
v___x_3192_ = v___x_3189_;
v_isShared_3193_ = v_isSharedCheck_3204_;
goto v_resetjp_3191_;
}
else
{
lean_inc(v_a_3190_);
lean_dec(v___x_3189_);
v___x_3192_ = lean_box(0);
v_isShared_3193_ = v_isSharedCheck_3204_;
goto v_resetjp_3191_;
}
v_resetjp_3191_:
{
size_t v___x_3194_; size_t v___x_3195_; uint8_t v___x_3196_; 
v___x_3194_ = lean_ptr_addr(v_struct_3176_);
lean_dec_ref(v_struct_3176_);
v___x_3195_ = lean_ptr_addr(v_a_3190_);
v___x_3196_ = lean_usize_dec_eq(v___x_3194_, v___x_3195_);
if (v___x_3196_ == 0)
{
lean_object* v___x_3197_; lean_object* v___x_3199_; 
lean_dec_ref(v_e_3180_);
v___x_3197_ = l_Lean_Expr_proj___override(v_typeName_3178_, v_idx_3179_, v_a_3190_);
if (v_isShared_3193_ == 0)
{
lean_ctor_set(v___x_3192_, 0, v___x_3197_);
v___x_3199_ = v___x_3192_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v___x_3197_);
v___x_3199_ = v_reuseFailAlloc_3200_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
return v___x_3199_;
}
}
else
{
lean_object* v___x_3202_; 
lean_dec(v_a_3190_);
lean_dec(v_idx_3179_);
lean_dec(v_typeName_3178_);
if (v_isShared_3193_ == 0)
{
lean_ctor_set(v___x_3192_, 0, v_e_3180_);
v___x_3202_ = v___x_3192_;
goto v_reusejp_3201_;
}
else
{
lean_object* v_reuseFailAlloc_3203_; 
v_reuseFailAlloc_3203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3203_, 0, v_e_3180_);
v___x_3202_ = v_reuseFailAlloc_3203_;
goto v_reusejp_3201_;
}
v_reusejp_3201_:
{
return v___x_3202_;
}
}
}
}
else
{
lean_dec_ref(v_e_3180_);
lean_dec(v_idx_3179_);
lean_dec(v_typeName_3178_);
lean_dec_ref(v_struct_3176_);
return v___x_3189_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7___boxed(lean_object* v_fvars_3205_, lean_object* v_sz_3206_, lean_object* v_i_3207_, lean_object* v_bs_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_){
_start:
{
size_t v_sz_boxed_3217_; size_t v_i_boxed_3218_; lean_object* v_res_3219_; 
v_sz_boxed_3217_ = lean_unbox_usize(v_sz_3206_);
lean_dec(v_sz_3206_);
v_i_boxed_3218_ = lean_unbox_usize(v_i_3207_);
lean_dec(v_i_3207_);
v_res_3219_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(v_fvars_3205_, v_sz_boxed_3217_, v_i_boxed_3218_, v_bs_3208_, v___y_3209_, v___y_3210_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
lean_dec(v___y_3215_);
lean_dec_ref(v___y_3214_);
lean_dec(v___y_3213_);
lean_dec_ref(v___y_3212_);
lean_dec(v___y_3211_);
lean_dec(v___y_3210_);
lean_dec_ref(v___y_3209_);
return v_res_3219_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg___boxed(lean_object* v_upperBound_3220_, lean_object* v_fst_3221_, lean_object* v_fvars_3222_, lean_object* v_a_3223_, lean_object* v_b_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_){
_start:
{
lean_object* v_res_3233_; 
v_res_3233_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(v_upperBound_3220_, v_fst_3221_, v_fvars_3222_, v_a_3223_, v_b_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_);
lean_dec(v___y_3231_);
lean_dec_ref(v___y_3230_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec(v___y_3226_);
lean_dec_ref(v___y_3225_);
lean_dec_ref(v_fst_3221_);
lean_dec(v_upperBound_3220_);
return v_res_3233_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___boxed(lean_object* v_fvars_3234_, lean_object* v_e_3235_, lean_object* v_isLet_3236_, lean_object* v_n_3237_, lean_object* v_t_3238_, lean_object* v_v_3239_, lean_object* v_b_3240_, lean_object* v_topLevel_3241_, lean_object* v_a_3242_, lean_object* v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_, lean_object* v_a_3247_, lean_object* v_a_3248_, lean_object* v_a_3249_){
_start:
{
uint8_t v_isLet_boxed_3250_; uint8_t v_topLevel_boxed_3251_; lean_object* v_res_3252_; 
v_isLet_boxed_3250_ = lean_unbox(v_isLet_3236_);
v_topLevel_boxed_3251_ = lean_unbox(v_topLevel_3241_);
v_res_3252_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_3234_, v_e_3235_, v_isLet_boxed_3250_, v_n_3237_, v_t_3238_, v_v_3239_, v_b_3240_, v_topLevel_boxed_3251_, v_a_3242_, v_a_3243_, v_a_3244_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_);
lean_dec(v_a_3248_);
lean_dec_ref(v_a_3247_);
lean_dec(v_a_3246_);
lean_dec_ref(v_a_3245_);
lean_dec(v_a_3244_);
lean_dec(v_a_3243_);
lean_dec_ref(v_a_3242_);
return v_res_3252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10(lean_object* v_00_u03b1_3253_, lean_object* v_name_3254_, lean_object* v_type_3255_, lean_object* v_val_3256_, lean_object* v_k_3257_, uint8_t v_nondep_3258_, uint8_t v_kind_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_){
_start:
{
lean_object* v___x_3268_; 
v___x_3268_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v_name_3254_, v_type_3255_, v_val_3256_, v_k_3257_, v_nondep_3258_, v_kind_3259_, v___y_3260_, v___y_3261_, v___y_3262_, v___y_3263_, v___y_3264_, v___y_3265_, v___y_3266_);
return v___x_3268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___boxed(lean_object* v_00_u03b1_3269_, lean_object* v_name_3270_, lean_object* v_type_3271_, lean_object* v_val_3272_, lean_object* v_k_3273_, lean_object* v_nondep_3274_, lean_object* v_kind_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_){
_start:
{
uint8_t v_nondep_boxed_3284_; uint8_t v_kind_boxed_3285_; lean_object* v_res_3286_; 
v_nondep_boxed_3284_ = lean_unbox(v_nondep_3274_);
v_kind_boxed_3285_ = lean_unbox(v_kind_3275_);
v_res_3286_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10(v_00_u03b1_3269_, v_name_3270_, v_type_3271_, v_val_3272_, v_k_3273_, v_nondep_boxed_3284_, v_kind_boxed_3285_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_, v___y_3280_, v___y_3281_, v___y_3282_);
lean_dec(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v___y_3279_);
lean_dec(v___y_3278_);
lean_dec(v___y_3277_);
lean_dec_ref(v___y_3276_);
return v_res_3286_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2(lean_object* v_00_u03b2_3287_, lean_object* v_m_3288_, lean_object* v_a_3289_, lean_object* v_b_3290_){
_start:
{
lean_object* v___x_3291_; 
v___x_3291_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(v_m_3288_, v_a_3289_, v_b_3290_);
return v___x_3291_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3(lean_object* v_00_u03b2_3292_, lean_object* v_m_3293_, lean_object* v_a_3294_){
_start:
{
lean_object* v___x_3295_; 
v___x_3295_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v_m_3293_, v_a_3294_);
return v___x_3295_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___boxed(lean_object* v_00_u03b2_3296_, lean_object* v_m_3297_, lean_object* v_a_3298_){
_start:
{
lean_object* v_res_3299_; 
v_res_3299_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3(v_00_u03b2_3296_, v_m_3297_, v_a_3298_);
lean_dec_ref(v_a_3298_);
lean_dec_ref(v_m_3297_);
return v_res_3299_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6(lean_object* v_upperBound_3300_, lean_object* v_fst_3301_, lean_object* v_fvars_3302_, lean_object* v_inst_3303_, lean_object* v_R_3304_, lean_object* v_a_3305_, lean_object* v_b_3306_, lean_object* v_c_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_){
_start:
{
lean_object* v___x_3316_; 
v___x_3316_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(v_upperBound_3300_, v_fst_3301_, v_fvars_3302_, v_a_3305_, v_b_3306_, v___y_3308_, v___y_3309_, v___y_3310_, v___y_3311_, v___y_3312_, v___y_3313_, v___y_3314_);
return v___x_3316_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___boxed(lean_object* v_upperBound_3317_, lean_object* v_fst_3318_, lean_object* v_fvars_3319_, lean_object* v_inst_3320_, lean_object* v_R_3321_, lean_object* v_a_3322_, lean_object* v_b_3323_, lean_object* v_c_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_){
_start:
{
lean_object* v_res_3333_; 
v_res_3333_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6(v_upperBound_3317_, v_fst_3318_, v_fvars_3319_, v_inst_3320_, v_R_3321_, v_a_3322_, v_b_3323_, v_c_3324_, v___y_3325_, v___y_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_);
lean_dec(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec_ref(v___y_3328_);
lean_dec(v___y_3327_);
lean_dec(v___y_3326_);
lean_dec_ref(v___y_3325_);
lean_dec_ref(v_fst_3318_);
lean_dec(v_upperBound_3317_);
return v_res_3333_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11(lean_object* v_00_u03b2_3334_, lean_object* v_m_3335_, lean_object* v_a_3336_){
_start:
{
lean_object* v___x_3337_; 
v___x_3337_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_m_3335_, v_a_3336_);
return v___x_3337_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___boxed(lean_object* v_00_u03b2_3338_, lean_object* v_m_3339_, lean_object* v_a_3340_){
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11(v_00_u03b2_3338_, v_m_3339_, v_a_3340_);
lean_dec_ref(v_a_3340_);
lean_dec_ref(v_m_3339_);
return v_res_3341_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2(lean_object* v_00_u03b2_3342_, lean_object* v_a_3343_, lean_object* v_x_3344_){
_start:
{
uint8_t v___x_3345_; 
v___x_3345_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_3343_, v_x_3344_);
return v___x_3345_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___boxed(lean_object* v_00_u03b2_3346_, lean_object* v_a_3347_, lean_object* v_x_3348_){
_start:
{
uint8_t v_res_3349_; lean_object* v_r_3350_; 
v_res_3349_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2(v_00_u03b2_3346_, v_a_3347_, v_x_3348_);
lean_dec(v_x_3348_);
lean_dec_ref(v_a_3347_);
v_r_3350_ = lean_box(v_res_3349_);
return v_r_3350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3(lean_object* v_00_u03b2_3351_, lean_object* v_data_3352_){
_start:
{
lean_object* v___x_3353_; 
v___x_3353_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(v_data_3352_);
return v___x_3353_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4(lean_object* v_00_u03b2_3354_, lean_object* v_a_3355_, lean_object* v_b_3356_, lean_object* v_x_3357_){
_start:
{
lean_object* v___x_3358_; 
v___x_3358_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_3355_, v_b_3356_, v_x_3357_);
return v___x_3358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6(lean_object* v_00_u03b2_3359_, lean_object* v_a_3360_, lean_object* v_x_3361_){
_start:
{
lean_object* v___x_3362_; 
v___x_3362_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_3360_, v_x_3361_);
return v___x_3362_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___boxed(lean_object* v_00_u03b2_3363_, lean_object* v_a_3364_, lean_object* v_x_3365_){
_start:
{
lean_object* v_res_3366_; 
v_res_3366_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6(v_00_u03b2_3363_, v_a_3364_, v_x_3365_);
lean_dec(v_x_3365_);
lean_dec_ref(v_a_3364_);
return v_res_3366_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15(lean_object* v_00_u03b2_3367_, lean_object* v_a_3368_, lean_object* v_x_3369_){
_start:
{
lean_object* v___x_3370_; 
v___x_3370_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_3368_, v_x_3369_);
return v___x_3370_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___boxed(lean_object* v_00_u03b2_3371_, lean_object* v_a_3372_, lean_object* v_x_3373_){
_start:
{
lean_object* v_res_3374_; 
v_res_3374_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15(v_00_u03b2_3371_, v_a_3372_, v_x_3373_);
lean_dec(v_x_3373_);
lean_dec_ref(v_a_3372_);
return v_res_3374_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9(lean_object* v_00_u03b2_3375_, lean_object* v_i_3376_, lean_object* v_source_3377_, lean_object* v_target_3378_){
_start:
{
lean_object* v___x_3379_; 
v___x_3379_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(v_i_3376_, v_source_3377_, v_target_3378_);
return v___x_3379_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14(lean_object* v_00_u03b2_3380_, lean_object* v_x_3381_, lean_object* v_x_3382_){
_start:
{
lean_object* v___x_3383_; 
v___x_3383_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(v_x_3381_, v_x_3382_);
return v___x_3383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractTopLevel(lean_object* v_e_3384_, lean_object* v_a_3385_, lean_object* v_a_3386_, lean_object* v_a_3387_, lean_object* v_a_3388_, lean_object* v_a_3389_, lean_object* v_a_3390_, lean_object* v_a_3391_){
_start:
{
lean_object* v___x_3393_; lean_object* v_a_3394_; lean_object* v___x_3395_; uint8_t v___x_3396_; lean_object* v___x_3397_; 
v___x_3393_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_3384_, v_a_3389_);
v_a_3394_ = lean_ctor_get(v___x_3393_, 0);
lean_inc(v_a_3394_);
lean_dec_ref(v___x_3393_);
v___x_3395_ = lean_box(0);
v___x_3396_ = 1;
v___x_3397_ = l_Lean_Meta_ExtractLets_extractCore(v___x_3395_, v_a_3394_, v___x_3396_, v_a_3385_, v_a_3386_, v_a_3387_, v_a_3388_, v_a_3389_, v_a_3390_, v_a_3391_);
return v___x_3397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractTopLevel___boxed(lean_object* v_e_3398_, lean_object* v_a_3399_, lean_object* v_a_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_){
_start:
{
lean_object* v_res_3407_; 
v_res_3407_ = l_Lean_Meta_ExtractLets_extractTopLevel(v_e_3398_, v_a_3399_, v_a_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_);
lean_dec(v_a_3405_);
lean_dec_ref(v_a_3404_);
lean_dec(v_a_3403_);
lean_dec_ref(v_a_3402_);
lean_dec(v_a_3401_);
lean_dec(v_a_3400_);
lean_dec_ref(v_a_3399_);
return v_res_3407_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(size_t v_sz_3408_, size_t v_i_3409_, lean_object* v_bs_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_){
_start:
{
uint8_t v___x_3419_; 
v___x_3419_ = lean_usize_dec_lt(v_i_3409_, v_sz_3408_);
if (v___x_3419_ == 0)
{
lean_object* v___x_3420_; 
v___x_3420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3420_, 0, v_bs_3410_);
return v___x_3420_;
}
else
{
lean_object* v_v_3421_; lean_object* v___x_3422_; lean_object* v_bs_x27_3423_; lean_object* v___x_3424_; 
v_v_3421_ = lean_array_uget(v_bs_3410_, v_i_3409_);
v___x_3422_ = lean_unsigned_to_nat(0u);
v_bs_x27_3423_ = lean_array_uset(v_bs_3410_, v_i_3409_, v___x_3422_);
v___x_3424_ = l_Lean_Meta_ExtractLets_extractTopLevel(v_v_3421_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_);
if (lean_obj_tag(v___x_3424_) == 0)
{
lean_object* v_a_3425_; size_t v___x_3426_; size_t v___x_3427_; lean_object* v___x_3428_; 
v_a_3425_ = lean_ctor_get(v___x_3424_, 0);
lean_inc(v_a_3425_);
lean_dec_ref_known(v___x_3424_, 1);
v___x_3426_ = ((size_t)1ULL);
v___x_3427_ = lean_usize_add(v_i_3409_, v___x_3426_);
v___x_3428_ = lean_array_uset(v_bs_x27_3423_, v_i_3409_, v_a_3425_);
v_i_3409_ = v___x_3427_;
v_bs_3410_ = v___x_3428_;
goto _start;
}
else
{
lean_object* v_a_3430_; lean_object* v___x_3432_; uint8_t v_isShared_3433_; uint8_t v_isSharedCheck_3437_; 
lean_dec_ref(v_bs_x27_3423_);
v_a_3430_ = lean_ctor_get(v___x_3424_, 0);
v_isSharedCheck_3437_ = !lean_is_exclusive(v___x_3424_);
if (v_isSharedCheck_3437_ == 0)
{
v___x_3432_ = v___x_3424_;
v_isShared_3433_ = v_isSharedCheck_3437_;
goto v_resetjp_3431_;
}
else
{
lean_inc(v_a_3430_);
lean_dec(v___x_3424_);
v___x_3432_ = lean_box(0);
v_isShared_3433_ = v_isSharedCheck_3437_;
goto v_resetjp_3431_;
}
v_resetjp_3431_:
{
lean_object* v___x_3435_; 
if (v_isShared_3433_ == 0)
{
v___x_3435_ = v___x_3432_;
goto v_reusejp_3434_;
}
else
{
lean_object* v_reuseFailAlloc_3436_; 
v_reuseFailAlloc_3436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3436_, 0, v_a_3430_);
v___x_3435_ = v_reuseFailAlloc_3436_;
goto v_reusejp_3434_;
}
v_reusejp_3434_:
{
return v___x_3435_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0___boxed(lean_object* v_sz_3438_, lean_object* v_i_3439_, lean_object* v_bs_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_){
_start:
{
size_t v_sz_boxed_3449_; size_t v_i_boxed_3450_; lean_object* v_res_3451_; 
v_sz_boxed_3449_ = lean_unbox_usize(v_sz_3438_);
lean_dec(v_sz_3438_);
v_i_boxed_3450_ = lean_unbox_usize(v_i_3439_);
lean_dec(v_i_3439_);
v_res_3451_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(v_sz_boxed_3449_, v_i_boxed_3450_, v_bs_3440_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_, v___y_3447_);
lean_dec(v___y_3447_);
lean_dec_ref(v___y_3446_);
lean_dec(v___y_3445_);
lean_dec_ref(v___y_3444_);
lean_dec(v___y_3443_);
lean_dec(v___y_3442_);
lean_dec_ref(v___y_3441_);
return v_res_3451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extract(lean_object* v_es_3452_, lean_object* v_a_3453_, lean_object* v_a_3454_, lean_object* v_a_3455_, lean_object* v_a_3456_, lean_object* v_a_3457_, lean_object* v_a_3458_, lean_object* v_a_3459_){
_start:
{
lean_object* v___y_3462_; lean_object* v___y_3463_; lean_object* v___y_3464_; lean_object* v___y_3465_; lean_object* v___y_3466_; lean_object* v___y_3467_; lean_object* v___y_3468_; uint8_t v_merge_3472_; 
v_merge_3472_ = lean_ctor_get_uint8(v_a_3453_, 6);
if (v_merge_3472_ == 0)
{
v___y_3462_ = v_a_3453_;
v___y_3463_ = v_a_3454_;
v___y_3464_ = v_a_3455_;
v___y_3465_ = v_a_3456_;
v___y_3466_ = v_a_3457_;
v___y_3467_ = v_a_3458_;
v___y_3468_ = v_a_3459_;
goto v___jp_3461_;
}
else
{
uint8_t v_useContext_3473_; 
v_useContext_3473_ = lean_ctor_get_uint8(v_a_3453_, 7);
if (v_useContext_3473_ == 0)
{
v___y_3462_ = v_a_3453_;
v___y_3463_ = v_a_3454_;
v___y_3464_ = v_a_3455_;
v___y_3465_ = v_a_3456_;
v___y_3466_ = v_a_3457_;
v___y_3467_ = v_a_3458_;
v___y_3468_ = v_a_3459_;
goto v___jp_3461_;
}
else
{
lean_object* v___x_3474_; 
v___x_3474_ = l_Lean_Meta_ExtractLets_initializeValueMap(v_a_3453_, v_a_3454_, v_a_3455_, v_a_3456_, v_a_3457_, v_a_3458_, v_a_3459_);
if (lean_obj_tag(v___x_3474_) == 0)
{
lean_dec_ref_known(v___x_3474_, 1);
v___y_3462_ = v_a_3453_;
v___y_3463_ = v_a_3454_;
v___y_3464_ = v_a_3455_;
v___y_3465_ = v_a_3456_;
v___y_3466_ = v_a_3457_;
v___y_3467_ = v_a_3458_;
v___y_3468_ = v_a_3459_;
goto v___jp_3461_;
}
else
{
lean_object* v_a_3475_; lean_object* v___x_3477_; uint8_t v_isShared_3478_; uint8_t v_isSharedCheck_3482_; 
lean_dec_ref(v_es_3452_);
v_a_3475_ = lean_ctor_get(v___x_3474_, 0);
v_isSharedCheck_3482_ = !lean_is_exclusive(v___x_3474_);
if (v_isSharedCheck_3482_ == 0)
{
v___x_3477_ = v___x_3474_;
v_isShared_3478_ = v_isSharedCheck_3482_;
goto v_resetjp_3476_;
}
else
{
lean_inc(v_a_3475_);
lean_dec(v___x_3474_);
v___x_3477_ = lean_box(0);
v_isShared_3478_ = v_isSharedCheck_3482_;
goto v_resetjp_3476_;
}
v_resetjp_3476_:
{
lean_object* v___x_3480_; 
if (v_isShared_3478_ == 0)
{
v___x_3480_ = v___x_3477_;
goto v_reusejp_3479_;
}
else
{
lean_object* v_reuseFailAlloc_3481_; 
v_reuseFailAlloc_3481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3481_, 0, v_a_3475_);
v___x_3480_ = v_reuseFailAlloc_3481_;
goto v_reusejp_3479_;
}
v_reusejp_3479_:
{
return v___x_3480_;
}
}
}
}
}
v___jp_3461_:
{
size_t v_sz_3469_; size_t v___x_3470_; lean_object* v___x_3471_; 
v_sz_3469_ = lean_array_size(v_es_3452_);
v___x_3470_ = ((size_t)0ULL);
v___x_3471_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(v_sz_3469_, v___x_3470_, v_es_3452_, v___y_3462_, v___y_3463_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_);
return v___x_3471_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extract___boxed(lean_object* v_es_3483_, lean_object* v_a_3484_, lean_object* v_a_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_, lean_object* v_a_3489_, lean_object* v_a_3490_, lean_object* v_a_3491_){
_start:
{
lean_object* v_res_3492_; 
v_res_3492_ = l_Lean_Meta_ExtractLets_extract(v_es_3483_, v_a_3484_, v_a_3485_, v_a_3486_, v_a_3487_, v_a_3488_, v_a_3489_, v_a_3490_);
lean_dec(v_a_3490_);
lean_dec_ref(v_a_3489_);
lean_dec(v_a_3488_);
lean_dec_ref(v_a_3487_);
lean_dec(v_a_3486_);
lean_dec(v_a_3485_);
lean_dec_ref(v_a_3484_);
return v_res_3492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(lean_object* v_decls_3493_, lean_object* v_x_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_){
_start:
{
lean_object* v___x_3500_; 
v___x_3500_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_3493_, v_x_3494_, v___y_3495_, v___y_3496_, v___y_3497_, v___y_3498_);
if (lean_obj_tag(v___x_3500_) == 0)
{
lean_object* v_a_3501_; lean_object* v___x_3503_; uint8_t v_isShared_3504_; uint8_t v_isSharedCheck_3508_; 
v_a_3501_ = lean_ctor_get(v___x_3500_, 0);
v_isSharedCheck_3508_ = !lean_is_exclusive(v___x_3500_);
if (v_isSharedCheck_3508_ == 0)
{
v___x_3503_ = v___x_3500_;
v_isShared_3504_ = v_isSharedCheck_3508_;
goto v_resetjp_3502_;
}
else
{
lean_inc(v_a_3501_);
lean_dec(v___x_3500_);
v___x_3503_ = lean_box(0);
v_isShared_3504_ = v_isSharedCheck_3508_;
goto v_resetjp_3502_;
}
v_resetjp_3502_:
{
lean_object* v___x_3506_; 
if (v_isShared_3504_ == 0)
{
v___x_3506_ = v___x_3503_;
goto v_reusejp_3505_;
}
else
{
lean_object* v_reuseFailAlloc_3507_; 
v_reuseFailAlloc_3507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3507_, 0, v_a_3501_);
v___x_3506_ = v_reuseFailAlloc_3507_;
goto v_reusejp_3505_;
}
v_reusejp_3505_:
{
return v___x_3506_;
}
}
}
else
{
lean_object* v_a_3509_; lean_object* v___x_3511_; uint8_t v_isShared_3512_; uint8_t v_isSharedCheck_3516_; 
v_a_3509_ = lean_ctor_get(v___x_3500_, 0);
v_isSharedCheck_3516_ = !lean_is_exclusive(v___x_3500_);
if (v_isSharedCheck_3516_ == 0)
{
v___x_3511_ = v___x_3500_;
v_isShared_3512_ = v_isSharedCheck_3516_;
goto v_resetjp_3510_;
}
else
{
lean_inc(v_a_3509_);
lean_dec(v___x_3500_);
v___x_3511_ = lean_box(0);
v_isShared_3512_ = v_isSharedCheck_3516_;
goto v_resetjp_3510_;
}
v_resetjp_3510_:
{
lean_object* v___x_3514_; 
if (v_isShared_3512_ == 0)
{
v___x_3514_ = v___x_3511_;
goto v_reusejp_3513_;
}
else
{
lean_object* v_reuseFailAlloc_3515_; 
v_reuseFailAlloc_3515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3515_, 0, v_a_3509_);
v___x_3514_ = v_reuseFailAlloc_3515_;
goto v_reusejp_3513_;
}
v_reusejp_3513_:
{
return v___x_3514_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg___boxed(lean_object* v_decls_3517_, lean_object* v_x_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_){
_start:
{
lean_object* v_res_3524_; 
v_res_3524_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v_decls_3517_, v_x_3518_, v___y_3519_, v___y_3520_, v___y_3521_, v___y_3522_);
lean_dec(v___y_3522_);
lean_dec_ref(v___y_3521_);
lean_dec(v___y_3520_);
lean_dec_ref(v___y_3519_);
return v_res_3524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1(lean_object* v_00_u03b1_3525_, lean_object* v_decls_3526_, lean_object* v_x_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_){
_start:
{
lean_object* v___x_3533_; 
v___x_3533_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v_decls_3526_, v_x_3527_, v___y_3528_, v___y_3529_, v___y_3530_, v___y_3531_);
return v___x_3533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___boxed(lean_object* v_00_u03b1_3534_, lean_object* v_decls_3535_, lean_object* v_x_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_){
_start:
{
lean_object* v_res_3542_; 
v_res_3542_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1(v_00_u03b1_3534_, v_decls_3535_, v_x_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_);
lean_dec(v___y_3540_);
lean_dec_ref(v___y_3539_);
lean_dec(v___y_3538_);
lean_dec_ref(v___y_3537_);
return v_res_3542_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(size_t v_sz_3543_, size_t v_i_3544_, lean_object* v_bs_3545_){
_start:
{
uint8_t v___x_3546_; 
v___x_3546_ = lean_usize_dec_lt(v_i_3544_, v_sz_3543_);
if (v___x_3546_ == 0)
{
return v_bs_3545_;
}
else
{
lean_object* v_v_3547_; lean_object* v___x_3548_; lean_object* v_bs_x27_3549_; lean_object* v___x_3550_; size_t v___x_3551_; size_t v___x_3552_; lean_object* v___x_3553_; 
v_v_3547_ = lean_array_uget(v_bs_3545_, v_i_3544_);
v___x_3548_ = lean_unsigned_to_nat(0u);
v_bs_x27_3549_ = lean_array_uset(v_bs_3545_, v_i_3544_, v___x_3548_);
v___x_3550_ = l_Lean_LocalDecl_fvarId(v_v_3547_);
lean_dec(v_v_3547_);
v___x_3551_ = ((size_t)1ULL);
v___x_3552_ = lean_usize_add(v_i_3544_, v___x_3551_);
v___x_3553_ = lean_array_uset(v_bs_x27_3549_, v_i_3544_, v___x_3550_);
v_i_3544_ = v___x_3552_;
v_bs_3545_ = v___x_3553_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0___boxed(lean_object* v_sz_3555_, lean_object* v_i_3556_, lean_object* v_bs_3557_){
_start:
{
size_t v_sz_boxed_3558_; size_t v_i_boxed_3559_; lean_object* v_res_3560_; 
v_sz_boxed_3558_ = lean_unbox_usize(v_sz_3555_);
lean_dec(v_sz_3555_);
v_i_boxed_3559_ = lean_unbox_usize(v_i_3556_);
lean_dec(v_i_3556_);
v_res_3560_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(v_sz_boxed_3558_, v_i_boxed_3559_, v_bs_3557_);
return v_res_3560_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0(void){
_start:
{
lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; 
v___x_3561_ = lean_box(0);
v___x_3562_ = lean_unsigned_to_nat(16u);
v___x_3563_ = lean_mk_array(v___x_3562_, v___x_3561_);
return v___x_3563_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1(void){
_start:
{
lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; 
v___x_3564_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0);
v___x_3565_ = lean_unsigned_to_nat(0u);
v___x_3566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3566_, 0, v___x_3565_);
lean_ctor_set(v___x_3566_, 1, v___x_3564_);
return v___x_3566_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(lean_object* v_es_3567_, lean_object* v_givenNames_3568_, lean_object* v_k_3569_, lean_object* v_config_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_, lean_object* v_a_3574_){
_start:
{
lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; 
v___x_3576_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3577_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_3578_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3578_, 0, v_givenNames_3568_);
lean_ctor_set(v___x_3578_, 1, v___x_3577_);
lean_ctor_set(v___x_3578_, 2, v___x_3576_);
v___x_3579_ = lean_st_mk_ref(v___x_3578_);
v___x_3580_ = lean_st_mk_ref(v___x_3576_);
v___x_3581_ = l_Lean_Meta_ExtractLets_extract(v_es_3567_, v_config_3570_, v___x_3580_, v___x_3579_, v_a_3571_, v_a_3572_, v_a_3573_, v_a_3574_);
if (lean_obj_tag(v___x_3581_) == 0)
{
lean_object* v_a_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v_givenNames_3585_; lean_object* v_decls_3586_; size_t v_sz_3587_; size_t v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; size_t v_sz_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; 
v_a_3582_ = lean_ctor_get(v___x_3581_, 0);
lean_inc(v_a_3582_);
lean_dec_ref_known(v___x_3581_, 1);
v___x_3583_ = lean_st_ref_get(v___x_3580_);
lean_dec(v___x_3580_);
lean_dec(v___x_3583_);
v___x_3584_ = lean_st_ref_get(v___x_3579_);
lean_dec(v___x_3579_);
v_givenNames_3585_ = lean_ctor_get(v___x_3584_, 0);
lean_inc(v_givenNames_3585_);
v_decls_3586_ = lean_ctor_get(v___x_3584_, 1);
lean_inc_ref(v_decls_3586_);
lean_dec(v___x_3584_);
v_sz_3587_ = lean_array_size(v_decls_3586_);
v___x_3588_ = ((size_t)0ULL);
v___x_3589_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_3587_, v___x_3588_, v_decls_3586_);
lean_inc_ref(v___x_3589_);
v___x_3590_ = lean_array_to_list(v___x_3589_);
v_sz_3591_ = lean_array_size(v___x_3589_);
v___x_3592_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(v_sz_3591_, v___x_3588_, v___x_3589_);
v___x_3593_ = lean_apply_3(v_k_3569_, v___x_3592_, v_a_3582_, v_givenNames_3585_);
v___x_3594_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v___x_3590_, v___x_3593_, v_a_3571_, v_a_3572_, v_a_3573_, v_a_3574_);
return v___x_3594_;
}
else
{
lean_object* v_a_3595_; lean_object* v___x_3597_; uint8_t v_isShared_3598_; uint8_t v_isSharedCheck_3602_; 
lean_dec(v___x_3580_);
lean_dec(v___x_3579_);
lean_dec_ref(v_k_3569_);
v_a_3595_ = lean_ctor_get(v___x_3581_, 0);
v_isSharedCheck_3602_ = !lean_is_exclusive(v___x_3581_);
if (v_isSharedCheck_3602_ == 0)
{
v___x_3597_ = v___x_3581_;
v_isShared_3598_ = v_isSharedCheck_3602_;
goto v_resetjp_3596_;
}
else
{
lean_inc(v_a_3595_);
lean_dec(v___x_3581_);
v___x_3597_ = lean_box(0);
v_isShared_3598_ = v_isSharedCheck_3602_;
goto v_resetjp_3596_;
}
v_resetjp_3596_:
{
lean_object* v___x_3600_; 
if (v_isShared_3598_ == 0)
{
v___x_3600_ = v___x_3597_;
goto v_reusejp_3599_;
}
else
{
lean_object* v_reuseFailAlloc_3601_; 
v_reuseFailAlloc_3601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3601_, 0, v_a_3595_);
v___x_3600_ = v_reuseFailAlloc_3601_;
goto v_reusejp_3599_;
}
v_reusejp_3599_:
{
return v___x_3600_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___boxed(lean_object* v_es_3603_, lean_object* v_givenNames_3604_, lean_object* v_k_3605_, lean_object* v_config_3606_, lean_object* v_a_3607_, lean_object* v_a_3608_, lean_object* v_a_3609_, lean_object* v_a_3610_, lean_object* v_a_3611_){
_start:
{
lean_object* v_res_3612_; 
v_res_3612_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3603_, v_givenNames_3604_, v_k_3605_, v_config_3606_, v_a_3607_, v_a_3608_, v_a_3609_, v_a_3610_);
lean_dec(v_a_3610_);
lean_dec_ref(v_a_3609_);
lean_dec(v_a_3608_);
lean_dec_ref(v_a_3607_);
lean_dec_ref(v_config_3606_);
return v_res_3612_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp(lean_object* v_00_u03b1_3613_, lean_object* v_es_3614_, lean_object* v_givenNames_3615_, lean_object* v_k_3616_, lean_object* v_config_3617_, lean_object* v_a_3618_, lean_object* v_a_3619_, lean_object* v_a_3620_, lean_object* v_a_3621_){
_start:
{
lean_object* v___x_3623_; 
v___x_3623_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3614_, v_givenNames_3615_, v_k_3616_, v_config_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_);
return v___x_3623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___boxed(lean_object* v_00_u03b1_3624_, lean_object* v_es_3625_, lean_object* v_givenNames_3626_, lean_object* v_k_3627_, lean_object* v_config_3628_, lean_object* v_a_3629_, lean_object* v_a_3630_, lean_object* v_a_3631_, lean_object* v_a_3632_, lean_object* v_a_3633_){
_start:
{
lean_object* v_res_3634_; 
v_res_3634_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp(v_00_u03b1_3624_, v_es_3625_, v_givenNames_3626_, v_k_3627_, v_config_3628_, v_a_3629_, v_a_3630_, v_a_3631_, v_a_3632_);
lean_dec(v_a_3632_);
lean_dec_ref(v_a_3631_);
lean_dec(v_a_3630_);
lean_dec_ref(v_a_3629_);
lean_dec_ref(v_config_3628_);
return v_res_3634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__0(lean_object* v_k_3635_, lean_object* v_runInBase_3636_, lean_object* v_b_3637_, lean_object* v_c_3638_, lean_object* v_d_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_){
_start:
{
lean_object* v___x_3645_; lean_object* v___x_3646_; 
v___x_3645_ = lean_apply_3(v_k_3635_, v_b_3637_, v_c_3638_, v_d_3639_);
lean_inc(v___y_3643_);
lean_inc_ref(v___y_3642_);
lean_inc(v___y_3641_);
lean_inc_ref(v___y_3640_);
v___x_3646_ = lean_apply_7(v_runInBase_3636_, lean_box(0), v___x_3645_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_, lean_box(0));
return v___x_3646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__0___boxed(lean_object* v_k_3647_, lean_object* v_runInBase_3648_, lean_object* v_b_3649_, lean_object* v_c_3650_, lean_object* v_d_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_){
_start:
{
lean_object* v_res_3657_; 
v_res_3657_ = l_Lean_Meta_extractLets___redArg___lam__0(v_k_3647_, v_runInBase_3648_, v_b_3649_, v_c_3650_, v_d_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_);
lean_dec(v___y_3655_);
lean_dec_ref(v___y_3654_);
lean_dec(v___y_3653_);
lean_dec_ref(v___y_3652_);
return v_res_3657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__1(lean_object* v_k_3658_, lean_object* v_es_3659_, lean_object* v_givenNames_3660_, lean_object* v_config_3661_, lean_object* v_runInBase_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_){
_start:
{
lean_object* v___f_3668_; lean_object* v___x_3669_; 
v___f_3668_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___redArg___lam__0___boxed), 10, 2);
lean_closure_set(v___f_3668_, 0, v_k_3658_);
lean_closure_set(v___f_3668_, 1, v_runInBase_3662_);
v___x_3669_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3659_, v_givenNames_3660_, v___f_3668_, v_config_3661_, v___y_3663_, v___y_3664_, v___y_3665_, v___y_3666_);
return v___x_3669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__1___boxed(lean_object* v_k_3670_, lean_object* v_es_3671_, lean_object* v_givenNames_3672_, lean_object* v_config_3673_, lean_object* v_runInBase_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_){
_start:
{
lean_object* v_res_3680_; 
v_res_3680_ = l_Lean_Meta_extractLets___redArg___lam__1(v_k_3670_, v_es_3671_, v_givenNames_3672_, v_config_3673_, v_runInBase_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_);
lean_dec(v___y_3678_);
lean_dec_ref(v___y_3677_);
lean_dec(v___y_3676_);
lean_dec_ref(v___y_3675_);
lean_dec_ref(v_config_3673_);
return v_res_3680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg(lean_object* v_inst_3681_, lean_object* v_inst_3682_, lean_object* v_es_3683_, lean_object* v_givenNames_3684_, lean_object* v_k_3685_, lean_object* v_config_3686_){
_start:
{
lean_object* v_toBind_3687_; lean_object* v_liftWith_3688_; lean_object* v_restoreM_3689_; lean_object* v___f_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; 
v_toBind_3687_ = lean_ctor_get(v_inst_3681_, 1);
lean_inc(v_toBind_3687_);
lean_dec_ref(v_inst_3681_);
v_liftWith_3688_ = lean_ctor_get(v_inst_3682_, 0);
lean_inc(v_liftWith_3688_);
v_restoreM_3689_ = lean_ctor_get(v_inst_3682_, 1);
lean_inc(v_restoreM_3689_);
lean_dec_ref(v_inst_3682_);
v___f_3690_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___redArg___lam__1___boxed), 10, 4);
lean_closure_set(v___f_3690_, 0, v_k_3685_);
lean_closure_set(v___f_3690_, 1, v_es_3683_);
lean_closure_set(v___f_3690_, 2, v_givenNames_3684_);
lean_closure_set(v___f_3690_, 3, v_config_3686_);
v___x_3691_ = lean_apply_2(v_liftWith_3688_, lean_box(0), v___f_3690_);
v___x_3692_ = lean_apply_1(v_restoreM_3689_, lean_box(0));
v___x_3693_ = lean_apply_4(v_toBind_3687_, lean_box(0), lean_box(0), v___x_3691_, v___x_3692_);
return v___x_3693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets(lean_object* v_m_3694_, lean_object* v_00_u03b1_3695_, lean_object* v_inst_3696_, lean_object* v_inst_3697_, lean_object* v_es_3698_, lean_object* v_givenNames_3699_, lean_object* v_k_3700_, lean_object* v_config_3701_){
_start:
{
lean_object* v___x_3702_; 
v___x_3702_ = l_Lean_Meta_extractLets___redArg(v_inst_3696_, v_inst_3697_, v_es_3698_, v_givenNames_3699_, v_k_3700_, v_config_3701_);
return v___x_3702_;
}
}
static lean_object* _init_l_Lean_Meta_liftLets___closed__0(void){
_start:
{
lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; 
v___x_3703_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3704_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_3705_ = lean_box(0);
v___x_3706_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3706_, 0, v___x_3705_);
lean_ctor_set(v___x_3706_, 1, v___x_3704_);
lean_ctor_set(v___x_3706_, 2, v___x_3703_);
return v___x_3706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_liftLets(lean_object* v_e_3707_, lean_object* v_config_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_){
_start:
{
uint8_t v_proofs_3714_; uint8_t v_types_3715_; uint8_t v_implicits_3716_; uint8_t v_descend_3717_; uint8_t v_underBinder_3718_; uint8_t v_usedOnly_3719_; uint8_t v_merge_3720_; uint8_t v_useContext_3721_; uint8_t v_preserveBinderNames_3722_; uint8_t v_lift_3723_; lean_object* v___x_3725_; uint8_t v_isShared_3726_; uint8_t v_isSharedCheck_3762_; 
v_proofs_3714_ = lean_ctor_get_uint8(v_config_3708_, 0);
v_types_3715_ = lean_ctor_get_uint8(v_config_3708_, 1);
v_implicits_3716_ = lean_ctor_get_uint8(v_config_3708_, 2);
v_descend_3717_ = lean_ctor_get_uint8(v_config_3708_, 3);
v_underBinder_3718_ = lean_ctor_get_uint8(v_config_3708_, 4);
v_usedOnly_3719_ = lean_ctor_get_uint8(v_config_3708_, 5);
v_merge_3720_ = lean_ctor_get_uint8(v_config_3708_, 6);
v_useContext_3721_ = lean_ctor_get_uint8(v_config_3708_, 7);
v_preserveBinderNames_3722_ = lean_ctor_get_uint8(v_config_3708_, 9);
v_lift_3723_ = lean_ctor_get_uint8(v_config_3708_, 10);
v_isSharedCheck_3762_ = !lean_is_exclusive(v_config_3708_);
if (v_isSharedCheck_3762_ == 0)
{
v___x_3725_ = v_config_3708_;
v_isShared_3726_ = v_isSharedCheck_3762_;
goto v_resetjp_3724_;
}
else
{
lean_dec(v_config_3708_);
v___x_3725_ = lean_box(0);
v_isShared_3726_ = v_isSharedCheck_3762_;
goto v_resetjp_3724_;
}
v_resetjp_3724_:
{
lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; uint8_t v___x_3731_; lean_object* v___x_3733_; 
v___x_3727_ = l_Lean_instInhabitedExpr;
v___x_3728_ = lean_unsigned_to_nat(1u);
v___x_3729_ = lean_mk_empty_array_with_capacity(v___x_3728_);
v___x_3730_ = lean_array_push(v___x_3729_, v_e_3707_);
v___x_3731_ = 1;
if (v_isShared_3726_ == 0)
{
v___x_3733_ = v___x_3725_;
goto v_reusejp_3732_;
}
else
{
lean_object* v_reuseFailAlloc_3761_; 
v_reuseFailAlloc_3761_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_3761_, 0, v_proofs_3714_);
lean_ctor_set_uint8(v_reuseFailAlloc_3761_, 1, v_types_3715_);
lean_ctor_set_uint8(v_reuseFailAlloc_3761_, 2, v_implicits_3716_);
lean_ctor_set_uint8(v_reuseFailAlloc_3761_, 3, v_descend_3717_);
lean_ctor_set_uint8(v_reuseFailAlloc_3761_, 4, v_underBinder_3718_);
lean_ctor_set_uint8(v_reuseFailAlloc_3761_, 5, v_usedOnly_3719_);
lean_ctor_set_uint8(v_reuseFailAlloc_3761_, 6, v_merge_3720_);
lean_ctor_set_uint8(v_reuseFailAlloc_3761_, 7, v_useContext_3721_);
lean_ctor_set_uint8(v_reuseFailAlloc_3761_, 9, v_preserveBinderNames_3722_);
lean_ctor_set_uint8(v_reuseFailAlloc_3761_, 10, v_lift_3723_);
v___x_3733_ = v_reuseFailAlloc_3761_;
goto v_reusejp_3732_;
}
v_reusejp_3732_:
{
lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; 
lean_ctor_set_uint8(v___x_3733_, 8, v___x_3731_);
v___x_3734_ = lean_unsigned_to_nat(0u);
v___x_3735_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3736_ = lean_obj_once(&l_Lean_Meta_liftLets___closed__0, &l_Lean_Meta_liftLets___closed__0_once, _init_l_Lean_Meta_liftLets___closed__0);
v___x_3737_ = lean_st_mk_ref(v___x_3736_);
v___x_3738_ = lean_st_mk_ref(v___x_3735_);
v___x_3739_ = l_Lean_Meta_ExtractLets_extract(v___x_3730_, v___x_3733_, v___x_3738_, v___x_3737_, v_a_3709_, v_a_3710_, v_a_3711_, v_a_3712_);
lean_dec_ref(v___x_3733_);
if (lean_obj_tag(v___x_3739_) == 0)
{
lean_object* v_a_3740_; lean_object* v___x_3742_; uint8_t v_isShared_3743_; uint8_t v_isSharedCheck_3752_; 
v_a_3740_ = lean_ctor_get(v___x_3739_, 0);
v_isSharedCheck_3752_ = !lean_is_exclusive(v___x_3739_);
if (v_isSharedCheck_3752_ == 0)
{
v___x_3742_ = v___x_3739_;
v_isShared_3743_ = v_isSharedCheck_3752_;
goto v_resetjp_3741_;
}
else
{
lean_inc(v_a_3740_);
lean_dec(v___x_3739_);
v___x_3742_ = lean_box(0);
v_isShared_3743_ = v_isSharedCheck_3752_;
goto v_resetjp_3741_;
}
v_resetjp_3741_:
{
lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v_decls_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3750_; 
v___x_3744_ = lean_st_ref_get(v___x_3738_);
lean_dec(v___x_3738_);
lean_dec(v___x_3744_);
v___x_3745_ = lean_st_ref_get(v___x_3737_);
lean_dec(v___x_3737_);
v_decls_3746_ = lean_ctor_get(v___x_3745_, 1);
lean_inc_ref(v_decls_3746_);
lean_dec(v___x_3745_);
v___x_3747_ = lean_array_get(v___x_3727_, v_a_3740_, v___x_3734_);
lean_dec(v_a_3740_);
v___x_3748_ = l_Lean_Meta_ExtractLets_mkLetDecls(v_decls_3746_, v___x_3747_);
lean_dec_ref(v_decls_3746_);
if (v_isShared_3743_ == 0)
{
lean_ctor_set(v___x_3742_, 0, v___x_3748_);
v___x_3750_ = v___x_3742_;
goto v_reusejp_3749_;
}
else
{
lean_object* v_reuseFailAlloc_3751_; 
v_reuseFailAlloc_3751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3751_, 0, v___x_3748_);
v___x_3750_ = v_reuseFailAlloc_3751_;
goto v_reusejp_3749_;
}
v_reusejp_3749_:
{
return v___x_3750_;
}
}
}
else
{
lean_object* v_a_3753_; lean_object* v___x_3755_; uint8_t v_isShared_3756_; uint8_t v_isSharedCheck_3760_; 
lean_dec(v___x_3738_);
lean_dec(v___x_3737_);
v_a_3753_ = lean_ctor_get(v___x_3739_, 0);
v_isSharedCheck_3760_ = !lean_is_exclusive(v___x_3739_);
if (v_isSharedCheck_3760_ == 0)
{
v___x_3755_ = v___x_3739_;
v_isShared_3756_ = v_isSharedCheck_3760_;
goto v_resetjp_3754_;
}
else
{
lean_inc(v_a_3753_);
lean_dec(v___x_3739_);
v___x_3755_ = lean_box(0);
v_isShared_3756_ = v_isSharedCheck_3760_;
goto v_resetjp_3754_;
}
v_resetjp_3754_:
{
lean_object* v___x_3758_; 
if (v_isShared_3756_ == 0)
{
v___x_3758_ = v___x_3755_;
goto v_reusejp_3757_;
}
else
{
lean_object* v_reuseFailAlloc_3759_; 
v_reuseFailAlloc_3759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3759_, 0, v_a_3753_);
v___x_3758_ = v_reuseFailAlloc_3759_;
goto v_reusejp_3757_;
}
v_reusejp_3757_:
{
return v___x_3758_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_liftLets___boxed(lean_object* v_e_3763_, lean_object* v_config_3764_, lean_object* v_a_3765_, lean_object* v_a_3766_, lean_object* v_a_3767_, lean_object* v_a_3768_, lean_object* v_a_3769_){
_start:
{
lean_object* v_res_3770_; 
v_res_3770_ = l_Lean_Meta_liftLets(v_e_3763_, v_config_3764_, v_a_3765_, v_a_3766_, v_a_3767_, v_a_3768_);
lean_dec(v_a_3768_);
lean_dec_ref(v_a_3767_);
lean_dec(v_a_3766_);
lean_dec_ref(v_a_3765_);
return v_res_3770_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1(void){
_start:
{
lean_object* v___x_3772_; lean_object* v___x_3773_; 
v___x_3772_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__0));
v___x_3773_ = l_Lean_stringToMessageData(v___x_3772_);
return v___x_3773_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2(void){
_start:
{
lean_object* v___x_3774_; lean_object* v___x_3775_; 
v___x_3774_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1);
v___x_3775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3775_, 0, v___x_3774_);
return v___x_3775_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(lean_object* v_tactic_3776_, lean_object* v_mvarId_3777_, lean_object* v_a_3778_, lean_object* v_a_3779_, lean_object* v_a_3780_, lean_object* v_a_3781_){
_start:
{
lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; 
v___x_3783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3783_, 0, v_mvarId_3777_);
v___x_3784_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2, &l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2);
v___x_3785_ = l_Lean_Meta_throwTacticEx___redArg(v_tactic_3776_, v___x_3783_, v___x_3784_, v_a_3778_, v_a_3779_, v_a_3780_, v_a_3781_);
return v___x_3785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___boxed(lean_object* v_tactic_3786_, lean_object* v_mvarId_3787_, lean_object* v_a_3788_, lean_object* v_a_3789_, lean_object* v_a_3790_, lean_object* v_a_3791_, lean_object* v_a_3792_){
_start:
{
lean_object* v_res_3793_; 
v_res_3793_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v_tactic_3786_, v_mvarId_3787_, v_a_3788_, v_a_3789_, v_a_3790_, v_a_3791_);
lean_dec(v_a_3791_);
lean_dec_ref(v_a_3790_);
lean_dec(v_a_3789_);
lean_dec_ref(v_a_3788_);
return v_res_3793_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress(lean_object* v_00_u03b1_3794_, lean_object* v_tactic_3795_, lean_object* v_mvarId_3796_, lean_object* v_a_3797_, lean_object* v_a_3798_, lean_object* v_a_3799_, lean_object* v_a_3800_){
_start:
{
lean_object* v___x_3802_; 
v___x_3802_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v_tactic_3795_, v_mvarId_3796_, v_a_3797_, v_a_3798_, v_a_3799_, v_a_3800_);
return v___x_3802_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___boxed(lean_object* v_00_u03b1_3803_, lean_object* v_tactic_3804_, lean_object* v_mvarId_3805_, lean_object* v_a_3806_, lean_object* v_a_3807_, lean_object* v_a_3808_, lean_object* v_a_3809_, lean_object* v_a_3810_){
_start:
{
lean_object* v_res_3811_; 
v_res_3811_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress(v_00_u03b1_3803_, v_tactic_3804_, v_mvarId_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_);
lean_dec(v_a_3809_);
lean_dec_ref(v_a_3808_);
lean_dec(v_a_3807_);
lean_dec_ref(v_a_3806_);
return v_res_3811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0(lean_object* v_k_3812_, lean_object* v_b_3813_, lean_object* v_c_3814_, lean_object* v_d_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_){
_start:
{
lean_object* v___x_3821_; 
lean_inc(v___y_3819_);
lean_inc_ref(v___y_3818_);
lean_inc(v___y_3817_);
lean_inc_ref(v___y_3816_);
v___x_3821_ = lean_apply_8(v_k_3812_, v_b_3813_, v_c_3814_, v_d_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, lean_box(0));
return v___x_3821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0___boxed(lean_object* v_k_3822_, lean_object* v_b_3823_, lean_object* v_c_3824_, lean_object* v_d_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_){
_start:
{
lean_object* v_res_3831_; 
v_res_3831_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0(v_k_3822_, v_b_3823_, v_c_3824_, v_d_3825_, v___y_3826_, v___y_3827_, v___y_3828_, v___y_3829_);
lean_dec(v___y_3829_);
lean_dec_ref(v___y_3828_);
lean_dec(v___y_3827_);
lean_dec_ref(v___y_3826_);
return v_res_3831_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(lean_object* v_es_3832_, lean_object* v_givenNames_3833_, lean_object* v_k_3834_, lean_object* v_config_3835_, lean_object* v___y_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_){
_start:
{
lean_object* v___f_3841_; lean_object* v___x_3842_; 
v___f_3841_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_3841_, 0, v_k_3834_);
v___x_3842_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3832_, v_givenNames_3833_, v___f_3841_, v_config_3835_, v___y_3836_, v___y_3837_, v___y_3838_, v___y_3839_);
if (lean_obj_tag(v___x_3842_) == 0)
{
lean_object* v_a_3843_; lean_object* v___x_3845_; uint8_t v_isShared_3846_; uint8_t v_isSharedCheck_3850_; 
v_a_3843_ = lean_ctor_get(v___x_3842_, 0);
v_isSharedCheck_3850_ = !lean_is_exclusive(v___x_3842_);
if (v_isSharedCheck_3850_ == 0)
{
v___x_3845_ = v___x_3842_;
v_isShared_3846_ = v_isSharedCheck_3850_;
goto v_resetjp_3844_;
}
else
{
lean_inc(v_a_3843_);
lean_dec(v___x_3842_);
v___x_3845_ = lean_box(0);
v_isShared_3846_ = v_isSharedCheck_3850_;
goto v_resetjp_3844_;
}
v_resetjp_3844_:
{
lean_object* v___x_3848_; 
if (v_isShared_3846_ == 0)
{
v___x_3848_ = v___x_3845_;
goto v_reusejp_3847_;
}
else
{
lean_object* v_reuseFailAlloc_3849_; 
v_reuseFailAlloc_3849_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3849_, 0, v_a_3843_);
v___x_3848_ = v_reuseFailAlloc_3849_;
goto v_reusejp_3847_;
}
v_reusejp_3847_:
{
return v___x_3848_;
}
}
}
else
{
lean_object* v_a_3851_; lean_object* v___x_3853_; uint8_t v_isShared_3854_; uint8_t v_isSharedCheck_3858_; 
v_a_3851_ = lean_ctor_get(v___x_3842_, 0);
v_isSharedCheck_3858_ = !lean_is_exclusive(v___x_3842_);
if (v_isSharedCheck_3858_ == 0)
{
v___x_3853_ = v___x_3842_;
v_isShared_3854_ = v_isSharedCheck_3858_;
goto v_resetjp_3852_;
}
else
{
lean_inc(v_a_3851_);
lean_dec(v___x_3842_);
v___x_3853_ = lean_box(0);
v_isShared_3854_ = v_isSharedCheck_3858_;
goto v_resetjp_3852_;
}
v_resetjp_3852_:
{
lean_object* v___x_3856_; 
if (v_isShared_3854_ == 0)
{
v___x_3856_ = v___x_3853_;
goto v_reusejp_3855_;
}
else
{
lean_object* v_reuseFailAlloc_3857_; 
v_reuseFailAlloc_3857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3857_, 0, v_a_3851_);
v___x_3856_ = v_reuseFailAlloc_3857_;
goto v_reusejp_3855_;
}
v_reusejp_3855_:
{
return v___x_3856_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___boxed(lean_object* v_es_3859_, lean_object* v_givenNames_3860_, lean_object* v_k_3861_, lean_object* v_config_3862_, lean_object* v___y_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_){
_start:
{
lean_object* v_res_3868_; 
v_res_3868_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v_es_3859_, v_givenNames_3860_, v_k_3861_, v_config_3862_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_);
lean_dec(v___y_3866_);
lean_dec_ref(v___y_3865_);
lean_dec(v___y_3864_);
lean_dec_ref(v___y_3863_);
lean_dec_ref(v_config_3862_);
return v_res_3868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2(lean_object* v_00_u03b1_3869_, lean_object* v_es_3870_, lean_object* v_givenNames_3871_, lean_object* v_k_3872_, lean_object* v_config_3873_, lean_object* v___y_3874_, lean_object* v___y_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_){
_start:
{
lean_object* v___x_3879_; 
v___x_3879_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v_es_3870_, v_givenNames_3871_, v_k_3872_, v_config_3873_, v___y_3874_, v___y_3875_, v___y_3876_, v___y_3877_);
return v___x_3879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___boxed(lean_object* v_00_u03b1_3880_, lean_object* v_es_3881_, lean_object* v_givenNames_3882_, lean_object* v_k_3883_, lean_object* v_config_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_, lean_object* v___y_3888_, lean_object* v___y_3889_){
_start:
{
lean_object* v_res_3890_; 
v_res_3890_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2(v_00_u03b1_3880_, v_es_3881_, v_givenNames_3882_, v_k_3883_, v_config_3884_, v___y_3885_, v___y_3886_, v___y_3887_, v___y_3888_);
lean_dec(v___y_3888_);
lean_dec_ref(v___y_3887_);
lean_dec(v___y_3886_);
lean_dec_ref(v___y_3885_);
lean_dec_ref(v_config_3884_);
return v_res_3890_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(lean_object* v_mvarId_3891_, lean_object* v_x_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_){
_start:
{
lean_object* v___x_3898_; 
v___x_3898_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3891_, v_x_3892_, v___y_3893_, v___y_3894_, v___y_3895_, v___y_3896_);
if (lean_obj_tag(v___x_3898_) == 0)
{
lean_object* v_a_3899_; lean_object* v___x_3901_; uint8_t v_isShared_3902_; uint8_t v_isSharedCheck_3906_; 
v_a_3899_ = lean_ctor_get(v___x_3898_, 0);
v_isSharedCheck_3906_ = !lean_is_exclusive(v___x_3898_);
if (v_isSharedCheck_3906_ == 0)
{
v___x_3901_ = v___x_3898_;
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
else
{
lean_inc(v_a_3899_);
lean_dec(v___x_3898_);
v___x_3901_ = lean_box(0);
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
v_resetjp_3900_:
{
lean_object* v___x_3904_; 
if (v_isShared_3902_ == 0)
{
v___x_3904_ = v___x_3901_;
goto v_reusejp_3903_;
}
else
{
lean_object* v_reuseFailAlloc_3905_; 
v_reuseFailAlloc_3905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3905_, 0, v_a_3899_);
v___x_3904_ = v_reuseFailAlloc_3905_;
goto v_reusejp_3903_;
}
v_reusejp_3903_:
{
return v___x_3904_;
}
}
}
else
{
lean_object* v_a_3907_; lean_object* v___x_3909_; uint8_t v_isShared_3910_; uint8_t v_isSharedCheck_3914_; 
v_a_3907_ = lean_ctor_get(v___x_3898_, 0);
v_isSharedCheck_3914_ = !lean_is_exclusive(v___x_3898_);
if (v_isSharedCheck_3914_ == 0)
{
v___x_3909_ = v___x_3898_;
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
else
{
lean_inc(v_a_3907_);
lean_dec(v___x_3898_);
v___x_3909_ = lean_box(0);
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
v_resetjp_3908_:
{
lean_object* v___x_3912_; 
if (v_isShared_3910_ == 0)
{
v___x_3912_ = v___x_3909_;
goto v_reusejp_3911_;
}
else
{
lean_object* v_reuseFailAlloc_3913_; 
v_reuseFailAlloc_3913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3913_, 0, v_a_3907_);
v___x_3912_ = v_reuseFailAlloc_3913_;
goto v_reusejp_3911_;
}
v_reusejp_3911_:
{
return v___x_3912_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg___boxed(lean_object* v_mvarId_3915_, lean_object* v_x_3916_, lean_object* v___y_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_){
_start:
{
lean_object* v_res_3922_; 
v_res_3922_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_3915_, v_x_3916_, v___y_3917_, v___y_3918_, v___y_3919_, v___y_3920_);
lean_dec(v___y_3920_);
lean_dec_ref(v___y_3919_);
lean_dec(v___y_3918_);
lean_dec_ref(v___y_3917_);
return v_res_3922_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3(lean_object* v_00_u03b1_3923_, lean_object* v_mvarId_3924_, lean_object* v_x_3925_, lean_object* v___y_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_){
_start:
{
lean_object* v___x_3931_; 
v___x_3931_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_3924_, v_x_3925_, v___y_3926_, v___y_3927_, v___y_3928_, v___y_3929_);
return v___x_3931_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___boxed(lean_object* v_00_u03b1_3932_, lean_object* v_mvarId_3933_, lean_object* v_x_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_){
_start:
{
lean_object* v_res_3940_; 
v_res_3940_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3(v_00_u03b1_3932_, v_mvarId_3933_, v_x_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_);
lean_dec(v___y_3938_);
lean_dec_ref(v___y_3937_);
lean_dec(v___y_3936_);
lean_dec_ref(v___y_3935_);
return v_res_3940_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_x_3941_, lean_object* v_x_3942_, lean_object* v_x_3943_, lean_object* v_x_3944_){
_start:
{
lean_object* v_ks_3945_; lean_object* v_vs_3946_; lean_object* v___x_3948_; uint8_t v_isShared_3949_; uint8_t v_isSharedCheck_3970_; 
v_ks_3945_ = lean_ctor_get(v_x_3941_, 0);
v_vs_3946_ = lean_ctor_get(v_x_3941_, 1);
v_isSharedCheck_3970_ = !lean_is_exclusive(v_x_3941_);
if (v_isSharedCheck_3970_ == 0)
{
v___x_3948_ = v_x_3941_;
v_isShared_3949_ = v_isSharedCheck_3970_;
goto v_resetjp_3947_;
}
else
{
lean_inc(v_vs_3946_);
lean_inc(v_ks_3945_);
lean_dec(v_x_3941_);
v___x_3948_ = lean_box(0);
v_isShared_3949_ = v_isSharedCheck_3970_;
goto v_resetjp_3947_;
}
v_resetjp_3947_:
{
lean_object* v___x_3950_; uint8_t v___x_3951_; 
v___x_3950_ = lean_array_get_size(v_ks_3945_);
v___x_3951_ = lean_nat_dec_lt(v_x_3942_, v___x_3950_);
if (v___x_3951_ == 0)
{
lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___x_3955_; 
lean_dec(v_x_3942_);
v___x_3952_ = lean_array_push(v_ks_3945_, v_x_3943_);
v___x_3953_ = lean_array_push(v_vs_3946_, v_x_3944_);
if (v_isShared_3949_ == 0)
{
lean_ctor_set(v___x_3948_, 1, v___x_3953_);
lean_ctor_set(v___x_3948_, 0, v___x_3952_);
v___x_3955_ = v___x_3948_;
goto v_reusejp_3954_;
}
else
{
lean_object* v_reuseFailAlloc_3956_; 
v_reuseFailAlloc_3956_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3956_, 0, v___x_3952_);
lean_ctor_set(v_reuseFailAlloc_3956_, 1, v___x_3953_);
v___x_3955_ = v_reuseFailAlloc_3956_;
goto v_reusejp_3954_;
}
v_reusejp_3954_:
{
return v___x_3955_;
}
}
else
{
lean_object* v_k_x27_3957_; uint8_t v___x_3958_; 
v_k_x27_3957_ = lean_array_fget_borrowed(v_ks_3945_, v_x_3942_);
v___x_3958_ = l_Lean_instBEqMVarId_beq(v_x_3943_, v_k_x27_3957_);
if (v___x_3958_ == 0)
{
lean_object* v___x_3960_; 
if (v_isShared_3949_ == 0)
{
v___x_3960_ = v___x_3948_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_3964_; 
v_reuseFailAlloc_3964_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3964_, 0, v_ks_3945_);
lean_ctor_set(v_reuseFailAlloc_3964_, 1, v_vs_3946_);
v___x_3960_ = v_reuseFailAlloc_3964_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
lean_object* v___x_3961_; lean_object* v___x_3962_; 
v___x_3961_ = lean_unsigned_to_nat(1u);
v___x_3962_ = lean_nat_add(v_x_3942_, v___x_3961_);
lean_dec(v_x_3942_);
v_x_3941_ = v___x_3960_;
v_x_3942_ = v___x_3962_;
goto _start;
}
}
else
{
lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3968_; 
v___x_3965_ = lean_array_fset(v_ks_3945_, v_x_3942_, v_x_3943_);
v___x_3966_ = lean_array_fset(v_vs_3946_, v_x_3942_, v_x_3944_);
lean_dec(v_x_3942_);
if (v_isShared_3949_ == 0)
{
lean_ctor_set(v___x_3948_, 1, v___x_3966_);
lean_ctor_set(v___x_3948_, 0, v___x_3965_);
v___x_3968_ = v___x_3948_;
goto v_reusejp_3967_;
}
else
{
lean_object* v_reuseFailAlloc_3969_; 
v_reuseFailAlloc_3969_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3969_, 0, v___x_3965_);
lean_ctor_set(v_reuseFailAlloc_3969_, 1, v___x_3966_);
v___x_3968_ = v_reuseFailAlloc_3969_;
goto v_reusejp_3967_;
}
v_reusejp_3967_:
{
return v___x_3968_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(lean_object* v_n_3971_, lean_object* v_k_3972_, lean_object* v_v_3973_){
_start:
{
lean_object* v___x_3974_; lean_object* v___x_3975_; 
v___x_3974_ = lean_unsigned_to_nat(0u);
v___x_3975_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(v_n_3971_, v___x_3974_, v_k_3972_, v_v_3973_);
return v___x_3975_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_3976_; 
v___x_3976_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_3976_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(lean_object* v_x_3977_, size_t v_x_3978_, size_t v_x_3979_, lean_object* v_x_3980_, lean_object* v_x_3981_){
_start:
{
if (lean_obj_tag(v_x_3977_) == 0)
{
lean_object* v_es_3982_; size_t v___x_3983_; size_t v___x_3984_; lean_object* v_j_3985_; lean_object* v___x_3986_; uint8_t v___x_3987_; 
v_es_3982_ = lean_ctor_get(v_x_3977_, 0);
v___x_3983_ = ((size_t)31ULL);
v___x_3984_ = lean_usize_land(v_x_3978_, v___x_3983_);
v_j_3985_ = lean_usize_to_nat(v___x_3984_);
v___x_3986_ = lean_array_get_size(v_es_3982_);
v___x_3987_ = lean_nat_dec_lt(v_j_3985_, v___x_3986_);
if (v___x_3987_ == 0)
{
lean_dec(v_j_3985_);
lean_dec(v_x_3981_);
lean_dec(v_x_3980_);
return v_x_3977_;
}
else
{
lean_object* v___x_3989_; uint8_t v_isShared_3990_; uint8_t v_isSharedCheck_4026_; 
lean_inc_ref(v_es_3982_);
v_isSharedCheck_4026_ = !lean_is_exclusive(v_x_3977_);
if (v_isSharedCheck_4026_ == 0)
{
lean_object* v_unused_4027_; 
v_unused_4027_ = lean_ctor_get(v_x_3977_, 0);
lean_dec(v_unused_4027_);
v___x_3989_ = v_x_3977_;
v_isShared_3990_ = v_isSharedCheck_4026_;
goto v_resetjp_3988_;
}
else
{
lean_dec(v_x_3977_);
v___x_3989_ = lean_box(0);
v_isShared_3990_ = v_isSharedCheck_4026_;
goto v_resetjp_3988_;
}
v_resetjp_3988_:
{
lean_object* v_v_3991_; lean_object* v___x_3992_; lean_object* v_xs_x27_3993_; lean_object* v___y_3995_; 
v_v_3991_ = lean_array_fget(v_es_3982_, v_j_3985_);
v___x_3992_ = lean_box(0);
v_xs_x27_3993_ = lean_array_fset(v_es_3982_, v_j_3985_, v___x_3992_);
switch(lean_obj_tag(v_v_3991_))
{
case 0:
{
lean_object* v_key_4000_; lean_object* v_val_4001_; lean_object* v___x_4003_; uint8_t v_isShared_4004_; uint8_t v_isSharedCheck_4011_; 
v_key_4000_ = lean_ctor_get(v_v_3991_, 0);
v_val_4001_ = lean_ctor_get(v_v_3991_, 1);
v_isSharedCheck_4011_ = !lean_is_exclusive(v_v_3991_);
if (v_isSharedCheck_4011_ == 0)
{
v___x_4003_ = v_v_3991_;
v_isShared_4004_ = v_isSharedCheck_4011_;
goto v_resetjp_4002_;
}
else
{
lean_inc(v_val_4001_);
lean_inc(v_key_4000_);
lean_dec(v_v_3991_);
v___x_4003_ = lean_box(0);
v_isShared_4004_ = v_isSharedCheck_4011_;
goto v_resetjp_4002_;
}
v_resetjp_4002_:
{
uint8_t v___x_4005_; 
v___x_4005_ = l_Lean_instBEqMVarId_beq(v_x_3980_, v_key_4000_);
if (v___x_4005_ == 0)
{
lean_object* v___x_4006_; lean_object* v___x_4007_; 
lean_del_object(v___x_4003_);
v___x_4006_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_4000_, v_val_4001_, v_x_3980_, v_x_3981_);
v___x_4007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4007_, 0, v___x_4006_);
v___y_3995_ = v___x_4007_;
goto v___jp_3994_;
}
else
{
lean_object* v___x_4009_; 
lean_dec(v_val_4001_);
lean_dec(v_key_4000_);
if (v_isShared_4004_ == 0)
{
lean_ctor_set(v___x_4003_, 1, v_x_3981_);
lean_ctor_set(v___x_4003_, 0, v_x_3980_);
v___x_4009_ = v___x_4003_;
goto v_reusejp_4008_;
}
else
{
lean_object* v_reuseFailAlloc_4010_; 
v_reuseFailAlloc_4010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4010_, 0, v_x_3980_);
lean_ctor_set(v_reuseFailAlloc_4010_, 1, v_x_3981_);
v___x_4009_ = v_reuseFailAlloc_4010_;
goto v_reusejp_4008_;
}
v_reusejp_4008_:
{
v___y_3995_ = v___x_4009_;
goto v___jp_3994_;
}
}
}
}
case 1:
{
lean_object* v_node_4012_; lean_object* v___x_4014_; uint8_t v_isShared_4015_; uint8_t v_isSharedCheck_4024_; 
v_node_4012_ = lean_ctor_get(v_v_3991_, 0);
v_isSharedCheck_4024_ = !lean_is_exclusive(v_v_3991_);
if (v_isSharedCheck_4024_ == 0)
{
v___x_4014_ = v_v_3991_;
v_isShared_4015_ = v_isSharedCheck_4024_;
goto v_resetjp_4013_;
}
else
{
lean_inc(v_node_4012_);
lean_dec(v_v_3991_);
v___x_4014_ = lean_box(0);
v_isShared_4015_ = v_isSharedCheck_4024_;
goto v_resetjp_4013_;
}
v_resetjp_4013_:
{
size_t v___x_4016_; size_t v___x_4017_; size_t v___x_4018_; size_t v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4022_; 
v___x_4016_ = ((size_t)5ULL);
v___x_4017_ = lean_usize_shift_right(v_x_3978_, v___x_4016_);
v___x_4018_ = ((size_t)1ULL);
v___x_4019_ = lean_usize_add(v_x_3979_, v___x_4018_);
v___x_4020_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_node_4012_, v___x_4017_, v___x_4019_, v_x_3980_, v_x_3981_);
if (v_isShared_4015_ == 0)
{
lean_ctor_set(v___x_4014_, 0, v___x_4020_);
v___x_4022_ = v___x_4014_;
goto v_reusejp_4021_;
}
else
{
lean_object* v_reuseFailAlloc_4023_; 
v_reuseFailAlloc_4023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4023_, 0, v___x_4020_);
v___x_4022_ = v_reuseFailAlloc_4023_;
goto v_reusejp_4021_;
}
v_reusejp_4021_:
{
v___y_3995_ = v___x_4022_;
goto v___jp_3994_;
}
}
}
default: 
{
lean_object* v___x_4025_; 
v___x_4025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4025_, 0, v_x_3980_);
lean_ctor_set(v___x_4025_, 1, v_x_3981_);
v___y_3995_ = v___x_4025_;
goto v___jp_3994_;
}
}
v___jp_3994_:
{
lean_object* v___x_3996_; lean_object* v___x_3998_; 
v___x_3996_ = lean_array_fset(v_xs_x27_3993_, v_j_3985_, v___y_3995_);
lean_dec(v_j_3985_);
if (v_isShared_3990_ == 0)
{
lean_ctor_set(v___x_3989_, 0, v___x_3996_);
v___x_3998_ = v___x_3989_;
goto v_reusejp_3997_;
}
else
{
lean_object* v_reuseFailAlloc_3999_; 
v_reuseFailAlloc_3999_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3999_, 0, v___x_3996_);
v___x_3998_ = v_reuseFailAlloc_3999_;
goto v_reusejp_3997_;
}
v_reusejp_3997_:
{
return v___x_3998_;
}
}
}
}
}
else
{
lean_object* v_ks_4028_; lean_object* v_vs_4029_; lean_object* v___x_4031_; uint8_t v_isShared_4032_; uint8_t v_isSharedCheck_4047_; 
v_ks_4028_ = lean_ctor_get(v_x_3977_, 0);
v_vs_4029_ = lean_ctor_get(v_x_3977_, 1);
v_isSharedCheck_4047_ = !lean_is_exclusive(v_x_3977_);
if (v_isSharedCheck_4047_ == 0)
{
v___x_4031_ = v_x_3977_;
v_isShared_4032_ = v_isSharedCheck_4047_;
goto v_resetjp_4030_;
}
else
{
lean_inc(v_vs_4029_);
lean_inc(v_ks_4028_);
lean_dec(v_x_3977_);
v___x_4031_ = lean_box(0);
v_isShared_4032_ = v_isSharedCheck_4047_;
goto v_resetjp_4030_;
}
v_resetjp_4030_:
{
lean_object* v___x_4034_; 
if (v_isShared_4032_ == 0)
{
v___x_4034_ = v___x_4031_;
goto v_reusejp_4033_;
}
else
{
lean_object* v_reuseFailAlloc_4046_; 
v_reuseFailAlloc_4046_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4046_, 0, v_ks_4028_);
lean_ctor_set(v_reuseFailAlloc_4046_, 1, v_vs_4029_);
v___x_4034_ = v_reuseFailAlloc_4046_;
goto v_reusejp_4033_;
}
v_reusejp_4033_:
{
lean_object* v_newNode_4035_; size_t v___x_4036_; uint8_t v___x_4037_; 
v_newNode_4035_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(v___x_4034_, v_x_3980_, v_x_3981_);
v___x_4036_ = ((size_t)7ULL);
v___x_4037_ = lean_usize_dec_le(v___x_4036_, v_x_3979_);
if (v___x_4037_ == 0)
{
lean_object* v___x_4038_; lean_object* v___x_4039_; uint8_t v___x_4040_; 
v___x_4038_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_4035_);
v___x_4039_ = lean_unsigned_to_nat(4u);
v___x_4040_ = lean_nat_dec_lt(v___x_4038_, v___x_4039_);
lean_dec(v___x_4038_);
if (v___x_4040_ == 0)
{
lean_object* v_ks_4041_; lean_object* v_vs_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; 
v_ks_4041_ = lean_ctor_get(v_newNode_4035_, 0);
lean_inc_ref(v_ks_4041_);
v_vs_4042_ = lean_ctor_get(v_newNode_4035_, 1);
lean_inc_ref(v_vs_4042_);
lean_dec_ref(v_newNode_4035_);
v___x_4043_ = lean_unsigned_to_nat(0u);
v___x_4044_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0);
v___x_4045_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_x_3979_, v_ks_4041_, v_vs_4042_, v___x_4043_, v___x_4044_);
lean_dec_ref(v_vs_4042_);
lean_dec_ref(v_ks_4041_);
return v___x_4045_;
}
else
{
return v_newNode_4035_;
}
}
else
{
return v_newNode_4035_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(size_t v_depth_4048_, lean_object* v_keys_4049_, lean_object* v_vals_4050_, lean_object* v_i_4051_, lean_object* v_entries_4052_){
_start:
{
lean_object* v___x_4053_; uint8_t v___x_4054_; 
v___x_4053_ = lean_array_get_size(v_keys_4049_);
v___x_4054_ = lean_nat_dec_lt(v_i_4051_, v___x_4053_);
if (v___x_4054_ == 0)
{
lean_dec(v_i_4051_);
return v_entries_4052_;
}
else
{
lean_object* v_k_4055_; lean_object* v_v_4056_; uint64_t v___x_4057_; size_t v_h_4058_; size_t v___x_4059_; lean_object* v___x_4060_; size_t v___x_4061_; size_t v___x_4062_; size_t v___x_4063_; size_t v_h_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; 
v_k_4055_ = lean_array_fget_borrowed(v_keys_4049_, v_i_4051_);
v_v_4056_ = lean_array_fget_borrowed(v_vals_4050_, v_i_4051_);
v___x_4057_ = l_Lean_instHashableMVarId_hash(v_k_4055_);
v_h_4058_ = lean_uint64_to_usize(v___x_4057_);
v___x_4059_ = ((size_t)5ULL);
v___x_4060_ = lean_unsigned_to_nat(1u);
v___x_4061_ = ((size_t)1ULL);
v___x_4062_ = lean_usize_sub(v_depth_4048_, v___x_4061_);
v___x_4063_ = lean_usize_mul(v___x_4059_, v___x_4062_);
v_h_4064_ = lean_usize_shift_right(v_h_4058_, v___x_4063_);
v___x_4065_ = lean_nat_add(v_i_4051_, v___x_4060_);
lean_dec(v_i_4051_);
lean_inc(v_v_4056_);
lean_inc(v_k_4055_);
v___x_4066_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_entries_4052_, v_h_4064_, v_depth_4048_, v_k_4055_, v_v_4056_);
v_i_4051_ = v___x_4065_;
v_entries_4052_ = v___x_4066_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg___boxed(lean_object* v_depth_4068_, lean_object* v_keys_4069_, lean_object* v_vals_4070_, lean_object* v_i_4071_, lean_object* v_entries_4072_){
_start:
{
size_t v_depth_boxed_4073_; lean_object* v_res_4074_; 
v_depth_boxed_4073_ = lean_unbox_usize(v_depth_4068_);
lean_dec(v_depth_4068_);
v_res_4074_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_depth_boxed_4073_, v_keys_4069_, v_vals_4070_, v_i_4071_, v_entries_4072_);
lean_dec_ref(v_vals_4070_);
lean_dec_ref(v_keys_4069_);
return v_res_4074_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_x_4075_, lean_object* v_x_4076_, lean_object* v_x_4077_, lean_object* v_x_4078_, lean_object* v_x_4079_){
_start:
{
size_t v_x_2298__boxed_4080_; size_t v_x_2299__boxed_4081_; lean_object* v_res_4082_; 
v_x_2298__boxed_4080_ = lean_unbox_usize(v_x_4076_);
lean_dec(v_x_4076_);
v_x_2299__boxed_4081_ = lean_unbox_usize(v_x_4077_);
lean_dec(v_x_4077_);
v_res_4082_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_4075_, v_x_2298__boxed_4080_, v_x_2299__boxed_4081_, v_x_4078_, v_x_4079_);
return v_res_4082_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(lean_object* v_x_4083_, lean_object* v_x_4084_, lean_object* v_x_4085_){
_start:
{
uint64_t v___x_4086_; size_t v___x_4087_; size_t v___x_4088_; lean_object* v___x_4089_; 
v___x_4086_ = l_Lean_instHashableMVarId_hash(v_x_4084_);
v___x_4087_ = lean_uint64_to_usize(v___x_4086_);
v___x_4088_ = ((size_t)1ULL);
v___x_4089_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_4083_, v___x_4087_, v___x_4088_, v_x_4084_, v_x_4085_);
return v___x_4089_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(lean_object* v_mvarId_4090_, lean_object* v_val_4091_, lean_object* v___y_4092_){
_start:
{
lean_object* v___x_4094_; lean_object* v_mctx_4095_; lean_object* v_cache_4096_; lean_object* v_zetaDeltaFVarIds_4097_; lean_object* v_postponed_4098_; lean_object* v_diag_4099_; lean_object* v___x_4101_; uint8_t v_isShared_4102_; uint8_t v_isSharedCheck_4128_; 
v___x_4094_ = lean_st_ref_take(v___y_4092_);
v_mctx_4095_ = lean_ctor_get(v___x_4094_, 0);
v_cache_4096_ = lean_ctor_get(v___x_4094_, 1);
v_zetaDeltaFVarIds_4097_ = lean_ctor_get(v___x_4094_, 2);
v_postponed_4098_ = lean_ctor_get(v___x_4094_, 3);
v_diag_4099_ = lean_ctor_get(v___x_4094_, 4);
v_isSharedCheck_4128_ = !lean_is_exclusive(v___x_4094_);
if (v_isSharedCheck_4128_ == 0)
{
v___x_4101_ = v___x_4094_;
v_isShared_4102_ = v_isSharedCheck_4128_;
goto v_resetjp_4100_;
}
else
{
lean_inc(v_diag_4099_);
lean_inc(v_postponed_4098_);
lean_inc(v_zetaDeltaFVarIds_4097_);
lean_inc(v_cache_4096_);
lean_inc(v_mctx_4095_);
lean_dec(v___x_4094_);
v___x_4101_ = lean_box(0);
v_isShared_4102_ = v_isSharedCheck_4128_;
goto v_resetjp_4100_;
}
v_resetjp_4100_:
{
lean_object* v_depth_4103_; lean_object* v_levelAssignDepth_4104_; lean_object* v_lmvarCounter_4105_; lean_object* v_mvarCounter_4106_; lean_object* v_lDecls_4107_; lean_object* v_decls_4108_; lean_object* v_userNames_4109_; lean_object* v_lAssignment_4110_; lean_object* v_eAssignment_4111_; lean_object* v_dAssignment_4112_; lean_object* v_instanceTypedMVars_4113_; lean_object* v___x_4115_; uint8_t v_isShared_4116_; uint8_t v_isSharedCheck_4127_; 
v_depth_4103_ = lean_ctor_get(v_mctx_4095_, 0);
v_levelAssignDepth_4104_ = lean_ctor_get(v_mctx_4095_, 1);
v_lmvarCounter_4105_ = lean_ctor_get(v_mctx_4095_, 2);
v_mvarCounter_4106_ = lean_ctor_get(v_mctx_4095_, 3);
v_lDecls_4107_ = lean_ctor_get(v_mctx_4095_, 4);
v_decls_4108_ = lean_ctor_get(v_mctx_4095_, 5);
v_userNames_4109_ = lean_ctor_get(v_mctx_4095_, 6);
v_lAssignment_4110_ = lean_ctor_get(v_mctx_4095_, 7);
v_eAssignment_4111_ = lean_ctor_get(v_mctx_4095_, 8);
v_dAssignment_4112_ = lean_ctor_get(v_mctx_4095_, 9);
v_instanceTypedMVars_4113_ = lean_ctor_get(v_mctx_4095_, 10);
v_isSharedCheck_4127_ = !lean_is_exclusive(v_mctx_4095_);
if (v_isSharedCheck_4127_ == 0)
{
v___x_4115_ = v_mctx_4095_;
v_isShared_4116_ = v_isSharedCheck_4127_;
goto v_resetjp_4114_;
}
else
{
lean_inc(v_instanceTypedMVars_4113_);
lean_inc(v_dAssignment_4112_);
lean_inc(v_eAssignment_4111_);
lean_inc(v_lAssignment_4110_);
lean_inc(v_userNames_4109_);
lean_inc(v_decls_4108_);
lean_inc(v_lDecls_4107_);
lean_inc(v_mvarCounter_4106_);
lean_inc(v_lmvarCounter_4105_);
lean_inc(v_levelAssignDepth_4104_);
lean_inc(v_depth_4103_);
lean_dec(v_mctx_4095_);
v___x_4115_ = lean_box(0);
v_isShared_4116_ = v_isSharedCheck_4127_;
goto v_resetjp_4114_;
}
v_resetjp_4114_:
{
lean_object* v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4120_; 
v___x_4117_ = lean_box(0);
v___x_4118_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(v_eAssignment_4111_, v_mvarId_4090_, v_val_4091_);
if (v_isShared_4116_ == 0)
{
lean_ctor_set(v___x_4115_, 8, v___x_4118_);
v___x_4120_ = v___x_4115_;
goto v_reusejp_4119_;
}
else
{
lean_object* v_reuseFailAlloc_4126_; 
v_reuseFailAlloc_4126_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_4126_, 0, v_depth_4103_);
lean_ctor_set(v_reuseFailAlloc_4126_, 1, v_levelAssignDepth_4104_);
lean_ctor_set(v_reuseFailAlloc_4126_, 2, v_lmvarCounter_4105_);
lean_ctor_set(v_reuseFailAlloc_4126_, 3, v_mvarCounter_4106_);
lean_ctor_set(v_reuseFailAlloc_4126_, 4, v_lDecls_4107_);
lean_ctor_set(v_reuseFailAlloc_4126_, 5, v_decls_4108_);
lean_ctor_set(v_reuseFailAlloc_4126_, 6, v_userNames_4109_);
lean_ctor_set(v_reuseFailAlloc_4126_, 7, v_lAssignment_4110_);
lean_ctor_set(v_reuseFailAlloc_4126_, 8, v___x_4118_);
lean_ctor_set(v_reuseFailAlloc_4126_, 9, v_dAssignment_4112_);
lean_ctor_set(v_reuseFailAlloc_4126_, 10, v_instanceTypedMVars_4113_);
v___x_4120_ = v_reuseFailAlloc_4126_;
goto v_reusejp_4119_;
}
v_reusejp_4119_:
{
lean_object* v___x_4122_; 
if (v_isShared_4102_ == 0)
{
lean_ctor_set(v___x_4101_, 0, v___x_4120_);
v___x_4122_ = v___x_4101_;
goto v_reusejp_4121_;
}
else
{
lean_object* v_reuseFailAlloc_4125_; 
v_reuseFailAlloc_4125_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4125_, 0, v___x_4120_);
lean_ctor_set(v_reuseFailAlloc_4125_, 1, v_cache_4096_);
lean_ctor_set(v_reuseFailAlloc_4125_, 2, v_zetaDeltaFVarIds_4097_);
lean_ctor_set(v_reuseFailAlloc_4125_, 3, v_postponed_4098_);
lean_ctor_set(v_reuseFailAlloc_4125_, 4, v_diag_4099_);
v___x_4122_ = v_reuseFailAlloc_4125_;
goto v_reusejp_4121_;
}
v_reusejp_4121_:
{
lean_object* v___x_4123_; lean_object* v___x_4124_; 
v___x_4123_ = lean_st_ref_put(v___y_4092_, v___x_4122_);
v___x_4124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4124_, 0, v___x_4117_);
return v___x_4124_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg___boxed(lean_object* v_mvarId_4129_, lean_object* v_val_4130_, lean_object* v___y_4131_, lean_object* v___y_4132_){
_start:
{
lean_object* v_res_4133_; 
v_res_4133_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_4129_, v_val_4130_, v___y_4131_);
lean_dec(v___y_4131_);
return v_res_4133_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(size_t v_sz_4134_, size_t v_i_4135_, lean_object* v_bs_4136_){
_start:
{
uint8_t v___x_4137_; 
v___x_4137_ = lean_usize_dec_lt(v_i_4135_, v_sz_4134_);
if (v___x_4137_ == 0)
{
return v_bs_4136_;
}
else
{
lean_object* v_v_4138_; lean_object* v___x_4139_; lean_object* v_bs_x27_4140_; lean_object* v___x_4141_; size_t v___x_4142_; size_t v___x_4143_; lean_object* v___x_4144_; 
v_v_4138_ = lean_array_uget(v_bs_4136_, v_i_4135_);
v___x_4139_ = lean_unsigned_to_nat(0u);
v_bs_x27_4140_ = lean_array_uset(v_bs_4136_, v_i_4135_, v___x_4139_);
v___x_4141_ = l_Lean_Expr_fvar___override(v_v_4138_);
v___x_4142_ = ((size_t)1ULL);
v___x_4143_ = lean_usize_add(v_i_4135_, v___x_4142_);
v___x_4144_ = lean_array_uset(v_bs_x27_4140_, v_i_4135_, v___x_4141_);
v_i_4135_ = v___x_4143_;
v_bs_4136_ = v___x_4144_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0___boxed(lean_object* v_sz_4146_, lean_object* v_i_4147_, lean_object* v_bs_4148_){
_start:
{
size_t v_sz_boxed_4149_; size_t v_i_boxed_4150_; lean_object* v_res_4151_; 
v_sz_boxed_4149_ = lean_unbox_usize(v_sz_4146_);
lean_dec(v_sz_4146_);
v_i_boxed_4150_ = lean_unbox_usize(v_i_4147_);
lean_dec(v_i_4147_);
v_res_4151_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_boxed_4149_, v_i_boxed_4150_, v_bs_4148_);
return v_res_4151_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__0(lean_object* v___x_4152_, lean_object* v_mvarId_4153_, lean_object* v_a_4154_, lean_object* v___x_4155_, lean_object* v_fvarIds_4156_, lean_object* v_es_4157_, lean_object* v_givenNames_x27_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_){
_start:
{
lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4215_; uint8_t v___x_4216_; 
v___x_4164_ = lean_unsigned_to_nat(0u);
v___x_4165_ = lean_array_get_borrowed(v___x_4152_, v_es_4157_, v___x_4164_);
v___x_4215_ = lean_array_get_size(v_fvarIds_4156_);
v___x_4216_ = lean_nat_dec_eq(v___x_4215_, v___x_4164_);
if (v___x_4216_ == 0)
{
lean_dec(v___x_4155_);
goto v___jp_4166_;
}
else
{
uint8_t v___x_4217_; 
v___x_4217_ = lean_expr_eqv(v_a_4154_, v___x_4165_);
if (v___x_4217_ == 0)
{
lean_dec(v___x_4155_);
goto v___jp_4166_;
}
else
{
lean_object* v___x_4218_; 
lean_inc(v_mvarId_4153_);
v___x_4218_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4155_, v_mvarId_4153_, v___y_4159_, v___y_4160_, v___y_4161_, v___y_4162_);
if (lean_obj_tag(v___x_4218_) == 0)
{
lean_dec_ref_known(v___x_4218_, 1);
goto v___jp_4166_;
}
else
{
lean_object* v_a_4219_; lean_object* v___x_4221_; uint8_t v_isShared_4222_; uint8_t v_isSharedCheck_4226_; 
lean_dec(v_givenNames_x27_4158_);
lean_dec_ref(v_fvarIds_4156_);
lean_dec(v_mvarId_4153_);
v_a_4219_ = lean_ctor_get(v___x_4218_, 0);
v_isSharedCheck_4226_ = !lean_is_exclusive(v___x_4218_);
if (v_isSharedCheck_4226_ == 0)
{
v___x_4221_ = v___x_4218_;
v_isShared_4222_ = v_isSharedCheck_4226_;
goto v_resetjp_4220_;
}
else
{
lean_inc(v_a_4219_);
lean_dec(v___x_4218_);
v___x_4221_ = lean_box(0);
v_isShared_4222_ = v_isSharedCheck_4226_;
goto v_resetjp_4220_;
}
v_resetjp_4220_:
{
lean_object* v___x_4224_; 
if (v_isShared_4222_ == 0)
{
v___x_4224_ = v___x_4221_;
goto v_reusejp_4223_;
}
else
{
lean_object* v_reuseFailAlloc_4225_; 
v_reuseFailAlloc_4225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4225_, 0, v_a_4219_);
v___x_4224_ = v_reuseFailAlloc_4225_;
goto v_reusejp_4223_;
}
v_reusejp_4223_:
{
return v___x_4224_;
}
}
}
}
}
v___jp_4166_:
{
lean_object* v___x_4167_; 
lean_inc(v_mvarId_4153_);
v___x_4167_ = l_Lean_MVarId_getTag(v_mvarId_4153_, v___y_4159_, v___y_4160_, v___y_4161_, v___y_4162_);
if (lean_obj_tag(v___x_4167_) == 0)
{
lean_object* v_a_4168_; lean_object* v___x_4169_; 
v_a_4168_ = lean_ctor_get(v___x_4167_, 0);
lean_inc(v_a_4168_);
lean_dec_ref_known(v___x_4167_, 1);
lean_inc(v___x_4165_);
v___x_4169_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_4165_, v_a_4168_, v___y_4159_, v___y_4160_, v___y_4161_, v___y_4162_);
if (lean_obj_tag(v___x_4169_) == 0)
{
lean_object* v_a_4170_; size_t v_sz_4171_; size_t v___x_4172_; lean_object* v___x_4173_; uint8_t v___x_4174_; uint8_t v___x_4175_; uint8_t v___x_4176_; lean_object* v___x_4177_; 
v_a_4170_ = lean_ctor_get(v___x_4169_, 0);
lean_inc_n(v_a_4170_, 2);
lean_dec_ref_known(v___x_4169_, 1);
v_sz_4171_ = lean_array_size(v_fvarIds_4156_);
v___x_4172_ = ((size_t)0ULL);
lean_inc_ref(v_fvarIds_4156_);
v___x_4173_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_4171_, v___x_4172_, v_fvarIds_4156_);
v___x_4174_ = 0;
v___x_4175_ = 1;
v___x_4176_ = 1;
v___x_4177_ = l_Lean_Meta_mkLetFVars(v___x_4173_, v_a_4170_, v___x_4174_, v___x_4175_, v___x_4176_, v___y_4159_, v___y_4160_, v___y_4161_, v___y_4162_);
lean_dec_ref(v___x_4173_);
if (lean_obj_tag(v___x_4177_) == 0)
{
lean_object* v_a_4178_; lean_object* v___x_4179_; lean_object* v___x_4181_; uint8_t v_isShared_4182_; uint8_t v_isSharedCheck_4189_; 
v_a_4178_ = lean_ctor_get(v___x_4177_, 0);
lean_inc(v_a_4178_);
lean_dec_ref_known(v___x_4177_, 1);
v___x_4179_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_4153_, v_a_4178_, v___y_4160_);
v_isSharedCheck_4189_ = !lean_is_exclusive(v___x_4179_);
if (v_isSharedCheck_4189_ == 0)
{
lean_object* v_unused_4190_; 
v_unused_4190_ = lean_ctor_get(v___x_4179_, 0);
lean_dec(v_unused_4190_);
v___x_4181_ = v___x_4179_;
v_isShared_4182_ = v_isSharedCheck_4189_;
goto v_resetjp_4180_;
}
else
{
lean_dec(v___x_4179_);
v___x_4181_ = lean_box(0);
v_isShared_4182_ = v_isSharedCheck_4189_;
goto v_resetjp_4180_;
}
v_resetjp_4180_:
{
lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v___x_4187_; 
v___x_4183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4183_, 0, v_fvarIds_4156_);
lean_ctor_set(v___x_4183_, 1, v_givenNames_x27_4158_);
v___x_4184_ = l_Lean_Expr_mvarId_x21(v_a_4170_);
lean_dec(v_a_4170_);
v___x_4185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4185_, 0, v___x_4183_);
lean_ctor_set(v___x_4185_, 1, v___x_4184_);
if (v_isShared_4182_ == 0)
{
lean_ctor_set(v___x_4181_, 0, v___x_4185_);
v___x_4187_ = v___x_4181_;
goto v_reusejp_4186_;
}
else
{
lean_object* v_reuseFailAlloc_4188_; 
v_reuseFailAlloc_4188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4188_, 0, v___x_4185_);
v___x_4187_ = v_reuseFailAlloc_4188_;
goto v_reusejp_4186_;
}
v_reusejp_4186_:
{
return v___x_4187_;
}
}
}
else
{
lean_object* v_a_4191_; lean_object* v___x_4193_; uint8_t v_isShared_4194_; uint8_t v_isSharedCheck_4198_; 
lean_dec(v_a_4170_);
lean_dec(v_givenNames_x27_4158_);
lean_dec_ref(v_fvarIds_4156_);
lean_dec(v_mvarId_4153_);
v_a_4191_ = lean_ctor_get(v___x_4177_, 0);
v_isSharedCheck_4198_ = !lean_is_exclusive(v___x_4177_);
if (v_isSharedCheck_4198_ == 0)
{
v___x_4193_ = v___x_4177_;
v_isShared_4194_ = v_isSharedCheck_4198_;
goto v_resetjp_4192_;
}
else
{
lean_inc(v_a_4191_);
lean_dec(v___x_4177_);
v___x_4193_ = lean_box(0);
v_isShared_4194_ = v_isSharedCheck_4198_;
goto v_resetjp_4192_;
}
v_resetjp_4192_:
{
lean_object* v___x_4196_; 
if (v_isShared_4194_ == 0)
{
v___x_4196_ = v___x_4193_;
goto v_reusejp_4195_;
}
else
{
lean_object* v_reuseFailAlloc_4197_; 
v_reuseFailAlloc_4197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4197_, 0, v_a_4191_);
v___x_4196_ = v_reuseFailAlloc_4197_;
goto v_reusejp_4195_;
}
v_reusejp_4195_:
{
return v___x_4196_;
}
}
}
}
else
{
lean_object* v_a_4199_; lean_object* v___x_4201_; uint8_t v_isShared_4202_; uint8_t v_isSharedCheck_4206_; 
lean_dec(v_givenNames_x27_4158_);
lean_dec_ref(v_fvarIds_4156_);
lean_dec(v_mvarId_4153_);
v_a_4199_ = lean_ctor_get(v___x_4169_, 0);
v_isSharedCheck_4206_ = !lean_is_exclusive(v___x_4169_);
if (v_isSharedCheck_4206_ == 0)
{
v___x_4201_ = v___x_4169_;
v_isShared_4202_ = v_isSharedCheck_4206_;
goto v_resetjp_4200_;
}
else
{
lean_inc(v_a_4199_);
lean_dec(v___x_4169_);
v___x_4201_ = lean_box(0);
v_isShared_4202_ = v_isSharedCheck_4206_;
goto v_resetjp_4200_;
}
v_resetjp_4200_:
{
lean_object* v___x_4204_; 
if (v_isShared_4202_ == 0)
{
v___x_4204_ = v___x_4201_;
goto v_reusejp_4203_;
}
else
{
lean_object* v_reuseFailAlloc_4205_; 
v_reuseFailAlloc_4205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4205_, 0, v_a_4199_);
v___x_4204_ = v_reuseFailAlloc_4205_;
goto v_reusejp_4203_;
}
v_reusejp_4203_:
{
return v___x_4204_;
}
}
}
}
else
{
lean_object* v_a_4207_; lean_object* v___x_4209_; uint8_t v_isShared_4210_; uint8_t v_isSharedCheck_4214_; 
lean_dec(v_givenNames_x27_4158_);
lean_dec_ref(v_fvarIds_4156_);
lean_dec(v_mvarId_4153_);
v_a_4207_ = lean_ctor_get(v___x_4167_, 0);
v_isSharedCheck_4214_ = !lean_is_exclusive(v___x_4167_);
if (v_isSharedCheck_4214_ == 0)
{
v___x_4209_ = v___x_4167_;
v_isShared_4210_ = v_isSharedCheck_4214_;
goto v_resetjp_4208_;
}
else
{
lean_inc(v_a_4207_);
lean_dec(v___x_4167_);
v___x_4209_ = lean_box(0);
v_isShared_4210_ = v_isSharedCheck_4214_;
goto v_resetjp_4208_;
}
v_resetjp_4208_:
{
lean_object* v___x_4212_; 
if (v_isShared_4210_ == 0)
{
v___x_4212_ = v___x_4209_;
goto v_reusejp_4211_;
}
else
{
lean_object* v_reuseFailAlloc_4213_; 
v_reuseFailAlloc_4213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4213_, 0, v_a_4207_);
v___x_4212_ = v_reuseFailAlloc_4213_;
goto v_reusejp_4211_;
}
v_reusejp_4211_:
{
return v___x_4212_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__0___boxed(lean_object* v___x_4227_, lean_object* v_mvarId_4228_, lean_object* v_a_4229_, lean_object* v___x_4230_, lean_object* v_fvarIds_4231_, lean_object* v_es_4232_, lean_object* v_givenNames_x27_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_, lean_object* v___y_4237_, lean_object* v___y_4238_){
_start:
{
lean_object* v_res_4239_; 
v_res_4239_ = l_Lean_MVarId_extractLets___lam__0(v___x_4227_, v_mvarId_4228_, v_a_4229_, v___x_4230_, v_fvarIds_4231_, v_es_4232_, v_givenNames_x27_4233_, v___y_4234_, v___y_4235_, v___y_4236_, v___y_4237_);
lean_dec(v___y_4237_);
lean_dec_ref(v___y_4236_);
lean_dec(v___y_4235_);
lean_dec_ref(v___y_4234_);
lean_dec_ref(v_es_4232_);
lean_dec_ref(v_a_4229_);
lean_dec_ref(v___x_4227_);
return v_res_4239_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__1(lean_object* v_mvarId_4240_, lean_object* v___x_4241_, lean_object* v___x_4242_, lean_object* v_givenNames_4243_, lean_object* v_config_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_){
_start:
{
lean_object* v___x_4250_; 
lean_inc(v___x_4241_);
lean_inc(v_mvarId_4240_);
v___x_4250_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4240_, v___x_4241_, v___y_4245_, v___y_4246_, v___y_4247_, v___y_4248_);
if (lean_obj_tag(v___x_4250_) == 0)
{
lean_object* v___x_4251_; 
lean_dec_ref_known(v___x_4250_, 1);
lean_inc(v_mvarId_4240_);
v___x_4251_ = l_Lean_MVarId_getType(v_mvarId_4240_, v___y_4245_, v___y_4246_, v___y_4247_, v___y_4248_);
if (lean_obj_tag(v___x_4251_) == 0)
{
lean_object* v_a_4252_; lean_object* v___f_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; lean_object* v___x_4256_; lean_object* v___x_4257_; 
v_a_4252_ = lean_ctor_get(v___x_4251_, 0);
lean_inc_n(v_a_4252_, 2);
lean_dec_ref_known(v___x_4251_, 1);
v___f_4253_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLets___lam__0___boxed), 12, 4);
lean_closure_set(v___f_4253_, 0, v___x_4242_);
lean_closure_set(v___f_4253_, 1, v_mvarId_4240_);
lean_closure_set(v___f_4253_, 2, v_a_4252_);
lean_closure_set(v___f_4253_, 3, v___x_4241_);
v___x_4254_ = lean_unsigned_to_nat(1u);
v___x_4255_ = lean_mk_empty_array_with_capacity(v___x_4254_);
v___x_4256_ = lean_array_push(v___x_4255_, v_a_4252_);
v___x_4257_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_4256_, v_givenNames_4243_, v___f_4253_, v_config_4244_, v___y_4245_, v___y_4246_, v___y_4247_, v___y_4248_);
return v___x_4257_;
}
else
{
lean_object* v_a_4258_; lean_object* v___x_4260_; uint8_t v_isShared_4261_; uint8_t v_isSharedCheck_4265_; 
lean_dec(v_givenNames_4243_);
lean_dec_ref(v___x_4242_);
lean_dec(v___x_4241_);
lean_dec(v_mvarId_4240_);
v_a_4258_ = lean_ctor_get(v___x_4251_, 0);
v_isSharedCheck_4265_ = !lean_is_exclusive(v___x_4251_);
if (v_isSharedCheck_4265_ == 0)
{
v___x_4260_ = v___x_4251_;
v_isShared_4261_ = v_isSharedCheck_4265_;
goto v_resetjp_4259_;
}
else
{
lean_inc(v_a_4258_);
lean_dec(v___x_4251_);
v___x_4260_ = lean_box(0);
v_isShared_4261_ = v_isSharedCheck_4265_;
goto v_resetjp_4259_;
}
v_resetjp_4259_:
{
lean_object* v___x_4263_; 
if (v_isShared_4261_ == 0)
{
v___x_4263_ = v___x_4260_;
goto v_reusejp_4262_;
}
else
{
lean_object* v_reuseFailAlloc_4264_; 
v_reuseFailAlloc_4264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4264_, 0, v_a_4258_);
v___x_4263_ = v_reuseFailAlloc_4264_;
goto v_reusejp_4262_;
}
v_reusejp_4262_:
{
return v___x_4263_;
}
}
}
}
else
{
lean_object* v_a_4266_; lean_object* v___x_4268_; uint8_t v_isShared_4269_; uint8_t v_isSharedCheck_4273_; 
lean_dec(v_givenNames_4243_);
lean_dec_ref(v___x_4242_);
lean_dec(v___x_4241_);
lean_dec(v_mvarId_4240_);
v_a_4266_ = lean_ctor_get(v___x_4250_, 0);
v_isSharedCheck_4273_ = !lean_is_exclusive(v___x_4250_);
if (v_isSharedCheck_4273_ == 0)
{
v___x_4268_ = v___x_4250_;
v_isShared_4269_ = v_isSharedCheck_4273_;
goto v_resetjp_4267_;
}
else
{
lean_inc(v_a_4266_);
lean_dec(v___x_4250_);
v___x_4268_ = lean_box(0);
v_isShared_4269_ = v_isSharedCheck_4273_;
goto v_resetjp_4267_;
}
v_resetjp_4267_:
{
lean_object* v___x_4271_; 
if (v_isShared_4269_ == 0)
{
v___x_4271_ = v___x_4268_;
goto v_reusejp_4270_;
}
else
{
lean_object* v_reuseFailAlloc_4272_; 
v_reuseFailAlloc_4272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4272_, 0, v_a_4266_);
v___x_4271_ = v_reuseFailAlloc_4272_;
goto v_reusejp_4270_;
}
v_reusejp_4270_:
{
return v___x_4271_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__1___boxed(lean_object* v_mvarId_4274_, lean_object* v___x_4275_, lean_object* v___x_4276_, lean_object* v_givenNames_4277_, lean_object* v_config_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_, lean_object* v___y_4281_, lean_object* v___y_4282_, lean_object* v___y_4283_){
_start:
{
lean_object* v_res_4284_; 
v_res_4284_ = l_Lean_MVarId_extractLets___lam__1(v_mvarId_4274_, v___x_4275_, v___x_4276_, v_givenNames_4277_, v_config_4278_, v___y_4279_, v___y_4280_, v___y_4281_, v___y_4282_);
lean_dec(v___y_4282_);
lean_dec_ref(v___y_4281_);
lean_dec(v___y_4280_);
lean_dec_ref(v___y_4279_);
lean_dec_ref(v_config_4278_);
return v_res_4284_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets(lean_object* v_mvarId_4288_, lean_object* v_givenNames_4289_, lean_object* v_config_4290_, lean_object* v_a_4291_, lean_object* v_a_4292_, lean_object* v_a_4293_, lean_object* v_a_4294_){
_start:
{
lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___f_4298_; lean_object* v___x_4299_; 
v___x_4296_ = l_Lean_instInhabitedExpr;
v___x_4297_ = ((lean_object*)(l_Lean_MVarId_extractLets___closed__1));
lean_inc(v_mvarId_4288_);
v___f_4298_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLets___lam__1___boxed), 10, 5);
lean_closure_set(v___f_4298_, 0, v_mvarId_4288_);
lean_closure_set(v___f_4298_, 1, v___x_4297_);
lean_closure_set(v___f_4298_, 2, v___x_4296_);
lean_closure_set(v___f_4298_, 3, v_givenNames_4289_);
lean_closure_set(v___f_4298_, 4, v_config_4290_);
v___x_4299_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4288_, v___f_4298_, v_a_4291_, v_a_4292_, v_a_4293_, v_a_4294_);
return v___x_4299_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___boxed(lean_object* v_mvarId_4300_, lean_object* v_givenNames_4301_, lean_object* v_config_4302_, lean_object* v_a_4303_, lean_object* v_a_4304_, lean_object* v_a_4305_, lean_object* v_a_4306_, lean_object* v_a_4307_){
_start:
{
lean_object* v_res_4308_; 
v_res_4308_ = l_Lean_MVarId_extractLets(v_mvarId_4300_, v_givenNames_4301_, v_config_4302_, v_a_4303_, v_a_4304_, v_a_4305_, v_a_4306_);
lean_dec(v_a_4306_);
lean_dec_ref(v_a_4305_);
lean_dec(v_a_4304_);
lean_dec_ref(v_a_4303_);
return v_res_4308_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1(lean_object* v_mvarId_4309_, lean_object* v_val_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_){
_start:
{
lean_object* v___x_4316_; 
v___x_4316_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_4309_, v_val_4310_, v___y_4312_);
return v___x_4316_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___boxed(lean_object* v_mvarId_4317_, lean_object* v_val_4318_, lean_object* v___y_4319_, lean_object* v___y_4320_, lean_object* v___y_4321_, lean_object* v___y_4322_, lean_object* v___y_4323_){
_start:
{
lean_object* v_res_4324_; 
v_res_4324_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1(v_mvarId_4317_, v_val_4318_, v___y_4319_, v___y_4320_, v___y_4321_, v___y_4322_);
lean_dec(v___y_4322_);
lean_dec_ref(v___y_4321_);
lean_dec(v___y_4320_);
lean_dec_ref(v___y_4319_);
return v_res_4324_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1(lean_object* v_00_u03b2_4325_, lean_object* v_x_4326_, lean_object* v_x_4327_, lean_object* v_x_4328_){
_start:
{
lean_object* v___x_4329_; 
v___x_4329_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(v_x_4326_, v_x_4327_, v_x_4328_);
return v___x_4329_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4(lean_object* v_00_u03b2_4330_, lean_object* v_x_4331_, size_t v_x_4332_, size_t v_x_4333_, lean_object* v_x_4334_, lean_object* v_x_4335_){
_start:
{
lean_object* v___x_4336_; 
v___x_4336_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_4331_, v_x_4332_, v_x_4333_, v_x_4334_, v_x_4335_);
return v___x_4336_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___boxed(lean_object* v_00_u03b2_4337_, lean_object* v_x_4338_, lean_object* v_x_4339_, lean_object* v_x_4340_, lean_object* v_x_4341_, lean_object* v_x_4342_){
_start:
{
size_t v_x_2788__boxed_4343_; size_t v_x_2789__boxed_4344_; lean_object* v_res_4345_; 
v_x_2788__boxed_4343_ = lean_unbox_usize(v_x_4339_);
lean_dec(v_x_4339_);
v_x_2789__boxed_4344_ = lean_unbox_usize(v_x_4340_);
lean_dec(v_x_4340_);
v_res_4345_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4(v_00_u03b2_4337_, v_x_4338_, v_x_2788__boxed_4343_, v_x_2789__boxed_4344_, v_x_4341_, v_x_4342_);
return v_res_4345_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5(lean_object* v_00_u03b2_4346_, lean_object* v_n_4347_, lean_object* v_k_4348_, lean_object* v_v_4349_){
_start:
{
lean_object* v___x_4350_; 
v___x_4350_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(v_n_4347_, v_k_4348_, v_v_4349_);
return v___x_4350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6(lean_object* v_00_u03b2_4351_, size_t v_depth_4352_, lean_object* v_keys_4353_, lean_object* v_vals_4354_, lean_object* v_heq_4355_, lean_object* v_i_4356_, lean_object* v_entries_4357_){
_start:
{
lean_object* v___x_4358_; 
v___x_4358_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_depth_4352_, v_keys_4353_, v_vals_4354_, v_i_4356_, v_entries_4357_);
return v___x_4358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___boxed(lean_object* v_00_u03b2_4359_, lean_object* v_depth_4360_, lean_object* v_keys_4361_, lean_object* v_vals_4362_, lean_object* v_heq_4363_, lean_object* v_i_4364_, lean_object* v_entries_4365_){
_start:
{
size_t v_depth_boxed_4366_; lean_object* v_res_4367_; 
v_depth_boxed_4366_ = lean_unbox_usize(v_depth_4360_);
lean_dec(v_depth_4360_);
v_res_4367_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6(v_00_u03b2_4359_, v_depth_boxed_4366_, v_keys_4361_, v_vals_4362_, v_heq_4363_, v_i_4364_, v_entries_4365_);
lean_dec_ref(v_vals_4362_);
lean_dec_ref(v_keys_4361_);
return v_res_4367_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_4368_, lean_object* v_x_4369_, lean_object* v_x_4370_, lean_object* v_x_4371_, lean_object* v_x_4372_){
_start:
{
lean_object* v___x_4373_; 
v___x_4373_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(v_x_4369_, v_x_4370_, v_x_4371_, v_x_4372_);
return v___x_4373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(size_t v_sz_4374_, size_t v_i_4375_, lean_object* v_bs_4376_){
_start:
{
uint8_t v___x_4377_; 
v___x_4377_ = lean_usize_dec_lt(v_i_4375_, v_sz_4374_);
if (v___x_4377_ == 0)
{
return v_bs_4376_;
}
else
{
lean_object* v_v_4378_; lean_object* v___x_4379_; lean_object* v_bs_x27_4380_; lean_object* v___x_4381_; size_t v___x_4382_; size_t v___x_4383_; lean_object* v___x_4384_; 
v_v_4378_ = lean_array_uget(v_bs_4376_, v_i_4375_);
v___x_4379_ = lean_unsigned_to_nat(0u);
v_bs_x27_4380_ = lean_array_uset(v_bs_4376_, v_i_4375_, v___x_4379_);
v___x_4381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4381_, 0, v_v_4378_);
v___x_4382_ = ((size_t)1ULL);
v___x_4383_ = lean_usize_add(v_i_4375_, v___x_4382_);
v___x_4384_ = lean_array_uset(v_bs_x27_4380_, v_i_4375_, v___x_4381_);
v_i_4375_ = v___x_4383_;
v_bs_4376_ = v___x_4384_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0___boxed(lean_object* v_sz_4386_, lean_object* v_i_4387_, lean_object* v_bs_4388_){
_start:
{
size_t v_sz_boxed_4389_; size_t v_i_boxed_4390_; lean_object* v_res_4391_; 
v_sz_boxed_4389_ = lean_unbox_usize(v_sz_4386_);
lean_dec(v_sz_4386_);
v_i_boxed_4390_ = lean_unbox_usize(v_i_4387_);
lean_dec(v_i_4387_);
v_res_4391_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_boxed_4389_, v_i_boxed_4390_, v_bs_4388_);
return v_res_4391_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__0(lean_object* v_mvarId_4392_, lean_object* v_fvars_4393_, lean_object* v_fvarIds_4394_, lean_object* v_givenNames_x27_4395_, lean_object* v_targetNew_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_){
_start:
{
lean_object* v___x_4402_; 
lean_inc(v_mvarId_4392_);
v___x_4402_ = l_Lean_MVarId_getTag(v_mvarId_4392_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_);
if (lean_obj_tag(v___x_4402_) == 0)
{
lean_object* v_a_4403_; lean_object* v___x_4404_; 
v_a_4403_ = lean_ctor_get(v___x_4402_, 0);
lean_inc(v_a_4403_);
lean_dec_ref_known(v___x_4402_, 1);
v___x_4404_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_targetNew_4396_, v_a_4403_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_);
if (lean_obj_tag(v___x_4404_) == 0)
{
lean_object* v_a_4405_; size_t v_sz_4406_; size_t v___x_4407_; lean_object* v___x_4408_; uint8_t v___x_4409_; uint8_t v___x_4410_; uint8_t v___x_4411_; lean_object* v___x_4412_; 
v_a_4405_ = lean_ctor_get(v___x_4404_, 0);
lean_inc_n(v_a_4405_, 2);
lean_dec_ref_known(v___x_4404_, 1);
v_sz_4406_ = lean_array_size(v_fvarIds_4394_);
v___x_4407_ = ((size_t)0ULL);
lean_inc_ref(v_fvarIds_4394_);
v___x_4408_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_4406_, v___x_4407_, v_fvarIds_4394_);
v___x_4409_ = 0;
v___x_4410_ = 1;
v___x_4411_ = 1;
v___x_4412_ = l_Lean_Meta_mkLetFVars(v___x_4408_, v_a_4405_, v___x_4409_, v___x_4410_, v___x_4411_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_);
lean_dec_ref(v___x_4408_);
if (lean_obj_tag(v___x_4412_) == 0)
{
lean_object* v_a_4413_; lean_object* v___x_4414_; lean_object* v___x_4416_; uint8_t v_isShared_4417_; uint8_t v_isSharedCheck_4427_; 
v_a_4413_ = lean_ctor_get(v___x_4412_, 0);
lean_inc(v_a_4413_);
lean_dec_ref_known(v___x_4412_, 1);
v___x_4414_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_4392_, v_a_4413_, v___y_4398_);
v_isSharedCheck_4427_ = !lean_is_exclusive(v___x_4414_);
if (v_isSharedCheck_4427_ == 0)
{
lean_object* v_unused_4428_; 
v_unused_4428_ = lean_ctor_get(v___x_4414_, 0);
lean_dec(v_unused_4428_);
v___x_4416_ = v___x_4414_;
v_isShared_4417_ = v_isSharedCheck_4427_;
goto v_resetjp_4415_;
}
else
{
lean_dec(v___x_4414_);
v___x_4416_ = lean_box(0);
v_isShared_4417_ = v_isSharedCheck_4427_;
goto v_resetjp_4415_;
}
v_resetjp_4415_:
{
lean_object* v___x_4418_; size_t v_sz_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4425_; 
v___x_4418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4418_, 0, v_fvarIds_4394_);
lean_ctor_set(v___x_4418_, 1, v_givenNames_x27_4395_);
v_sz_4419_ = lean_array_size(v_fvars_4393_);
v___x_4420_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_4419_, v___x_4407_, v_fvars_4393_);
v___x_4421_ = l_Lean_Expr_mvarId_x21(v_a_4405_);
lean_dec(v_a_4405_);
v___x_4422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4422_, 0, v___x_4420_);
lean_ctor_set(v___x_4422_, 1, v___x_4421_);
v___x_4423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4423_, 0, v___x_4418_);
lean_ctor_set(v___x_4423_, 1, v___x_4422_);
if (v_isShared_4417_ == 0)
{
lean_ctor_set(v___x_4416_, 0, v___x_4423_);
v___x_4425_ = v___x_4416_;
goto v_reusejp_4424_;
}
else
{
lean_object* v_reuseFailAlloc_4426_; 
v_reuseFailAlloc_4426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4426_, 0, v___x_4423_);
v___x_4425_ = v_reuseFailAlloc_4426_;
goto v_reusejp_4424_;
}
v_reusejp_4424_:
{
return v___x_4425_;
}
}
}
else
{
lean_object* v_a_4429_; lean_object* v___x_4431_; uint8_t v_isShared_4432_; uint8_t v_isSharedCheck_4436_; 
lean_dec(v_a_4405_);
lean_dec(v_givenNames_x27_4395_);
lean_dec_ref(v_fvarIds_4394_);
lean_dec_ref(v_fvars_4393_);
lean_dec(v_mvarId_4392_);
v_a_4429_ = lean_ctor_get(v___x_4412_, 0);
v_isSharedCheck_4436_ = !lean_is_exclusive(v___x_4412_);
if (v_isSharedCheck_4436_ == 0)
{
v___x_4431_ = v___x_4412_;
v_isShared_4432_ = v_isSharedCheck_4436_;
goto v_resetjp_4430_;
}
else
{
lean_inc(v_a_4429_);
lean_dec(v___x_4412_);
v___x_4431_ = lean_box(0);
v_isShared_4432_ = v_isSharedCheck_4436_;
goto v_resetjp_4430_;
}
v_resetjp_4430_:
{
lean_object* v___x_4434_; 
if (v_isShared_4432_ == 0)
{
v___x_4434_ = v___x_4431_;
goto v_reusejp_4433_;
}
else
{
lean_object* v_reuseFailAlloc_4435_; 
v_reuseFailAlloc_4435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4435_, 0, v_a_4429_);
v___x_4434_ = v_reuseFailAlloc_4435_;
goto v_reusejp_4433_;
}
v_reusejp_4433_:
{
return v___x_4434_;
}
}
}
}
else
{
lean_object* v_a_4437_; lean_object* v___x_4439_; uint8_t v_isShared_4440_; uint8_t v_isSharedCheck_4444_; 
lean_dec(v_givenNames_x27_4395_);
lean_dec_ref(v_fvarIds_4394_);
lean_dec_ref(v_fvars_4393_);
lean_dec(v_mvarId_4392_);
v_a_4437_ = lean_ctor_get(v___x_4404_, 0);
v_isSharedCheck_4444_ = !lean_is_exclusive(v___x_4404_);
if (v_isSharedCheck_4444_ == 0)
{
v___x_4439_ = v___x_4404_;
v_isShared_4440_ = v_isSharedCheck_4444_;
goto v_resetjp_4438_;
}
else
{
lean_inc(v_a_4437_);
lean_dec(v___x_4404_);
v___x_4439_ = lean_box(0);
v_isShared_4440_ = v_isSharedCheck_4444_;
goto v_resetjp_4438_;
}
v_resetjp_4438_:
{
lean_object* v___x_4442_; 
if (v_isShared_4440_ == 0)
{
v___x_4442_ = v___x_4439_;
goto v_reusejp_4441_;
}
else
{
lean_object* v_reuseFailAlloc_4443_; 
v_reuseFailAlloc_4443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4443_, 0, v_a_4437_);
v___x_4442_ = v_reuseFailAlloc_4443_;
goto v_reusejp_4441_;
}
v_reusejp_4441_:
{
return v___x_4442_;
}
}
}
}
else
{
lean_object* v_a_4445_; lean_object* v___x_4447_; uint8_t v_isShared_4448_; uint8_t v_isSharedCheck_4452_; 
lean_dec_ref(v_targetNew_4396_);
lean_dec(v_givenNames_x27_4395_);
lean_dec_ref(v_fvarIds_4394_);
lean_dec_ref(v_fvars_4393_);
lean_dec(v_mvarId_4392_);
v_a_4445_ = lean_ctor_get(v___x_4402_, 0);
v_isSharedCheck_4452_ = !lean_is_exclusive(v___x_4402_);
if (v_isSharedCheck_4452_ == 0)
{
v___x_4447_ = v___x_4402_;
v_isShared_4448_ = v_isSharedCheck_4452_;
goto v_resetjp_4446_;
}
else
{
lean_inc(v_a_4445_);
lean_dec(v___x_4402_);
v___x_4447_ = lean_box(0);
v_isShared_4448_ = v_isSharedCheck_4452_;
goto v_resetjp_4446_;
}
v_resetjp_4446_:
{
lean_object* v___x_4450_; 
if (v_isShared_4448_ == 0)
{
v___x_4450_ = v___x_4447_;
goto v_reusejp_4449_;
}
else
{
lean_object* v_reuseFailAlloc_4451_; 
v_reuseFailAlloc_4451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4451_, 0, v_a_4445_);
v___x_4450_ = v_reuseFailAlloc_4451_;
goto v_reusejp_4449_;
}
v_reusejp_4449_:
{
return v___x_4450_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__0___boxed(lean_object* v_mvarId_4453_, lean_object* v_fvars_4454_, lean_object* v_fvarIds_4455_, lean_object* v_givenNames_x27_4456_, lean_object* v_targetNew_4457_, lean_object* v___y_4458_, lean_object* v___y_4459_, lean_object* v___y_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_){
_start:
{
lean_object* v_res_4463_; 
v_res_4463_ = l_Lean_MVarId_extractLetsLocalDecl___lam__0(v_mvarId_4453_, v_fvars_4454_, v_fvarIds_4455_, v_givenNames_x27_4456_, v_targetNew_4457_, v___y_4458_, v___y_4459_, v___y_4460_, v___y_4461_);
lean_dec(v___y_4461_);
lean_dec_ref(v___y_4460_);
lean_dec(v___y_4459_);
lean_dec_ref(v___y_4458_);
return v_res_4463_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__1(lean_object* v___x_4464_, lean_object* v_binderName_4465_, lean_object* v_body_4466_, uint8_t v_binderInfo_4467_, lean_object* v___f_4468_, lean_object* v_binderType_4469_, lean_object* v___x_4470_, lean_object* v_mvarId_4471_, lean_object* v_fvarIds_4472_, lean_object* v_es_4473_, lean_object* v_givenNames_x27_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_, lean_object* v___y_4477_, lean_object* v___y_4478_){
_start:
{
lean_object* v___x_4480_; lean_object* v___x_4481_; lean_object* v___x_4485_; uint8_t v___x_4486_; 
v___x_4480_ = lean_unsigned_to_nat(0u);
v___x_4481_ = lean_array_get_borrowed(v___x_4464_, v_es_4473_, v___x_4480_);
v___x_4485_ = lean_array_get_size(v_fvarIds_4472_);
v___x_4486_ = lean_nat_dec_eq(v___x_4485_, v___x_4480_);
if (v___x_4486_ == 0)
{
lean_dec(v_mvarId_4471_);
lean_dec(v___x_4470_);
goto v___jp_4482_;
}
else
{
uint8_t v___x_4487_; 
v___x_4487_ = lean_expr_eqv(v_binderType_4469_, v___x_4481_);
if (v___x_4487_ == 0)
{
lean_dec(v_mvarId_4471_);
lean_dec(v___x_4470_);
goto v___jp_4482_;
}
else
{
lean_object* v___x_4488_; 
v___x_4488_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4470_, v_mvarId_4471_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_);
if (lean_obj_tag(v___x_4488_) == 0)
{
lean_dec_ref_known(v___x_4488_, 1);
goto v___jp_4482_;
}
else
{
lean_object* v_a_4489_; lean_object* v___x_4491_; uint8_t v_isShared_4492_; uint8_t v_isSharedCheck_4496_; 
lean_dec(v_givenNames_x27_4474_);
lean_dec_ref(v_fvarIds_4472_);
lean_dec_ref(v___f_4468_);
lean_dec_ref(v_body_4466_);
lean_dec(v_binderName_4465_);
v_a_4489_ = lean_ctor_get(v___x_4488_, 0);
v_isSharedCheck_4496_ = !lean_is_exclusive(v___x_4488_);
if (v_isSharedCheck_4496_ == 0)
{
v___x_4491_ = v___x_4488_;
v_isShared_4492_ = v_isSharedCheck_4496_;
goto v_resetjp_4490_;
}
else
{
lean_inc(v_a_4489_);
lean_dec(v___x_4488_);
v___x_4491_ = lean_box(0);
v_isShared_4492_ = v_isSharedCheck_4496_;
goto v_resetjp_4490_;
}
v_resetjp_4490_:
{
lean_object* v___x_4494_; 
if (v_isShared_4492_ == 0)
{
v___x_4494_ = v___x_4491_;
goto v_reusejp_4493_;
}
else
{
lean_object* v_reuseFailAlloc_4495_; 
v_reuseFailAlloc_4495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4495_, 0, v_a_4489_);
v___x_4494_ = v_reuseFailAlloc_4495_;
goto v_reusejp_4493_;
}
v_reusejp_4493_:
{
return v___x_4494_;
}
}
}
}
}
v___jp_4482_:
{
lean_object* v___x_4483_; lean_object* v___x_4484_; 
lean_inc(v___x_4481_);
v___x_4483_ = l_Lean_Expr_forallE___override(v_binderName_4465_, v___x_4481_, v_body_4466_, v_binderInfo_4467_);
lean_inc(v___y_4478_);
lean_inc_ref(v___y_4477_);
lean_inc(v___y_4476_);
lean_inc_ref(v___y_4475_);
v___x_4484_ = lean_apply_8(v___f_4468_, v_fvarIds_4472_, v_givenNames_x27_4474_, v___x_4483_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_, lean_box(0));
return v___x_4484_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__1___boxed(lean_object* v___x_4497_, lean_object* v_binderName_4498_, lean_object* v_body_4499_, lean_object* v_binderInfo_4500_, lean_object* v___f_4501_, lean_object* v_binderType_4502_, lean_object* v___x_4503_, lean_object* v_mvarId_4504_, lean_object* v_fvarIds_4505_, lean_object* v_es_4506_, lean_object* v_givenNames_x27_4507_, lean_object* v___y_4508_, lean_object* v___y_4509_, lean_object* v___y_4510_, lean_object* v___y_4511_, lean_object* v___y_4512_){
_start:
{
uint8_t v_binderInfo_1808__boxed_4513_; lean_object* v_res_4514_; 
v_binderInfo_1808__boxed_4513_ = lean_unbox(v_binderInfo_4500_);
v_res_4514_ = l_Lean_MVarId_extractLetsLocalDecl___lam__1(v___x_4497_, v_binderName_4498_, v_body_4499_, v_binderInfo_1808__boxed_4513_, v___f_4501_, v_binderType_4502_, v___x_4503_, v_mvarId_4504_, v_fvarIds_4505_, v_es_4506_, v_givenNames_x27_4507_, v___y_4508_, v___y_4509_, v___y_4510_, v___y_4511_);
lean_dec(v___y_4511_);
lean_dec_ref(v___y_4510_);
lean_dec(v___y_4509_);
lean_dec_ref(v___y_4508_);
lean_dec_ref(v_es_4506_);
lean_dec_ref(v_binderType_4502_);
lean_dec_ref(v___x_4497_);
return v_res_4514_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__2(lean_object* v___x_4515_, lean_object* v_declName_4516_, lean_object* v_body_4517_, uint8_t v_nondep_4518_, lean_object* v___f_4519_, lean_object* v_type_4520_, lean_object* v_value_4521_, lean_object* v___x_4522_, lean_object* v_mvarId_4523_, lean_object* v_fvarIds_4524_, lean_object* v_es_4525_, lean_object* v_givenNames_x27_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_){
_start:
{
lean_object* v___x_4532_; lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; lean_object* v___x_4539_; uint8_t v___x_4540_; 
v___x_4532_ = lean_unsigned_to_nat(0u);
v___x_4533_ = lean_array_get_borrowed(v___x_4515_, v_es_4525_, v___x_4532_);
v___x_4534_ = lean_unsigned_to_nat(1u);
v___x_4535_ = lean_array_get_borrowed(v___x_4515_, v_es_4525_, v___x_4534_);
v___x_4539_ = lean_array_get_size(v_fvarIds_4524_);
v___x_4540_ = lean_nat_dec_eq(v___x_4539_, v___x_4532_);
if (v___x_4540_ == 0)
{
lean_dec(v_mvarId_4523_);
lean_dec(v___x_4522_);
goto v___jp_4536_;
}
else
{
uint8_t v___x_4541_; 
v___x_4541_ = lean_expr_eqv(v_type_4520_, v___x_4533_);
if (v___x_4541_ == 0)
{
lean_dec(v_mvarId_4523_);
lean_dec(v___x_4522_);
goto v___jp_4536_;
}
else
{
uint8_t v___x_4542_; 
v___x_4542_ = lean_expr_eqv(v_value_4521_, v___x_4535_);
if (v___x_4542_ == 0)
{
lean_dec(v_mvarId_4523_);
lean_dec(v___x_4522_);
goto v___jp_4536_;
}
else
{
lean_object* v___x_4543_; 
v___x_4543_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4522_, v_mvarId_4523_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
if (lean_obj_tag(v___x_4543_) == 0)
{
lean_dec_ref_known(v___x_4543_, 1);
goto v___jp_4536_;
}
else
{
lean_object* v_a_4544_; lean_object* v___x_4546_; uint8_t v_isShared_4547_; uint8_t v_isSharedCheck_4551_; 
lean_dec(v_givenNames_x27_4526_);
lean_dec_ref(v_fvarIds_4524_);
lean_dec_ref(v___f_4519_);
lean_dec_ref(v_body_4517_);
lean_dec(v_declName_4516_);
v_a_4544_ = lean_ctor_get(v___x_4543_, 0);
v_isSharedCheck_4551_ = !lean_is_exclusive(v___x_4543_);
if (v_isSharedCheck_4551_ == 0)
{
v___x_4546_ = v___x_4543_;
v_isShared_4547_ = v_isSharedCheck_4551_;
goto v_resetjp_4545_;
}
else
{
lean_inc(v_a_4544_);
lean_dec(v___x_4543_);
v___x_4546_ = lean_box(0);
v_isShared_4547_ = v_isSharedCheck_4551_;
goto v_resetjp_4545_;
}
v_resetjp_4545_:
{
lean_object* v___x_4549_; 
if (v_isShared_4547_ == 0)
{
v___x_4549_ = v___x_4546_;
goto v_reusejp_4548_;
}
else
{
lean_object* v_reuseFailAlloc_4550_; 
v_reuseFailAlloc_4550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4550_, 0, v_a_4544_);
v___x_4549_ = v_reuseFailAlloc_4550_;
goto v_reusejp_4548_;
}
v_reusejp_4548_:
{
return v___x_4549_;
}
}
}
}
}
}
v___jp_4536_:
{
lean_object* v___x_4537_; lean_object* v___x_4538_; 
lean_inc(v___x_4535_);
lean_inc(v___x_4533_);
v___x_4537_ = l_Lean_Expr_letE___override(v_declName_4516_, v___x_4533_, v___x_4535_, v_body_4517_, v_nondep_4518_);
lean_inc(v___y_4530_);
lean_inc_ref(v___y_4529_);
lean_inc(v___y_4528_);
lean_inc_ref(v___y_4527_);
v___x_4538_ = lean_apply_8(v___f_4519_, v_fvarIds_4524_, v_givenNames_x27_4526_, v___x_4537_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, lean_box(0));
return v___x_4538_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__2___boxed(lean_object** _args){
lean_object* v___x_4552_ = _args[0];
lean_object* v_declName_4553_ = _args[1];
lean_object* v_body_4554_ = _args[2];
lean_object* v_nondep_4555_ = _args[3];
lean_object* v___f_4556_ = _args[4];
lean_object* v_type_4557_ = _args[5];
lean_object* v_value_4558_ = _args[6];
lean_object* v___x_4559_ = _args[7];
lean_object* v_mvarId_4560_ = _args[8];
lean_object* v_fvarIds_4561_ = _args[9];
lean_object* v_es_4562_ = _args[10];
lean_object* v_givenNames_x27_4563_ = _args[11];
lean_object* v___y_4564_ = _args[12];
lean_object* v___y_4565_ = _args[13];
lean_object* v___y_4566_ = _args[14];
lean_object* v___y_4567_ = _args[15];
lean_object* v___y_4568_ = _args[16];
_start:
{
uint8_t v_nondep_1879__boxed_4569_; lean_object* v_res_4570_; 
v_nondep_1879__boxed_4569_ = lean_unbox(v_nondep_4555_);
v_res_4570_ = l_Lean_MVarId_extractLetsLocalDecl___lam__2(v___x_4552_, v_declName_4553_, v_body_4554_, v_nondep_1879__boxed_4569_, v___f_4556_, v_type_4557_, v_value_4558_, v___x_4559_, v_mvarId_4560_, v_fvarIds_4561_, v_es_4562_, v_givenNames_x27_4563_, v___y_4564_, v___y_4565_, v___y_4566_, v___y_4567_);
lean_dec(v___y_4567_);
lean_dec_ref(v___y_4566_);
lean_dec(v___y_4565_);
lean_dec_ref(v___y_4564_);
lean_dec_ref(v_es_4562_);
lean_dec_ref(v_value_4558_);
lean_dec_ref(v_type_4557_);
lean_dec_ref(v___x_4552_);
return v_res_4570_;
}
}
static lean_object* _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2(void){
_start:
{
lean_object* v___x_4574_; lean_object* v___x_4575_; 
v___x_4574_ = ((lean_object*)(l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__1));
v___x_4575_ = l_Lean_MessageData_ofFormat(v___x_4574_);
return v___x_4575_;
}
}
static lean_object* _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3(void){
_start:
{
lean_object* v___x_4576_; lean_object* v___x_4577_; 
v___x_4576_ = lean_obj_once(&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2, &l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2_once, _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2);
v___x_4577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4577_, 0, v___x_4576_);
return v___x_4577_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3(lean_object* v_mvarId_4578_, lean_object* v___x_4579_, lean_object* v___f_4580_, lean_object* v___x_4581_, lean_object* v_givenNames_4582_, lean_object* v_config_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_){
_start:
{
lean_object* v___x_4589_; 
lean_inc(v_mvarId_4578_);
v___x_4589_ = l_Lean_MVarId_getType(v_mvarId_4578_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
if (lean_obj_tag(v___x_4589_) == 0)
{
lean_object* v_a_4590_; 
v_a_4590_ = lean_ctor_get(v___x_4589_, 0);
lean_inc(v_a_4590_);
lean_dec_ref_known(v___x_4589_, 1);
switch(lean_obj_tag(v_a_4590_))
{
case 7:
{
lean_object* v_binderName_4591_; lean_object* v_binderType_4592_; lean_object* v_body_4593_; uint8_t v_binderInfo_4594_; lean_object* v___x_4595_; lean_object* v___f_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; 
v_binderName_4591_ = lean_ctor_get(v_a_4590_, 0);
lean_inc(v_binderName_4591_);
v_binderType_4592_ = lean_ctor_get(v_a_4590_, 1);
lean_inc_ref_n(v_binderType_4592_, 2);
v_body_4593_ = lean_ctor_get(v_a_4590_, 2);
lean_inc_ref(v_body_4593_);
v_binderInfo_4594_ = lean_ctor_get_uint8(v_a_4590_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_4590_, 3);
v___x_4595_ = lean_box(v_binderInfo_4594_);
v___f_4596_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__1___boxed), 16, 8);
lean_closure_set(v___f_4596_, 0, v___x_4579_);
lean_closure_set(v___f_4596_, 1, v_binderName_4591_);
lean_closure_set(v___f_4596_, 2, v_body_4593_);
lean_closure_set(v___f_4596_, 3, v___x_4595_);
lean_closure_set(v___f_4596_, 4, v___f_4580_);
lean_closure_set(v___f_4596_, 5, v_binderType_4592_);
lean_closure_set(v___f_4596_, 6, v___x_4581_);
lean_closure_set(v___f_4596_, 7, v_mvarId_4578_);
v___x_4597_ = lean_unsigned_to_nat(1u);
v___x_4598_ = lean_mk_empty_array_with_capacity(v___x_4597_);
v___x_4599_ = lean_array_push(v___x_4598_, v_binderType_4592_);
v___x_4600_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_4599_, v_givenNames_4582_, v___f_4596_, v_config_4583_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
return v___x_4600_;
}
case 8:
{
lean_object* v_declName_4601_; lean_object* v_type_4602_; lean_object* v_value_4603_; lean_object* v_body_4604_; uint8_t v_nondep_4605_; lean_object* v___x_4606_; lean_object* v___f_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; lean_object* v___x_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; 
v_declName_4601_ = lean_ctor_get(v_a_4590_, 0);
lean_inc(v_declName_4601_);
v_type_4602_ = lean_ctor_get(v_a_4590_, 1);
lean_inc_ref_n(v_type_4602_, 2);
v_value_4603_ = lean_ctor_get(v_a_4590_, 2);
lean_inc_ref_n(v_value_4603_, 2);
v_body_4604_ = lean_ctor_get(v_a_4590_, 3);
lean_inc_ref(v_body_4604_);
v_nondep_4605_ = lean_ctor_get_uint8(v_a_4590_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_a_4590_, 4);
v___x_4606_ = lean_box(v_nondep_4605_);
v___f_4607_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__2___boxed), 17, 9);
lean_closure_set(v___f_4607_, 0, v___x_4579_);
lean_closure_set(v___f_4607_, 1, v_declName_4601_);
lean_closure_set(v___f_4607_, 2, v_body_4604_);
lean_closure_set(v___f_4607_, 3, v___x_4606_);
lean_closure_set(v___f_4607_, 4, v___f_4580_);
lean_closure_set(v___f_4607_, 5, v_type_4602_);
lean_closure_set(v___f_4607_, 6, v_value_4603_);
lean_closure_set(v___f_4607_, 7, v___x_4581_);
lean_closure_set(v___f_4607_, 8, v_mvarId_4578_);
v___x_4608_ = lean_unsigned_to_nat(2u);
v___x_4609_ = lean_mk_empty_array_with_capacity(v___x_4608_);
v___x_4610_ = lean_array_push(v___x_4609_, v_type_4602_);
v___x_4611_ = lean_array_push(v___x_4610_, v_value_4603_);
v___x_4612_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_4611_, v_givenNames_4582_, v___f_4607_, v_config_4583_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
return v___x_4612_;
}
default: 
{
lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; 
lean_dec(v_a_4590_);
lean_dec(v_givenNames_4582_);
lean_dec_ref(v___f_4580_);
lean_dec_ref(v___x_4579_);
v___x_4613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4613_, 0, v_mvarId_4578_);
v___x_4614_ = lean_obj_once(&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3, &l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3_once, _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3);
v___x_4615_ = l_Lean_Meta_throwTacticEx___redArg(v___x_4581_, v___x_4613_, v___x_4614_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
return v___x_4615_;
}
}
}
else
{
lean_object* v_a_4616_; lean_object* v___x_4618_; uint8_t v_isShared_4619_; uint8_t v_isSharedCheck_4623_; 
lean_dec(v_givenNames_4582_);
lean_dec(v___x_4581_);
lean_dec_ref(v___f_4580_);
lean_dec_ref(v___x_4579_);
lean_dec(v_mvarId_4578_);
v_a_4616_ = lean_ctor_get(v___x_4589_, 0);
v_isSharedCheck_4623_ = !lean_is_exclusive(v___x_4589_);
if (v_isSharedCheck_4623_ == 0)
{
v___x_4618_ = v___x_4589_;
v_isShared_4619_ = v_isSharedCheck_4623_;
goto v_resetjp_4617_;
}
else
{
lean_inc(v_a_4616_);
lean_dec(v___x_4589_);
v___x_4618_ = lean_box(0);
v_isShared_4619_ = v_isSharedCheck_4623_;
goto v_resetjp_4617_;
}
v_resetjp_4617_:
{
lean_object* v___x_4621_; 
if (v_isShared_4619_ == 0)
{
v___x_4621_ = v___x_4618_;
goto v_reusejp_4620_;
}
else
{
lean_object* v_reuseFailAlloc_4622_; 
v_reuseFailAlloc_4622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4622_, 0, v_a_4616_);
v___x_4621_ = v_reuseFailAlloc_4622_;
goto v_reusejp_4620_;
}
v_reusejp_4620_:
{
return v___x_4621_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___boxed(lean_object* v_mvarId_4624_, lean_object* v___x_4625_, lean_object* v___f_4626_, lean_object* v___x_4627_, lean_object* v_givenNames_4628_, lean_object* v_config_4629_, lean_object* v___y_4630_, lean_object* v___y_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_, lean_object* v___y_4634_){
_start:
{
lean_object* v_res_4635_; 
v_res_4635_ = l_Lean_MVarId_extractLetsLocalDecl___lam__3(v_mvarId_4624_, v___x_4625_, v___f_4626_, v___x_4627_, v_givenNames_4628_, v_config_4629_, v___y_4630_, v___y_4631_, v___y_4632_, v___y_4633_);
lean_dec(v___y_4633_);
lean_dec_ref(v___y_4632_);
lean_dec(v___y_4631_);
lean_dec_ref(v___y_4630_);
lean_dec_ref(v_config_4629_);
return v_res_4635_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__4(lean_object* v___x_4636_, lean_object* v___x_4637_, lean_object* v_givenNames_4638_, lean_object* v_config_4639_, lean_object* v_mvarId_4640_, lean_object* v_fvars_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_){
_start:
{
lean_object* v___f_4647_; lean_object* v___f_4648_; lean_object* v___x_4649_; 
lean_inc_n(v_mvarId_4640_, 2);
v___f_4647_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__0___boxed), 10, 2);
lean_closure_set(v___f_4647_, 0, v_mvarId_4640_);
lean_closure_set(v___f_4647_, 1, v_fvars_4641_);
v___f_4648_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__3___boxed), 11, 6);
lean_closure_set(v___f_4648_, 0, v_mvarId_4640_);
lean_closure_set(v___f_4648_, 1, v___x_4636_);
lean_closure_set(v___f_4648_, 2, v___f_4647_);
lean_closure_set(v___f_4648_, 3, v___x_4637_);
lean_closure_set(v___f_4648_, 4, v_givenNames_4638_);
lean_closure_set(v___f_4648_, 5, v_config_4639_);
v___x_4649_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4640_, v___f_4648_, v___y_4642_, v___y_4643_, v___y_4644_, v___y_4645_);
return v___x_4649_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__4___boxed(lean_object* v___x_4650_, lean_object* v___x_4651_, lean_object* v_givenNames_4652_, lean_object* v_config_4653_, lean_object* v_mvarId_4654_, lean_object* v_fvars_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_){
_start:
{
lean_object* v_res_4661_; 
v_res_4661_ = l_Lean_MVarId_extractLetsLocalDecl___lam__4(v___x_4650_, v___x_4651_, v_givenNames_4652_, v_config_4653_, v_mvarId_4654_, v_fvars_4655_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_);
lean_dec(v___y_4659_);
lean_dec_ref(v___y_4658_);
lean_dec(v___y_4657_);
lean_dec_ref(v___y_4656_);
return v_res_4661_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl(lean_object* v_mvarId_4662_, lean_object* v_fvarId_4663_, lean_object* v_givenNames_4664_, lean_object* v_config_4665_, lean_object* v_a_4666_, lean_object* v_a_4667_, lean_object* v_a_4668_, lean_object* v_a_4669_){
_start:
{
lean_object* v___x_4671_; lean_object* v___x_4672_; lean_object* v___f_4673_; lean_object* v___x_4674_; 
v___x_4671_ = l_Lean_instInhabitedExpr;
v___x_4672_ = ((lean_object*)(l_Lean_MVarId_extractLets___closed__1));
v___f_4673_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__4___boxed), 11, 4);
lean_closure_set(v___f_4673_, 0, v___x_4671_);
lean_closure_set(v___f_4673_, 1, v___x_4672_);
lean_closure_set(v___f_4673_, 2, v_givenNames_4664_);
lean_closure_set(v___f_4673_, 3, v_config_4665_);
lean_inc(v_mvarId_4662_);
v___x_4674_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4662_, v___x_4672_, v_a_4666_, v_a_4667_, v_a_4668_, v_a_4669_);
if (lean_obj_tag(v___x_4674_) == 0)
{
lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; uint8_t v___x_4678_; lean_object* v___x_4679_; 
lean_dec_ref_known(v___x_4674_, 1);
v___x_4675_ = lean_unsigned_to_nat(1u);
v___x_4676_ = lean_mk_empty_array_with_capacity(v___x_4675_);
v___x_4677_ = lean_array_push(v___x_4676_, v_fvarId_4663_);
v___x_4678_ = 0;
v___x_4679_ = l_Lean_MVarId_withReverted___redArg(v_mvarId_4662_, v___x_4677_, v___f_4673_, v___x_4678_, v_a_4666_, v_a_4667_, v_a_4668_, v_a_4669_);
return v___x_4679_;
}
else
{
lean_object* v_a_4680_; lean_object* v___x_4682_; uint8_t v_isShared_4683_; uint8_t v_isSharedCheck_4687_; 
lean_dec_ref(v___f_4673_);
lean_dec(v_fvarId_4663_);
lean_dec(v_mvarId_4662_);
v_a_4680_ = lean_ctor_get(v___x_4674_, 0);
v_isSharedCheck_4687_ = !lean_is_exclusive(v___x_4674_);
if (v_isSharedCheck_4687_ == 0)
{
v___x_4682_ = v___x_4674_;
v_isShared_4683_ = v_isSharedCheck_4687_;
goto v_resetjp_4681_;
}
else
{
lean_inc(v_a_4680_);
lean_dec(v___x_4674_);
v___x_4682_ = lean_box(0);
v_isShared_4683_ = v_isSharedCheck_4687_;
goto v_resetjp_4681_;
}
v_resetjp_4681_:
{
lean_object* v___x_4685_; 
if (v_isShared_4683_ == 0)
{
v___x_4685_ = v___x_4682_;
goto v_reusejp_4684_;
}
else
{
lean_object* v_reuseFailAlloc_4686_; 
v_reuseFailAlloc_4686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4686_, 0, v_a_4680_);
v___x_4685_ = v_reuseFailAlloc_4686_;
goto v_reusejp_4684_;
}
v_reusejp_4684_:
{
return v___x_4685_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___boxed(lean_object* v_mvarId_4688_, lean_object* v_fvarId_4689_, lean_object* v_givenNames_4690_, lean_object* v_config_4691_, lean_object* v_a_4692_, lean_object* v_a_4693_, lean_object* v_a_4694_, lean_object* v_a_4695_, lean_object* v_a_4696_){
_start:
{
lean_object* v_res_4697_; 
v_res_4697_ = l_Lean_MVarId_extractLetsLocalDecl(v_mvarId_4688_, v_fvarId_4689_, v_givenNames_4690_, v_config_4691_, v_a_4692_, v_a_4693_, v_a_4694_, v_a_4695_);
lean_dec(v_a_4695_);
lean_dec_ref(v_a_4694_);
lean_dec(v_a_4693_);
lean_dec_ref(v_a_4692_);
return v_res_4697_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___lam__0(lean_object* v_mvarId_4698_, lean_object* v___x_4699_, lean_object* v_config_4700_, lean_object* v___y_4701_, lean_object* v___y_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_){
_start:
{
lean_object* v___x_4706_; 
lean_inc(v___x_4699_);
lean_inc(v_mvarId_4698_);
v___x_4706_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4698_, v___x_4699_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_);
if (lean_obj_tag(v___x_4706_) == 0)
{
lean_object* v___x_4707_; 
lean_dec_ref_known(v___x_4706_, 1);
lean_inc(v_mvarId_4698_);
v___x_4707_ = l_Lean_MVarId_getType(v_mvarId_4698_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_);
if (lean_obj_tag(v___x_4707_) == 0)
{
lean_object* v_a_4708_; lean_object* v___x_4709_; 
v_a_4708_ = lean_ctor_get(v___x_4707_, 0);
lean_inc_n(v_a_4708_, 2);
lean_dec_ref_known(v___x_4707_, 1);
v___x_4709_ = l_Lean_Meta_liftLets(v_a_4708_, v_config_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_);
if (lean_obj_tag(v___x_4709_) == 0)
{
lean_object* v_a_4710_; uint8_t v___x_4711_; 
v_a_4710_ = lean_ctor_get(v___x_4709_, 0);
lean_inc(v_a_4710_);
lean_dec_ref_known(v___x_4709_, 1);
v___x_4711_ = lean_expr_eqv(v_a_4708_, v_a_4710_);
lean_dec(v_a_4708_);
if (v___x_4711_ == 0)
{
lean_object* v___x_4712_; 
lean_dec(v___x_4699_);
v___x_4712_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4698_, v_a_4710_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_);
return v___x_4712_;
}
else
{
lean_object* v___x_4713_; 
lean_inc(v_mvarId_4698_);
v___x_4713_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4699_, v_mvarId_4698_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_);
if (lean_obj_tag(v___x_4713_) == 0)
{
lean_object* v___x_4714_; 
lean_dec_ref_known(v___x_4713_, 1);
v___x_4714_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4698_, v_a_4710_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_);
return v___x_4714_;
}
else
{
lean_object* v_a_4715_; lean_object* v___x_4717_; uint8_t v_isShared_4718_; uint8_t v_isSharedCheck_4722_; 
lean_dec(v_a_4710_);
lean_dec(v_mvarId_4698_);
v_a_4715_ = lean_ctor_get(v___x_4713_, 0);
v_isSharedCheck_4722_ = !lean_is_exclusive(v___x_4713_);
if (v_isSharedCheck_4722_ == 0)
{
v___x_4717_ = v___x_4713_;
v_isShared_4718_ = v_isSharedCheck_4722_;
goto v_resetjp_4716_;
}
else
{
lean_inc(v_a_4715_);
lean_dec(v___x_4713_);
v___x_4717_ = lean_box(0);
v_isShared_4718_ = v_isSharedCheck_4722_;
goto v_resetjp_4716_;
}
v_resetjp_4716_:
{
lean_object* v___x_4720_; 
if (v_isShared_4718_ == 0)
{
v___x_4720_ = v___x_4717_;
goto v_reusejp_4719_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v_a_4715_);
v___x_4720_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4719_;
}
v_reusejp_4719_:
{
return v___x_4720_;
}
}
}
}
}
else
{
lean_object* v_a_4723_; lean_object* v___x_4725_; uint8_t v_isShared_4726_; uint8_t v_isSharedCheck_4730_; 
lean_dec(v_a_4708_);
lean_dec(v___x_4699_);
lean_dec(v_mvarId_4698_);
v_a_4723_ = lean_ctor_get(v___x_4709_, 0);
v_isSharedCheck_4730_ = !lean_is_exclusive(v___x_4709_);
if (v_isSharedCheck_4730_ == 0)
{
v___x_4725_ = v___x_4709_;
v_isShared_4726_ = v_isSharedCheck_4730_;
goto v_resetjp_4724_;
}
else
{
lean_inc(v_a_4723_);
lean_dec(v___x_4709_);
v___x_4725_ = lean_box(0);
v_isShared_4726_ = v_isSharedCheck_4730_;
goto v_resetjp_4724_;
}
v_resetjp_4724_:
{
lean_object* v___x_4728_; 
if (v_isShared_4726_ == 0)
{
v___x_4728_ = v___x_4725_;
goto v_reusejp_4727_;
}
else
{
lean_object* v_reuseFailAlloc_4729_; 
v_reuseFailAlloc_4729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4729_, 0, v_a_4723_);
v___x_4728_ = v_reuseFailAlloc_4729_;
goto v_reusejp_4727_;
}
v_reusejp_4727_:
{
return v___x_4728_;
}
}
}
}
else
{
lean_object* v_a_4731_; lean_object* v___x_4733_; uint8_t v_isShared_4734_; uint8_t v_isSharedCheck_4738_; 
lean_dec_ref(v_config_4700_);
lean_dec(v___x_4699_);
lean_dec(v_mvarId_4698_);
v_a_4731_ = lean_ctor_get(v___x_4707_, 0);
v_isSharedCheck_4738_ = !lean_is_exclusive(v___x_4707_);
if (v_isSharedCheck_4738_ == 0)
{
v___x_4733_ = v___x_4707_;
v_isShared_4734_ = v_isSharedCheck_4738_;
goto v_resetjp_4732_;
}
else
{
lean_inc(v_a_4731_);
lean_dec(v___x_4707_);
v___x_4733_ = lean_box(0);
v_isShared_4734_ = v_isSharedCheck_4738_;
goto v_resetjp_4732_;
}
v_resetjp_4732_:
{
lean_object* v___x_4736_; 
if (v_isShared_4734_ == 0)
{
v___x_4736_ = v___x_4733_;
goto v_reusejp_4735_;
}
else
{
lean_object* v_reuseFailAlloc_4737_; 
v_reuseFailAlloc_4737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4737_, 0, v_a_4731_);
v___x_4736_ = v_reuseFailAlloc_4737_;
goto v_reusejp_4735_;
}
v_reusejp_4735_:
{
return v___x_4736_;
}
}
}
}
else
{
lean_object* v_a_4739_; lean_object* v___x_4741_; uint8_t v_isShared_4742_; uint8_t v_isSharedCheck_4746_; 
lean_dec_ref(v_config_4700_);
lean_dec(v___x_4699_);
lean_dec(v_mvarId_4698_);
v_a_4739_ = lean_ctor_get(v___x_4706_, 0);
v_isSharedCheck_4746_ = !lean_is_exclusive(v___x_4706_);
if (v_isSharedCheck_4746_ == 0)
{
v___x_4741_ = v___x_4706_;
v_isShared_4742_ = v_isSharedCheck_4746_;
goto v_resetjp_4740_;
}
else
{
lean_inc(v_a_4739_);
lean_dec(v___x_4706_);
v___x_4741_ = lean_box(0);
v_isShared_4742_ = v_isSharedCheck_4746_;
goto v_resetjp_4740_;
}
v_resetjp_4740_:
{
lean_object* v___x_4744_; 
if (v_isShared_4742_ == 0)
{
v___x_4744_ = v___x_4741_;
goto v_reusejp_4743_;
}
else
{
lean_object* v_reuseFailAlloc_4745_; 
v_reuseFailAlloc_4745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4745_, 0, v_a_4739_);
v___x_4744_ = v_reuseFailAlloc_4745_;
goto v_reusejp_4743_;
}
v_reusejp_4743_:
{
return v___x_4744_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___lam__0___boxed(lean_object* v_mvarId_4747_, lean_object* v___x_4748_, lean_object* v_config_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_, lean_object* v___y_4753_, lean_object* v___y_4754_){
_start:
{
lean_object* v_res_4755_; 
v_res_4755_ = l_Lean_MVarId_liftLets___lam__0(v_mvarId_4747_, v___x_4748_, v_config_4749_, v___y_4750_, v___y_4751_, v___y_4752_, v___y_4753_);
lean_dec(v___y_4753_);
lean_dec_ref(v___y_4752_);
lean_dec(v___y_4751_);
lean_dec_ref(v___y_4750_);
return v_res_4755_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets(lean_object* v_mvarId_4759_, lean_object* v_config_4760_, lean_object* v_a_4761_, lean_object* v_a_4762_, lean_object* v_a_4763_, lean_object* v_a_4764_){
_start:
{
lean_object* v___x_4766_; lean_object* v___f_4767_; lean_object* v___x_4768_; 
v___x_4766_ = ((lean_object*)(l_Lean_MVarId_liftLets___closed__1));
lean_inc(v_mvarId_4759_);
v___f_4767_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLets___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4767_, 0, v_mvarId_4759_);
lean_closure_set(v___f_4767_, 1, v___x_4766_);
lean_closure_set(v___f_4767_, 2, v_config_4760_);
v___x_4768_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4759_, v___f_4767_, v_a_4761_, v_a_4762_, v_a_4763_, v_a_4764_);
return v___x_4768_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___boxed(lean_object* v_mvarId_4769_, lean_object* v_config_4770_, lean_object* v_a_4771_, lean_object* v_a_4772_, lean_object* v_a_4773_, lean_object* v_a_4774_, lean_object* v_a_4775_){
_start:
{
lean_object* v_res_4776_; 
v_res_4776_ = l_Lean_MVarId_liftLets(v_mvarId_4769_, v_config_4770_, v_a_4771_, v_a_4772_, v_a_4773_, v_a_4774_);
lean_dec(v_a_4774_);
lean_dec_ref(v_a_4773_);
lean_dec(v_a_4772_);
lean_dec_ref(v_a_4771_);
return v_res_4776_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__0(lean_object* v_mvarId_4777_, lean_object* v_fvars_4778_, lean_object* v_targetNew_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_){
_start:
{
lean_object* v___x_4785_; 
v___x_4785_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4777_, v_targetNew_4779_, v___y_4780_, v___y_4781_, v___y_4782_, v___y_4783_);
if (lean_obj_tag(v___x_4785_) == 0)
{
lean_object* v_a_4786_; lean_object* v___x_4788_; uint8_t v_isShared_4789_; uint8_t v_isSharedCheck_4799_; 
v_a_4786_ = lean_ctor_get(v___x_4785_, 0);
v_isSharedCheck_4799_ = !lean_is_exclusive(v___x_4785_);
if (v_isSharedCheck_4799_ == 0)
{
v___x_4788_ = v___x_4785_;
v_isShared_4789_ = v_isSharedCheck_4799_;
goto v_resetjp_4787_;
}
else
{
lean_inc(v_a_4786_);
lean_dec(v___x_4785_);
v___x_4788_ = lean_box(0);
v_isShared_4789_ = v_isSharedCheck_4799_;
goto v_resetjp_4787_;
}
v_resetjp_4787_:
{
lean_object* v___x_4790_; size_t v_sz_4791_; size_t v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; lean_object* v___x_4797_; 
v___x_4790_ = lean_box(0);
v_sz_4791_ = lean_array_size(v_fvars_4778_);
v___x_4792_ = ((size_t)0ULL);
v___x_4793_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_4791_, v___x_4792_, v_fvars_4778_);
v___x_4794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4794_, 0, v___x_4793_);
lean_ctor_set(v___x_4794_, 1, v_a_4786_);
v___x_4795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4795_, 0, v___x_4790_);
lean_ctor_set(v___x_4795_, 1, v___x_4794_);
if (v_isShared_4789_ == 0)
{
lean_ctor_set(v___x_4788_, 0, v___x_4795_);
v___x_4797_ = v___x_4788_;
goto v_reusejp_4796_;
}
else
{
lean_object* v_reuseFailAlloc_4798_; 
v_reuseFailAlloc_4798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4798_, 0, v___x_4795_);
v___x_4797_ = v_reuseFailAlloc_4798_;
goto v_reusejp_4796_;
}
v_reusejp_4796_:
{
return v___x_4797_;
}
}
}
else
{
lean_object* v_a_4800_; lean_object* v___x_4802_; uint8_t v_isShared_4803_; uint8_t v_isSharedCheck_4807_; 
lean_dec_ref(v_fvars_4778_);
v_a_4800_ = lean_ctor_get(v___x_4785_, 0);
v_isSharedCheck_4807_ = !lean_is_exclusive(v___x_4785_);
if (v_isSharedCheck_4807_ == 0)
{
v___x_4802_ = v___x_4785_;
v_isShared_4803_ = v_isSharedCheck_4807_;
goto v_resetjp_4801_;
}
else
{
lean_inc(v_a_4800_);
lean_dec(v___x_4785_);
v___x_4802_ = lean_box(0);
v_isShared_4803_ = v_isSharedCheck_4807_;
goto v_resetjp_4801_;
}
v_resetjp_4801_:
{
lean_object* v___x_4805_; 
if (v_isShared_4803_ == 0)
{
v___x_4805_ = v___x_4802_;
goto v_reusejp_4804_;
}
else
{
lean_object* v_reuseFailAlloc_4806_; 
v_reuseFailAlloc_4806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4806_, 0, v_a_4800_);
v___x_4805_ = v_reuseFailAlloc_4806_;
goto v_reusejp_4804_;
}
v_reusejp_4804_:
{
return v___x_4805_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__0___boxed(lean_object* v_mvarId_4808_, lean_object* v_fvars_4809_, lean_object* v_targetNew_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_, lean_object* v___y_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_){
_start:
{
lean_object* v_res_4816_; 
v_res_4816_ = l_Lean_MVarId_liftLetsLocalDecl___lam__0(v_mvarId_4808_, v_fvars_4809_, v_targetNew_4810_, v___y_4811_, v___y_4812_, v___y_4813_, v___y_4814_);
lean_dec(v___y_4814_);
lean_dec_ref(v___y_4813_);
lean_dec(v___y_4812_);
lean_dec_ref(v___y_4811_);
return v_res_4816_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__1(lean_object* v_mvarId_4817_, lean_object* v_config_4818_, lean_object* v___f_4819_, lean_object* v___x_4820_, lean_object* v___y_4821_, lean_object* v___y_4822_, lean_object* v___y_4823_, lean_object* v___y_4824_){
_start:
{
lean_object* v___x_4826_; 
lean_inc(v_mvarId_4817_);
v___x_4826_ = l_Lean_MVarId_getType(v_mvarId_4817_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_);
if (lean_obj_tag(v___x_4826_) == 0)
{
lean_object* v_a_4827_; 
v_a_4827_ = lean_ctor_get(v___x_4826_, 0);
lean_inc(v_a_4827_);
lean_dec_ref_known(v___x_4826_, 1);
switch(lean_obj_tag(v_a_4827_))
{
case 7:
{
lean_object* v_binderName_4828_; lean_object* v_binderType_4829_; lean_object* v_body_4830_; uint8_t v_binderInfo_4831_; lean_object* v___x_4832_; 
v_binderName_4828_ = lean_ctor_get(v_a_4827_, 0);
lean_inc(v_binderName_4828_);
v_binderType_4829_ = lean_ctor_get(v_a_4827_, 1);
lean_inc_ref_n(v_binderType_4829_, 2);
v_body_4830_ = lean_ctor_get(v_a_4827_, 2);
lean_inc_ref(v_body_4830_);
v_binderInfo_4831_ = lean_ctor_get_uint8(v_a_4827_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_4827_, 3);
v___x_4832_ = l_Lean_Meta_liftLets(v_binderType_4829_, v_config_4818_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_);
if (lean_obj_tag(v___x_4832_) == 0)
{
lean_object* v_a_4833_; lean_object* v___y_4835_; lean_object* v___y_4836_; lean_object* v___y_4837_; lean_object* v___y_4838_; uint8_t v___x_4841_; 
v_a_4833_ = lean_ctor_get(v___x_4832_, 0);
lean_inc(v_a_4833_);
lean_dec_ref_known(v___x_4832_, 1);
v___x_4841_ = lean_expr_eqv(v_binderType_4829_, v_a_4833_);
lean_dec_ref(v_binderType_4829_);
if (v___x_4841_ == 0)
{
lean_dec(v___x_4820_);
lean_dec(v_mvarId_4817_);
v___y_4835_ = v___y_4821_;
v___y_4836_ = v___y_4822_;
v___y_4837_ = v___y_4823_;
v___y_4838_ = v___y_4824_;
goto v___jp_4834_;
}
else
{
lean_object* v___x_4842_; 
v___x_4842_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4820_, v_mvarId_4817_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_);
if (lean_obj_tag(v___x_4842_) == 0)
{
lean_dec_ref_known(v___x_4842_, 1);
v___y_4835_ = v___y_4821_;
v___y_4836_ = v___y_4822_;
v___y_4837_ = v___y_4823_;
v___y_4838_ = v___y_4824_;
goto v___jp_4834_;
}
else
{
lean_object* v_a_4843_; lean_object* v___x_4845_; uint8_t v_isShared_4846_; uint8_t v_isSharedCheck_4850_; 
lean_dec(v_a_4833_);
lean_dec_ref(v_body_4830_);
lean_dec(v_binderName_4828_);
lean_dec(v___y_4824_);
lean_dec_ref(v___y_4823_);
lean_dec(v___y_4822_);
lean_dec_ref(v___y_4821_);
lean_dec_ref(v___f_4819_);
v_a_4843_ = lean_ctor_get(v___x_4842_, 0);
v_isSharedCheck_4850_ = !lean_is_exclusive(v___x_4842_);
if (v_isSharedCheck_4850_ == 0)
{
v___x_4845_ = v___x_4842_;
v_isShared_4846_ = v_isSharedCheck_4850_;
goto v_resetjp_4844_;
}
else
{
lean_inc(v_a_4843_);
lean_dec(v___x_4842_);
v___x_4845_ = lean_box(0);
v_isShared_4846_ = v_isSharedCheck_4850_;
goto v_resetjp_4844_;
}
v_resetjp_4844_:
{
lean_object* v___x_4848_; 
if (v_isShared_4846_ == 0)
{
v___x_4848_ = v___x_4845_;
goto v_reusejp_4847_;
}
else
{
lean_object* v_reuseFailAlloc_4849_; 
v_reuseFailAlloc_4849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4849_, 0, v_a_4843_);
v___x_4848_ = v_reuseFailAlloc_4849_;
goto v_reusejp_4847_;
}
v_reusejp_4847_:
{
return v___x_4848_;
}
}
}
}
v___jp_4834_:
{
lean_object* v___x_4839_; lean_object* v___x_4840_; 
v___x_4839_ = l_Lean_Expr_forallE___override(v_binderName_4828_, v_a_4833_, v_body_4830_, v_binderInfo_4831_);
v___x_4840_ = lean_apply_6(v___f_4819_, v___x_4839_, v___y_4835_, v___y_4836_, v___y_4837_, v___y_4838_, lean_box(0));
return v___x_4840_;
}
}
else
{
lean_object* v_a_4851_; lean_object* v___x_4853_; uint8_t v_isShared_4854_; uint8_t v_isSharedCheck_4858_; 
lean_dec_ref(v_body_4830_);
lean_dec_ref(v_binderType_4829_);
lean_dec(v_binderName_4828_);
lean_dec(v___y_4824_);
lean_dec_ref(v___y_4823_);
lean_dec(v___y_4822_);
lean_dec_ref(v___y_4821_);
lean_dec(v___x_4820_);
lean_dec_ref(v___f_4819_);
lean_dec(v_mvarId_4817_);
v_a_4851_ = lean_ctor_get(v___x_4832_, 0);
v_isSharedCheck_4858_ = !lean_is_exclusive(v___x_4832_);
if (v_isSharedCheck_4858_ == 0)
{
v___x_4853_ = v___x_4832_;
v_isShared_4854_ = v_isSharedCheck_4858_;
goto v_resetjp_4852_;
}
else
{
lean_inc(v_a_4851_);
lean_dec(v___x_4832_);
v___x_4853_ = lean_box(0);
v_isShared_4854_ = v_isSharedCheck_4858_;
goto v_resetjp_4852_;
}
v_resetjp_4852_:
{
lean_object* v___x_4856_; 
if (v_isShared_4854_ == 0)
{
v___x_4856_ = v___x_4853_;
goto v_reusejp_4855_;
}
else
{
lean_object* v_reuseFailAlloc_4857_; 
v_reuseFailAlloc_4857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4857_, 0, v_a_4851_);
v___x_4856_ = v_reuseFailAlloc_4857_;
goto v_reusejp_4855_;
}
v_reusejp_4855_:
{
return v___x_4856_;
}
}
}
}
case 8:
{
lean_object* v_declName_4859_; lean_object* v_type_4860_; lean_object* v_value_4861_; lean_object* v_body_4862_; uint8_t v_nondep_4863_; lean_object* v___x_4864_; 
v_declName_4859_ = lean_ctor_get(v_a_4827_, 0);
lean_inc(v_declName_4859_);
v_type_4860_ = lean_ctor_get(v_a_4827_, 1);
lean_inc_ref_n(v_type_4860_, 2);
v_value_4861_ = lean_ctor_get(v_a_4827_, 2);
lean_inc_ref(v_value_4861_);
v_body_4862_ = lean_ctor_get(v_a_4827_, 3);
lean_inc_ref(v_body_4862_);
v_nondep_4863_ = lean_ctor_get_uint8(v_a_4827_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_a_4827_, 4);
lean_inc_ref(v_config_4818_);
v___x_4864_ = l_Lean_Meta_liftLets(v_type_4860_, v_config_4818_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_);
if (lean_obj_tag(v___x_4864_) == 0)
{
lean_object* v_a_4865_; lean_object* v___x_4866_; 
v_a_4865_ = lean_ctor_get(v___x_4864_, 0);
lean_inc(v_a_4865_);
lean_dec_ref_known(v___x_4864_, 1);
lean_inc_ref(v_value_4861_);
v___x_4866_ = l_Lean_Meta_liftLets(v_value_4861_, v_config_4818_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_);
if (lean_obj_tag(v___x_4866_) == 0)
{
lean_object* v_a_4867_; lean_object* v___y_4869_; lean_object* v___y_4870_; lean_object* v___y_4871_; lean_object* v___y_4872_; uint8_t v___x_4875_; 
v_a_4867_ = lean_ctor_get(v___x_4866_, 0);
lean_inc(v_a_4867_);
lean_dec_ref_known(v___x_4866_, 1);
v___x_4875_ = lean_expr_eqv(v_type_4860_, v_a_4865_);
lean_dec_ref(v_type_4860_);
if (v___x_4875_ == 0)
{
lean_dec_ref(v_value_4861_);
lean_dec(v___x_4820_);
lean_dec(v_mvarId_4817_);
v___y_4869_ = v___y_4821_;
v___y_4870_ = v___y_4822_;
v___y_4871_ = v___y_4823_;
v___y_4872_ = v___y_4824_;
goto v___jp_4868_;
}
else
{
uint8_t v___x_4876_; 
v___x_4876_ = lean_expr_eqv(v_value_4861_, v_a_4867_);
lean_dec_ref(v_value_4861_);
if (v___x_4876_ == 0)
{
lean_dec(v___x_4820_);
lean_dec(v_mvarId_4817_);
v___y_4869_ = v___y_4821_;
v___y_4870_ = v___y_4822_;
v___y_4871_ = v___y_4823_;
v___y_4872_ = v___y_4824_;
goto v___jp_4868_;
}
else
{
lean_object* v___x_4877_; 
v___x_4877_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4820_, v_mvarId_4817_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_);
if (lean_obj_tag(v___x_4877_) == 0)
{
lean_dec_ref_known(v___x_4877_, 1);
v___y_4869_ = v___y_4821_;
v___y_4870_ = v___y_4822_;
v___y_4871_ = v___y_4823_;
v___y_4872_ = v___y_4824_;
goto v___jp_4868_;
}
else
{
lean_object* v_a_4878_; lean_object* v___x_4880_; uint8_t v_isShared_4881_; uint8_t v_isSharedCheck_4885_; 
lean_dec(v_a_4867_);
lean_dec(v_a_4865_);
lean_dec_ref(v_body_4862_);
lean_dec(v_declName_4859_);
lean_dec(v___y_4824_);
lean_dec_ref(v___y_4823_);
lean_dec(v___y_4822_);
lean_dec_ref(v___y_4821_);
lean_dec_ref(v___f_4819_);
v_a_4878_ = lean_ctor_get(v___x_4877_, 0);
v_isSharedCheck_4885_ = !lean_is_exclusive(v___x_4877_);
if (v_isSharedCheck_4885_ == 0)
{
v___x_4880_ = v___x_4877_;
v_isShared_4881_ = v_isSharedCheck_4885_;
goto v_resetjp_4879_;
}
else
{
lean_inc(v_a_4878_);
lean_dec(v___x_4877_);
v___x_4880_ = lean_box(0);
v_isShared_4881_ = v_isSharedCheck_4885_;
goto v_resetjp_4879_;
}
v_resetjp_4879_:
{
lean_object* v___x_4883_; 
if (v_isShared_4881_ == 0)
{
v___x_4883_ = v___x_4880_;
goto v_reusejp_4882_;
}
else
{
lean_object* v_reuseFailAlloc_4884_; 
v_reuseFailAlloc_4884_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4884_, 0, v_a_4878_);
v___x_4883_ = v_reuseFailAlloc_4884_;
goto v_reusejp_4882_;
}
v_reusejp_4882_:
{
return v___x_4883_;
}
}
}
}
}
v___jp_4868_:
{
lean_object* v___x_4873_; lean_object* v___x_4874_; 
v___x_4873_ = l_Lean_Expr_letE___override(v_declName_4859_, v_a_4865_, v_a_4867_, v_body_4862_, v_nondep_4863_);
v___x_4874_ = lean_apply_6(v___f_4819_, v___x_4873_, v___y_4869_, v___y_4870_, v___y_4871_, v___y_4872_, lean_box(0));
return v___x_4874_;
}
}
else
{
lean_object* v_a_4886_; lean_object* v___x_4888_; uint8_t v_isShared_4889_; uint8_t v_isSharedCheck_4893_; 
lean_dec(v_a_4865_);
lean_dec_ref(v_body_4862_);
lean_dec_ref(v_value_4861_);
lean_dec_ref(v_type_4860_);
lean_dec(v_declName_4859_);
lean_dec(v___y_4824_);
lean_dec_ref(v___y_4823_);
lean_dec(v___y_4822_);
lean_dec_ref(v___y_4821_);
lean_dec(v___x_4820_);
lean_dec_ref(v___f_4819_);
lean_dec(v_mvarId_4817_);
v_a_4886_ = lean_ctor_get(v___x_4866_, 0);
v_isSharedCheck_4893_ = !lean_is_exclusive(v___x_4866_);
if (v_isSharedCheck_4893_ == 0)
{
v___x_4888_ = v___x_4866_;
v_isShared_4889_ = v_isSharedCheck_4893_;
goto v_resetjp_4887_;
}
else
{
lean_inc(v_a_4886_);
lean_dec(v___x_4866_);
v___x_4888_ = lean_box(0);
v_isShared_4889_ = v_isSharedCheck_4893_;
goto v_resetjp_4887_;
}
v_resetjp_4887_:
{
lean_object* v___x_4891_; 
if (v_isShared_4889_ == 0)
{
v___x_4891_ = v___x_4888_;
goto v_reusejp_4890_;
}
else
{
lean_object* v_reuseFailAlloc_4892_; 
v_reuseFailAlloc_4892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4892_, 0, v_a_4886_);
v___x_4891_ = v_reuseFailAlloc_4892_;
goto v_reusejp_4890_;
}
v_reusejp_4890_:
{
return v___x_4891_;
}
}
}
}
else
{
lean_object* v_a_4894_; lean_object* v___x_4896_; uint8_t v_isShared_4897_; uint8_t v_isSharedCheck_4901_; 
lean_dec_ref(v_body_4862_);
lean_dec_ref(v_value_4861_);
lean_dec_ref(v_type_4860_);
lean_dec(v_declName_4859_);
lean_dec(v___y_4824_);
lean_dec_ref(v___y_4823_);
lean_dec(v___y_4822_);
lean_dec_ref(v___y_4821_);
lean_dec(v___x_4820_);
lean_dec_ref(v___f_4819_);
lean_dec_ref(v_config_4818_);
lean_dec(v_mvarId_4817_);
v_a_4894_ = lean_ctor_get(v___x_4864_, 0);
v_isSharedCheck_4901_ = !lean_is_exclusive(v___x_4864_);
if (v_isSharedCheck_4901_ == 0)
{
v___x_4896_ = v___x_4864_;
v_isShared_4897_ = v_isSharedCheck_4901_;
goto v_resetjp_4895_;
}
else
{
lean_inc(v_a_4894_);
lean_dec(v___x_4864_);
v___x_4896_ = lean_box(0);
v_isShared_4897_ = v_isSharedCheck_4901_;
goto v_resetjp_4895_;
}
v_resetjp_4895_:
{
lean_object* v___x_4899_; 
if (v_isShared_4897_ == 0)
{
v___x_4899_ = v___x_4896_;
goto v_reusejp_4898_;
}
else
{
lean_object* v_reuseFailAlloc_4900_; 
v_reuseFailAlloc_4900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4900_, 0, v_a_4894_);
v___x_4899_ = v_reuseFailAlloc_4900_;
goto v_reusejp_4898_;
}
v_reusejp_4898_:
{
return v___x_4899_;
}
}
}
}
default: 
{
lean_object* v___x_4902_; lean_object* v___x_4903_; lean_object* v___x_4904_; 
lean_dec(v_a_4827_);
lean_dec_ref(v___f_4819_);
lean_dec_ref(v_config_4818_);
v___x_4902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4902_, 0, v_mvarId_4817_);
v___x_4903_ = lean_obj_once(&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3, &l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3_once, _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3);
v___x_4904_ = l_Lean_Meta_throwTacticEx___redArg(v___x_4820_, v___x_4902_, v___x_4903_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_);
lean_dec(v___y_4824_);
lean_dec_ref(v___y_4823_);
lean_dec(v___y_4822_);
lean_dec_ref(v___y_4821_);
return v___x_4904_;
}
}
}
else
{
lean_object* v_a_4905_; lean_object* v___x_4907_; uint8_t v_isShared_4908_; uint8_t v_isSharedCheck_4912_; 
lean_dec(v___y_4824_);
lean_dec_ref(v___y_4823_);
lean_dec(v___y_4822_);
lean_dec_ref(v___y_4821_);
lean_dec(v___x_4820_);
lean_dec_ref(v___f_4819_);
lean_dec_ref(v_config_4818_);
lean_dec(v_mvarId_4817_);
v_a_4905_ = lean_ctor_get(v___x_4826_, 0);
v_isSharedCheck_4912_ = !lean_is_exclusive(v___x_4826_);
if (v_isSharedCheck_4912_ == 0)
{
v___x_4907_ = v___x_4826_;
v_isShared_4908_ = v_isSharedCheck_4912_;
goto v_resetjp_4906_;
}
else
{
lean_inc(v_a_4905_);
lean_dec(v___x_4826_);
v___x_4907_ = lean_box(0);
v_isShared_4908_ = v_isSharedCheck_4912_;
goto v_resetjp_4906_;
}
v_resetjp_4906_:
{
lean_object* v___x_4910_; 
if (v_isShared_4908_ == 0)
{
v___x_4910_ = v___x_4907_;
goto v_reusejp_4909_;
}
else
{
lean_object* v_reuseFailAlloc_4911_; 
v_reuseFailAlloc_4911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4911_, 0, v_a_4905_);
v___x_4910_ = v_reuseFailAlloc_4911_;
goto v_reusejp_4909_;
}
v_reusejp_4909_:
{
return v___x_4910_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__1___boxed(lean_object* v_mvarId_4913_, lean_object* v_config_4914_, lean_object* v___f_4915_, lean_object* v___x_4916_, lean_object* v___y_4917_, lean_object* v___y_4918_, lean_object* v___y_4919_, lean_object* v___y_4920_, lean_object* v___y_4921_){
_start:
{
lean_object* v_res_4922_; 
v_res_4922_ = l_Lean_MVarId_liftLetsLocalDecl___lam__1(v_mvarId_4913_, v_config_4914_, v___f_4915_, v___x_4916_, v___y_4917_, v___y_4918_, v___y_4919_, v___y_4920_);
return v_res_4922_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__2(lean_object* v_config_4923_, lean_object* v___x_4924_, lean_object* v_mvarId_4925_, lean_object* v_fvars_4926_, lean_object* v___y_4927_, lean_object* v___y_4928_, lean_object* v___y_4929_, lean_object* v___y_4930_){
_start:
{
lean_object* v___f_4932_; lean_object* v___f_4933_; lean_object* v___x_4934_; 
lean_inc_n(v_mvarId_4925_, 2);
v___f_4932_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__0___boxed), 8, 2);
lean_closure_set(v___f_4932_, 0, v_mvarId_4925_);
lean_closure_set(v___f_4932_, 1, v_fvars_4926_);
v___f_4933_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4933_, 0, v_mvarId_4925_);
lean_closure_set(v___f_4933_, 1, v_config_4923_);
lean_closure_set(v___f_4933_, 2, v___f_4932_);
lean_closure_set(v___f_4933_, 3, v___x_4924_);
v___x_4934_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4925_, v___f_4933_, v___y_4927_, v___y_4928_, v___y_4929_, v___y_4930_);
return v___x_4934_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__2___boxed(lean_object* v_config_4935_, lean_object* v___x_4936_, lean_object* v_mvarId_4937_, lean_object* v_fvars_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_, lean_object* v___y_4941_, lean_object* v___y_4942_, lean_object* v___y_4943_){
_start:
{
lean_object* v_res_4944_; 
v_res_4944_ = l_Lean_MVarId_liftLetsLocalDecl___lam__2(v_config_4935_, v___x_4936_, v_mvarId_4937_, v_fvars_4938_, v___y_4939_, v___y_4940_, v___y_4941_, v___y_4942_);
lean_dec(v___y_4942_);
lean_dec_ref(v___y_4941_);
lean_dec(v___y_4940_);
lean_dec_ref(v___y_4939_);
return v_res_4944_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl(lean_object* v_mvarId_4945_, lean_object* v_fvarId_4946_, lean_object* v_config_4947_, lean_object* v_a_4948_, lean_object* v_a_4949_, lean_object* v_a_4950_, lean_object* v_a_4951_){
_start:
{
lean_object* v___x_4953_; lean_object* v___f_4954_; lean_object* v___x_4955_; 
v___x_4953_ = ((lean_object*)(l_Lean_MVarId_liftLets___closed__1));
v___f_4954_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__2___boxed), 9, 2);
lean_closure_set(v___f_4954_, 0, v_config_4947_);
lean_closure_set(v___f_4954_, 1, v___x_4953_);
lean_inc(v_mvarId_4945_);
v___x_4955_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4945_, v___x_4953_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_);
if (lean_obj_tag(v___x_4955_) == 0)
{
lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; uint8_t v___x_4959_; lean_object* v___x_4960_; 
lean_dec_ref_known(v___x_4955_, 1);
v___x_4956_ = lean_unsigned_to_nat(1u);
v___x_4957_ = lean_mk_empty_array_with_capacity(v___x_4956_);
v___x_4958_ = lean_array_push(v___x_4957_, v_fvarId_4946_);
v___x_4959_ = 0;
v___x_4960_ = l_Lean_MVarId_withReverted___redArg(v_mvarId_4945_, v___x_4958_, v___f_4954_, v___x_4959_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_);
if (lean_obj_tag(v___x_4960_) == 0)
{
lean_object* v_a_4961_; lean_object* v___x_4963_; uint8_t v_isShared_4964_; uint8_t v_isSharedCheck_4969_; 
v_a_4961_ = lean_ctor_get(v___x_4960_, 0);
v_isSharedCheck_4969_ = !lean_is_exclusive(v___x_4960_);
if (v_isSharedCheck_4969_ == 0)
{
v___x_4963_ = v___x_4960_;
v_isShared_4964_ = v_isSharedCheck_4969_;
goto v_resetjp_4962_;
}
else
{
lean_inc(v_a_4961_);
lean_dec(v___x_4960_);
v___x_4963_ = lean_box(0);
v_isShared_4964_ = v_isSharedCheck_4969_;
goto v_resetjp_4962_;
}
v_resetjp_4962_:
{
lean_object* v_snd_4965_; lean_object* v___x_4967_; 
v_snd_4965_ = lean_ctor_get(v_a_4961_, 1);
lean_inc(v_snd_4965_);
lean_dec(v_a_4961_);
if (v_isShared_4964_ == 0)
{
lean_ctor_set(v___x_4963_, 0, v_snd_4965_);
v___x_4967_ = v___x_4963_;
goto v_reusejp_4966_;
}
else
{
lean_object* v_reuseFailAlloc_4968_; 
v_reuseFailAlloc_4968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4968_, 0, v_snd_4965_);
v___x_4967_ = v_reuseFailAlloc_4968_;
goto v_reusejp_4966_;
}
v_reusejp_4966_:
{
return v___x_4967_;
}
}
}
else
{
lean_object* v_a_4970_; lean_object* v___x_4972_; uint8_t v_isShared_4973_; uint8_t v_isSharedCheck_4977_; 
v_a_4970_ = lean_ctor_get(v___x_4960_, 0);
v_isSharedCheck_4977_ = !lean_is_exclusive(v___x_4960_);
if (v_isSharedCheck_4977_ == 0)
{
v___x_4972_ = v___x_4960_;
v_isShared_4973_ = v_isSharedCheck_4977_;
goto v_resetjp_4971_;
}
else
{
lean_inc(v_a_4970_);
lean_dec(v___x_4960_);
v___x_4972_ = lean_box(0);
v_isShared_4973_ = v_isSharedCheck_4977_;
goto v_resetjp_4971_;
}
v_resetjp_4971_:
{
lean_object* v___x_4975_; 
if (v_isShared_4973_ == 0)
{
v___x_4975_ = v___x_4972_;
goto v_reusejp_4974_;
}
else
{
lean_object* v_reuseFailAlloc_4976_; 
v_reuseFailAlloc_4976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4976_, 0, v_a_4970_);
v___x_4975_ = v_reuseFailAlloc_4976_;
goto v_reusejp_4974_;
}
v_reusejp_4974_:
{
return v___x_4975_;
}
}
}
}
else
{
lean_object* v_a_4978_; lean_object* v___x_4980_; uint8_t v_isShared_4981_; uint8_t v_isSharedCheck_4985_; 
lean_dec_ref(v___f_4954_);
lean_dec(v_fvarId_4946_);
lean_dec(v_mvarId_4945_);
v_a_4978_ = lean_ctor_get(v___x_4955_, 0);
v_isSharedCheck_4985_ = !lean_is_exclusive(v___x_4955_);
if (v_isSharedCheck_4985_ == 0)
{
v___x_4980_ = v___x_4955_;
v_isShared_4981_ = v_isSharedCheck_4985_;
goto v_resetjp_4979_;
}
else
{
lean_inc(v_a_4978_);
lean_dec(v___x_4955_);
v___x_4980_ = lean_box(0);
v_isShared_4981_ = v_isSharedCheck_4985_;
goto v_resetjp_4979_;
}
v_resetjp_4979_:
{
lean_object* v___x_4983_; 
if (v_isShared_4981_ == 0)
{
v___x_4983_ = v___x_4980_;
goto v_reusejp_4982_;
}
else
{
lean_object* v_reuseFailAlloc_4984_; 
v_reuseFailAlloc_4984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4984_, 0, v_a_4978_);
v___x_4983_ = v_reuseFailAlloc_4984_;
goto v_reusejp_4982_;
}
v_reusejp_4982_:
{
return v___x_4983_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___boxed(lean_object* v_mvarId_4986_, lean_object* v_fvarId_4987_, lean_object* v_config_4988_, lean_object* v_a_4989_, lean_object* v_a_4990_, lean_object* v_a_4991_, lean_object* v_a_4992_, lean_object* v_a_4993_){
_start:
{
lean_object* v_res_4994_; 
v_res_4994_ = l_Lean_MVarId_liftLetsLocalDecl(v_mvarId_4986_, v_fvarId_4987_, v_config_4988_, v_a_4989_, v_a_4990_, v_a_4991_, v_a_4992_);
lean_dec(v_a_4992_);
lean_dec_ref(v_a_4991_);
lean_dec(v_a_4990_);
lean_dec_ref(v_a_4989_);
return v_res_4994_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___lam__0(lean_object* v_mvarId_4995_, lean_object* v___x_4996_, uint8_t v_failIfUnchanged_4997_, lean_object* v___y_4998_, lean_object* v___y_4999_, lean_object* v___y_5000_, lean_object* v___y_5001_){
_start:
{
lean_object* v___x_5003_; 
lean_inc(v___x_4996_);
lean_inc(v_mvarId_4995_);
v___x_5003_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4995_, v___x_4996_, v___y_4998_, v___y_4999_, v___y_5000_, v___y_5001_);
if (lean_obj_tag(v___x_5003_) == 0)
{
lean_object* v___x_5004_; 
lean_dec_ref_known(v___x_5003_, 1);
lean_inc(v_mvarId_4995_);
v___x_5004_ = l_Lean_MVarId_getType(v_mvarId_4995_, v___y_4998_, v___y_4999_, v___y_5000_, v___y_5001_);
if (lean_obj_tag(v___x_5004_) == 0)
{
lean_object* v_a_5005_; lean_object* v___x_5006_; 
v_a_5005_ = lean_ctor_get(v___x_5004_, 0);
lean_inc_n(v_a_5005_, 2);
lean_dec_ref_known(v___x_5004_, 1);
v___x_5006_ = l_Lean_Meta_letToHave(v_a_5005_, v___y_4998_, v___y_4999_, v___y_5000_, v___y_5001_);
if (lean_obj_tag(v___x_5006_) == 0)
{
if (v_failIfUnchanged_4997_ == 0)
{
lean_object* v_a_5007_; lean_object* v___x_5008_; 
lean_dec(v_a_5005_);
lean_dec(v___x_4996_);
v_a_5007_ = lean_ctor_get(v___x_5006_, 0);
lean_inc(v_a_5007_);
lean_dec_ref_known(v___x_5006_, 1);
v___x_5008_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4995_, v_a_5007_, v___y_4998_, v___y_4999_, v___y_5000_, v___y_5001_);
return v___x_5008_;
}
else
{
lean_object* v_a_5009_; uint8_t v___x_5010_; 
v_a_5009_ = lean_ctor_get(v___x_5006_, 0);
lean_inc(v_a_5009_);
lean_dec_ref_known(v___x_5006_, 1);
v___x_5010_ = lean_expr_eqv(v_a_5005_, v_a_5009_);
lean_dec(v_a_5005_);
if (v___x_5010_ == 0)
{
lean_object* v___x_5011_; 
lean_dec(v___x_4996_);
v___x_5011_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4995_, v_a_5009_, v___y_4998_, v___y_4999_, v___y_5000_, v___y_5001_);
return v___x_5011_;
}
else
{
lean_object* v___x_5012_; 
lean_inc(v_mvarId_4995_);
v___x_5012_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4996_, v_mvarId_4995_, v___y_4998_, v___y_4999_, v___y_5000_, v___y_5001_);
if (lean_obj_tag(v___x_5012_) == 0)
{
lean_object* v___x_5013_; 
lean_dec_ref_known(v___x_5012_, 1);
v___x_5013_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4995_, v_a_5009_, v___y_4998_, v___y_4999_, v___y_5000_, v___y_5001_);
return v___x_5013_;
}
else
{
lean_object* v_a_5014_; lean_object* v___x_5016_; uint8_t v_isShared_5017_; uint8_t v_isSharedCheck_5021_; 
lean_dec(v_a_5009_);
lean_dec(v_mvarId_4995_);
v_a_5014_ = lean_ctor_get(v___x_5012_, 0);
v_isSharedCheck_5021_ = !lean_is_exclusive(v___x_5012_);
if (v_isSharedCheck_5021_ == 0)
{
v___x_5016_ = v___x_5012_;
v_isShared_5017_ = v_isSharedCheck_5021_;
goto v_resetjp_5015_;
}
else
{
lean_inc(v_a_5014_);
lean_dec(v___x_5012_);
v___x_5016_ = lean_box(0);
v_isShared_5017_ = v_isSharedCheck_5021_;
goto v_resetjp_5015_;
}
v_resetjp_5015_:
{
lean_object* v___x_5019_; 
if (v_isShared_5017_ == 0)
{
v___x_5019_ = v___x_5016_;
goto v_reusejp_5018_;
}
else
{
lean_object* v_reuseFailAlloc_5020_; 
v_reuseFailAlloc_5020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5020_, 0, v_a_5014_);
v___x_5019_ = v_reuseFailAlloc_5020_;
goto v_reusejp_5018_;
}
v_reusejp_5018_:
{
return v___x_5019_;
}
}
}
}
}
}
else
{
lean_object* v_a_5022_; lean_object* v___x_5024_; uint8_t v_isShared_5025_; uint8_t v_isSharedCheck_5029_; 
lean_dec(v_a_5005_);
lean_dec(v___x_4996_);
lean_dec(v_mvarId_4995_);
v_a_5022_ = lean_ctor_get(v___x_5006_, 0);
v_isSharedCheck_5029_ = !lean_is_exclusive(v___x_5006_);
if (v_isSharedCheck_5029_ == 0)
{
v___x_5024_ = v___x_5006_;
v_isShared_5025_ = v_isSharedCheck_5029_;
goto v_resetjp_5023_;
}
else
{
lean_inc(v_a_5022_);
lean_dec(v___x_5006_);
v___x_5024_ = lean_box(0);
v_isShared_5025_ = v_isSharedCheck_5029_;
goto v_resetjp_5023_;
}
v_resetjp_5023_:
{
lean_object* v___x_5027_; 
if (v_isShared_5025_ == 0)
{
v___x_5027_ = v___x_5024_;
goto v_reusejp_5026_;
}
else
{
lean_object* v_reuseFailAlloc_5028_; 
v_reuseFailAlloc_5028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5028_, 0, v_a_5022_);
v___x_5027_ = v_reuseFailAlloc_5028_;
goto v_reusejp_5026_;
}
v_reusejp_5026_:
{
return v___x_5027_;
}
}
}
}
else
{
lean_object* v_a_5030_; lean_object* v___x_5032_; uint8_t v_isShared_5033_; uint8_t v_isSharedCheck_5037_; 
lean_dec(v___x_4996_);
lean_dec(v_mvarId_4995_);
v_a_5030_ = lean_ctor_get(v___x_5004_, 0);
v_isSharedCheck_5037_ = !lean_is_exclusive(v___x_5004_);
if (v_isSharedCheck_5037_ == 0)
{
v___x_5032_ = v___x_5004_;
v_isShared_5033_ = v_isSharedCheck_5037_;
goto v_resetjp_5031_;
}
else
{
lean_inc(v_a_5030_);
lean_dec(v___x_5004_);
v___x_5032_ = lean_box(0);
v_isShared_5033_ = v_isSharedCheck_5037_;
goto v_resetjp_5031_;
}
v_resetjp_5031_:
{
lean_object* v___x_5035_; 
if (v_isShared_5033_ == 0)
{
v___x_5035_ = v___x_5032_;
goto v_reusejp_5034_;
}
else
{
lean_object* v_reuseFailAlloc_5036_; 
v_reuseFailAlloc_5036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5036_, 0, v_a_5030_);
v___x_5035_ = v_reuseFailAlloc_5036_;
goto v_reusejp_5034_;
}
v_reusejp_5034_:
{
return v___x_5035_;
}
}
}
}
else
{
lean_object* v_a_5038_; lean_object* v___x_5040_; uint8_t v_isShared_5041_; uint8_t v_isSharedCheck_5045_; 
lean_dec(v___x_4996_);
lean_dec(v_mvarId_4995_);
v_a_5038_ = lean_ctor_get(v___x_5003_, 0);
v_isSharedCheck_5045_ = !lean_is_exclusive(v___x_5003_);
if (v_isSharedCheck_5045_ == 0)
{
v___x_5040_ = v___x_5003_;
v_isShared_5041_ = v_isSharedCheck_5045_;
goto v_resetjp_5039_;
}
else
{
lean_inc(v_a_5038_);
lean_dec(v___x_5003_);
v___x_5040_ = lean_box(0);
v_isShared_5041_ = v_isSharedCheck_5045_;
goto v_resetjp_5039_;
}
v_resetjp_5039_:
{
lean_object* v___x_5043_; 
if (v_isShared_5041_ == 0)
{
v___x_5043_ = v___x_5040_;
goto v_reusejp_5042_;
}
else
{
lean_object* v_reuseFailAlloc_5044_; 
v_reuseFailAlloc_5044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5044_, 0, v_a_5038_);
v___x_5043_ = v_reuseFailAlloc_5044_;
goto v_reusejp_5042_;
}
v_reusejp_5042_:
{
return v___x_5043_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___lam__0___boxed(lean_object* v_mvarId_5046_, lean_object* v___x_5047_, lean_object* v_failIfUnchanged_5048_, lean_object* v___y_5049_, lean_object* v___y_5050_, lean_object* v___y_5051_, lean_object* v___y_5052_, lean_object* v___y_5053_){
_start:
{
uint8_t v_failIfUnchanged_boxed_5054_; lean_object* v_res_5055_; 
v_failIfUnchanged_boxed_5054_ = lean_unbox(v_failIfUnchanged_5048_);
v_res_5055_ = l_Lean_MVarId_letToHave___lam__0(v_mvarId_5046_, v___x_5047_, v_failIfUnchanged_boxed_5054_, v___y_5049_, v___y_5050_, v___y_5051_, v___y_5052_);
lean_dec(v___y_5052_);
lean_dec_ref(v___y_5051_);
lean_dec(v___y_5050_);
lean_dec_ref(v___y_5049_);
return v_res_5055_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave(lean_object* v_mvarId_5059_, uint8_t v_failIfUnchanged_5060_, lean_object* v_a_5061_, lean_object* v_a_5062_, lean_object* v_a_5063_, lean_object* v_a_5064_){
_start:
{
lean_object* v___x_5066_; lean_object* v___x_5067_; lean_object* v___f_5068_; lean_object* v___x_5069_; 
v___x_5066_ = ((lean_object*)(l_Lean_MVarId_letToHave___closed__1));
v___x_5067_ = lean_box(v_failIfUnchanged_5060_);
lean_inc(v_mvarId_5059_);
v___f_5068_ = lean_alloc_closure((void*)(l_Lean_MVarId_letToHave___lam__0___boxed), 8, 3);
lean_closure_set(v___f_5068_, 0, v_mvarId_5059_);
lean_closure_set(v___f_5068_, 1, v___x_5066_);
lean_closure_set(v___f_5068_, 2, v___x_5067_);
v___x_5069_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_5059_, v___f_5068_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_);
return v___x_5069_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___boxed(lean_object* v_mvarId_5070_, lean_object* v_failIfUnchanged_5071_, lean_object* v_a_5072_, lean_object* v_a_5073_, lean_object* v_a_5074_, lean_object* v_a_5075_, lean_object* v_a_5076_){
_start:
{
uint8_t v_failIfUnchanged_boxed_5077_; lean_object* v_res_5078_; 
v_failIfUnchanged_boxed_5077_ = lean_unbox(v_failIfUnchanged_5071_);
v_res_5078_ = l_Lean_MVarId_letToHave(v_mvarId_5070_, v_failIfUnchanged_boxed_5077_, v_a_5072_, v_a_5073_, v_a_5074_, v_a_5075_);
lean_dec(v_a_5075_);
lean_dec_ref(v_a_5074_);
lean_dec(v_a_5073_);
lean_dec_ref(v_a_5072_);
return v_res_5078_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___lam__0(lean_object* v_mvarId_5079_, lean_object* v___x_5080_, lean_object* v_fvarId_5081_, uint8_t v_failIfUnchanged_5082_, lean_object* v___y_5083_, lean_object* v___y_5084_, lean_object* v___y_5085_, lean_object* v___y_5086_){
_start:
{
lean_object* v___x_5088_; 
lean_inc(v___x_5080_);
lean_inc(v_mvarId_5079_);
v___x_5088_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_5079_, v___x_5080_, v___y_5083_, v___y_5084_, v___y_5085_, v___y_5086_);
if (lean_obj_tag(v___x_5088_) == 0)
{
lean_object* v___x_5089_; 
lean_dec_ref_known(v___x_5088_, 1);
lean_inc(v_fvarId_5081_);
v___x_5089_ = l_Lean_FVarId_getType___redArg(v_fvarId_5081_, v___y_5083_, v___y_5085_, v___y_5086_);
if (lean_obj_tag(v___x_5089_) == 0)
{
lean_object* v_a_5090_; lean_object* v___x_5091_; 
v_a_5090_ = lean_ctor_get(v___x_5089_, 0);
lean_inc_n(v_a_5090_, 2);
lean_dec_ref_known(v___x_5089_, 1);
v___x_5091_ = l_Lean_Meta_letToHave(v_a_5090_, v___y_5083_, v___y_5084_, v___y_5085_, v___y_5086_);
if (lean_obj_tag(v___x_5091_) == 0)
{
if (v_failIfUnchanged_5082_ == 0)
{
lean_object* v_a_5092_; lean_object* v___x_5093_; 
lean_dec(v_a_5090_);
lean_dec(v___x_5080_);
v_a_5092_ = lean_ctor_get(v___x_5091_, 0);
lean_inc(v_a_5092_);
lean_dec_ref_known(v___x_5091_, 1);
v___x_5093_ = l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_5079_, v_fvarId_5081_, v_a_5092_, v___y_5083_, v___y_5084_, v___y_5085_, v___y_5086_);
return v___x_5093_;
}
else
{
lean_object* v_a_5094_; uint8_t v___x_5095_; 
v_a_5094_ = lean_ctor_get(v___x_5091_, 0);
lean_inc(v_a_5094_);
lean_dec_ref_known(v___x_5091_, 1);
v___x_5095_ = lean_expr_eqv(v_a_5090_, v_a_5094_);
lean_dec(v_a_5090_);
if (v___x_5095_ == 0)
{
lean_object* v___x_5096_; 
lean_dec(v___x_5080_);
v___x_5096_ = l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_5079_, v_fvarId_5081_, v_a_5094_, v___y_5083_, v___y_5084_, v___y_5085_, v___y_5086_);
return v___x_5096_;
}
else
{
lean_object* v___x_5097_; 
lean_inc(v_mvarId_5079_);
v___x_5097_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_5080_, v_mvarId_5079_, v___y_5083_, v___y_5084_, v___y_5085_, v___y_5086_);
if (lean_obj_tag(v___x_5097_) == 0)
{
lean_object* v___x_5098_; 
lean_dec_ref_known(v___x_5097_, 1);
v___x_5098_ = l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_5079_, v_fvarId_5081_, v_a_5094_, v___y_5083_, v___y_5084_, v___y_5085_, v___y_5086_);
return v___x_5098_;
}
else
{
lean_object* v_a_5099_; lean_object* v___x_5101_; uint8_t v_isShared_5102_; uint8_t v_isSharedCheck_5106_; 
lean_dec(v_a_5094_);
lean_dec(v_fvarId_5081_);
lean_dec(v_mvarId_5079_);
v_a_5099_ = lean_ctor_get(v___x_5097_, 0);
v_isSharedCheck_5106_ = !lean_is_exclusive(v___x_5097_);
if (v_isSharedCheck_5106_ == 0)
{
v___x_5101_ = v___x_5097_;
v_isShared_5102_ = v_isSharedCheck_5106_;
goto v_resetjp_5100_;
}
else
{
lean_inc(v_a_5099_);
lean_dec(v___x_5097_);
v___x_5101_ = lean_box(0);
v_isShared_5102_ = v_isSharedCheck_5106_;
goto v_resetjp_5100_;
}
v_resetjp_5100_:
{
lean_object* v___x_5104_; 
if (v_isShared_5102_ == 0)
{
v___x_5104_ = v___x_5101_;
goto v_reusejp_5103_;
}
else
{
lean_object* v_reuseFailAlloc_5105_; 
v_reuseFailAlloc_5105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5105_, 0, v_a_5099_);
v___x_5104_ = v_reuseFailAlloc_5105_;
goto v_reusejp_5103_;
}
v_reusejp_5103_:
{
return v___x_5104_;
}
}
}
}
}
}
else
{
lean_object* v_a_5107_; lean_object* v___x_5109_; uint8_t v_isShared_5110_; uint8_t v_isSharedCheck_5114_; 
lean_dec(v_a_5090_);
lean_dec(v_fvarId_5081_);
lean_dec(v___x_5080_);
lean_dec(v_mvarId_5079_);
v_a_5107_ = lean_ctor_get(v___x_5091_, 0);
v_isSharedCheck_5114_ = !lean_is_exclusive(v___x_5091_);
if (v_isSharedCheck_5114_ == 0)
{
v___x_5109_ = v___x_5091_;
v_isShared_5110_ = v_isSharedCheck_5114_;
goto v_resetjp_5108_;
}
else
{
lean_inc(v_a_5107_);
lean_dec(v___x_5091_);
v___x_5109_ = lean_box(0);
v_isShared_5110_ = v_isSharedCheck_5114_;
goto v_resetjp_5108_;
}
v_resetjp_5108_:
{
lean_object* v___x_5112_; 
if (v_isShared_5110_ == 0)
{
v___x_5112_ = v___x_5109_;
goto v_reusejp_5111_;
}
else
{
lean_object* v_reuseFailAlloc_5113_; 
v_reuseFailAlloc_5113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5113_, 0, v_a_5107_);
v___x_5112_ = v_reuseFailAlloc_5113_;
goto v_reusejp_5111_;
}
v_reusejp_5111_:
{
return v___x_5112_;
}
}
}
}
else
{
lean_object* v_a_5115_; lean_object* v___x_5117_; uint8_t v_isShared_5118_; uint8_t v_isSharedCheck_5122_; 
lean_dec(v_fvarId_5081_);
lean_dec(v___x_5080_);
lean_dec(v_mvarId_5079_);
v_a_5115_ = lean_ctor_get(v___x_5089_, 0);
v_isSharedCheck_5122_ = !lean_is_exclusive(v___x_5089_);
if (v_isSharedCheck_5122_ == 0)
{
v___x_5117_ = v___x_5089_;
v_isShared_5118_ = v_isSharedCheck_5122_;
goto v_resetjp_5116_;
}
else
{
lean_inc(v_a_5115_);
lean_dec(v___x_5089_);
v___x_5117_ = lean_box(0);
v_isShared_5118_ = v_isSharedCheck_5122_;
goto v_resetjp_5116_;
}
v_resetjp_5116_:
{
lean_object* v___x_5120_; 
if (v_isShared_5118_ == 0)
{
v___x_5120_ = v___x_5117_;
goto v_reusejp_5119_;
}
else
{
lean_object* v_reuseFailAlloc_5121_; 
v_reuseFailAlloc_5121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5121_, 0, v_a_5115_);
v___x_5120_ = v_reuseFailAlloc_5121_;
goto v_reusejp_5119_;
}
v_reusejp_5119_:
{
return v___x_5120_;
}
}
}
}
else
{
lean_object* v_a_5123_; lean_object* v___x_5125_; uint8_t v_isShared_5126_; uint8_t v_isSharedCheck_5130_; 
lean_dec(v_fvarId_5081_);
lean_dec(v___x_5080_);
lean_dec(v_mvarId_5079_);
v_a_5123_ = lean_ctor_get(v___x_5088_, 0);
v_isSharedCheck_5130_ = !lean_is_exclusive(v___x_5088_);
if (v_isSharedCheck_5130_ == 0)
{
v___x_5125_ = v___x_5088_;
v_isShared_5126_ = v_isSharedCheck_5130_;
goto v_resetjp_5124_;
}
else
{
lean_inc(v_a_5123_);
lean_dec(v___x_5088_);
v___x_5125_ = lean_box(0);
v_isShared_5126_ = v_isSharedCheck_5130_;
goto v_resetjp_5124_;
}
v_resetjp_5124_:
{
lean_object* v___x_5128_; 
if (v_isShared_5126_ == 0)
{
v___x_5128_ = v___x_5125_;
goto v_reusejp_5127_;
}
else
{
lean_object* v_reuseFailAlloc_5129_; 
v_reuseFailAlloc_5129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5129_, 0, v_a_5123_);
v___x_5128_ = v_reuseFailAlloc_5129_;
goto v_reusejp_5127_;
}
v_reusejp_5127_:
{
return v___x_5128_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___lam__0___boxed(lean_object* v_mvarId_5131_, lean_object* v___x_5132_, lean_object* v_fvarId_5133_, lean_object* v_failIfUnchanged_5134_, lean_object* v___y_5135_, lean_object* v___y_5136_, lean_object* v___y_5137_, lean_object* v___y_5138_, lean_object* v___y_5139_){
_start:
{
uint8_t v_failIfUnchanged_boxed_5140_; lean_object* v_res_5141_; 
v_failIfUnchanged_boxed_5140_ = lean_unbox(v_failIfUnchanged_5134_);
v_res_5141_ = l_Lean_MVarId_letToHaveLocalDecl___lam__0(v_mvarId_5131_, v___x_5132_, v_fvarId_5133_, v_failIfUnchanged_boxed_5140_, v___y_5135_, v___y_5136_, v___y_5137_, v___y_5138_);
lean_dec(v___y_5138_);
lean_dec_ref(v___y_5137_);
lean_dec(v___y_5136_);
lean_dec_ref(v___y_5135_);
return v_res_5141_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl(lean_object* v_mvarId_5142_, lean_object* v_fvarId_5143_, uint8_t v_failIfUnchanged_5144_, lean_object* v_a_5145_, lean_object* v_a_5146_, lean_object* v_a_5147_, lean_object* v_a_5148_){
_start:
{
lean_object* v___x_5150_; lean_object* v___x_5151_; lean_object* v___f_5152_; lean_object* v___x_5153_; 
v___x_5150_ = ((lean_object*)(l_Lean_MVarId_letToHave___closed__1));
v___x_5151_ = lean_box(v_failIfUnchanged_5144_);
lean_inc(v_mvarId_5142_);
v___f_5152_ = lean_alloc_closure((void*)(l_Lean_MVarId_letToHaveLocalDecl___lam__0___boxed), 9, 4);
lean_closure_set(v___f_5152_, 0, v_mvarId_5142_);
lean_closure_set(v___f_5152_, 1, v___x_5150_);
lean_closure_set(v___f_5152_, 2, v_fvarId_5143_);
lean_closure_set(v___f_5152_, 3, v___x_5151_);
v___x_5153_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_5142_, v___f_5152_, v_a_5145_, v_a_5146_, v_a_5147_, v_a_5148_);
return v___x_5153_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___boxed(lean_object* v_mvarId_5154_, lean_object* v_fvarId_5155_, lean_object* v_failIfUnchanged_5156_, lean_object* v_a_5157_, lean_object* v_a_5158_, lean_object* v_a_5159_, lean_object* v_a_5160_, lean_object* v_a_5161_){
_start:
{
uint8_t v_failIfUnchanged_boxed_5162_; lean_object* v_res_5163_; 
v_failIfUnchanged_boxed_5162_ = lean_unbox(v_failIfUnchanged_5156_);
v_res_5163_ = l_Lean_MVarId_letToHaveLocalDecl(v_mvarId_5154_, v_fvarId_5155_, v_failIfUnchanged_boxed_5162_, v_a_5157_, v_a_5158_, v_a_5159_, v_a_5160_);
lean_dec(v_a_5160_);
lean_dec_ref(v_a_5159_);
lean_dec(v_a_5158_);
lean_dec_ref(v_a_5157_);
return v_res_5163_;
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
