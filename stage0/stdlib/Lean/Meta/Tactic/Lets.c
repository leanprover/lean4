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
lean_object* l_Lean_LocalDecl_type(lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_value(lean_object*, uint8_t);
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
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_ExtractLets_flushDecls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0_value),((lean_object*)&l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0_value)}};
static const lean_object* l_Lean_Meta_ExtractLets_flushDecls___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_flushDecls___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_a_114_) == 0)
{
lean_dec(v_binderName_107_);
return v___x_113_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___boxed(lean_object* v_binderName_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(v_binderName_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_);
lean_dec(v_a_170_);
lean_dec_ref(v_a_169_);
lean_dec(v_a_168_);
lean_dec_ref(v_a_167_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f(lean_object* v_binderName_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(v_binderName_173_, v_a_174_, v_a_176_, v_a_179_, v_a_180_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___boxed(lean_object* v_binderName_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f(v_binderName_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_, v_a_190_);
lean_dec(v_a_190_);
lean_dec_ref(v_a_189_);
lean_dec(v_a_188_);
lean_dec_ref(v_a_187_);
lean_dec(v_a_186_);
lean_dec(v_a_185_);
lean_dec_ref(v_a_184_);
return v_res_192_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(lean_object* v_a_193_, lean_object* v_x_194_){
_start:
{
if (lean_obj_tag(v_x_194_) == 0)
{
uint8_t v___x_195_; 
v___x_195_ = 0;
return v___x_195_;
}
else
{
lean_object* v_head_196_; lean_object* v_tail_197_; uint8_t v___x_198_; 
v_head_196_ = lean_ctor_get(v_x_194_, 0);
v_tail_197_ = lean_ctor_get(v_x_194_, 1);
v___x_198_ = lean_expr_eqv(v_a_193_, v_head_196_);
if (v___x_198_ == 0)
{
v_x_194_ = v_tail_197_;
goto _start;
}
else
{
return v___x_198_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0___boxed(lean_object* v_a_200_, lean_object* v_x_201_){
_start:
{
uint8_t v_res_202_; lean_object* v_r_203_; 
v_res_202_ = l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(v_a_200_, v_x_201_);
lean_dec(v_x_201_);
lean_dec_ref(v_a_200_);
v_r_203_ = lean_box(v_res_202_);
return v_r_203_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(lean_object* v_fvars_204_, lean_object* v_e_205_){
_start:
{
uint8_t v___x_206_; lean_object* v_d_208_; lean_object* v_b_209_; 
v___x_206_ = l_Lean_Expr_hasFVar(v_e_205_);
if (v___x_206_ == 0)
{
lean_dec_ref(v_e_205_);
return v___x_206_;
}
else
{
switch(lean_obj_tag(v_e_205_))
{
case 1:
{
lean_object* v_fvarId_212_; lean_object* v___x_213_; uint8_t v___x_214_; 
v_fvarId_212_ = lean_ctor_get(v_e_205_, 0);
lean_inc(v_fvarId_212_);
lean_dec_ref_known(v_e_205_, 1);
v___x_213_ = l_Lean_Expr_fvar___override(v_fvarId_212_);
v___x_214_ = l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(v___x_213_, v_fvars_204_);
lean_dec_ref(v___x_213_);
return v___x_214_;
}
case 5:
{
lean_object* v_fn_215_; lean_object* v_arg_216_; uint8_t v___x_217_; 
v_fn_215_ = lean_ctor_get(v_e_205_, 0);
lean_inc_ref(v_fn_215_);
v_arg_216_ = lean_ctor_get(v_e_205_, 1);
lean_inc_ref(v_arg_216_);
lean_dec_ref_known(v_e_205_, 2);
v___x_217_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_204_, v_fn_215_);
if (v___x_217_ == 0)
{
v_e_205_ = v_arg_216_;
goto _start;
}
else
{
lean_dec_ref(v_arg_216_);
return v___x_206_;
}
}
case 6:
{
lean_object* v_binderType_219_; lean_object* v_body_220_; 
v_binderType_219_ = lean_ctor_get(v_e_205_, 1);
lean_inc_ref(v_binderType_219_);
v_body_220_ = lean_ctor_get(v_e_205_, 2);
lean_inc_ref(v_body_220_);
lean_dec_ref_known(v_e_205_, 3);
v_d_208_ = v_binderType_219_;
v_b_209_ = v_body_220_;
goto v___jp_207_;
}
case 7:
{
lean_object* v_binderType_221_; lean_object* v_body_222_; 
v_binderType_221_ = lean_ctor_get(v_e_205_, 1);
lean_inc_ref(v_binderType_221_);
v_body_222_ = lean_ctor_get(v_e_205_, 2);
lean_inc_ref(v_body_222_);
lean_dec_ref_known(v_e_205_, 3);
v_d_208_ = v_binderType_221_;
v_b_209_ = v_body_222_;
goto v___jp_207_;
}
case 8:
{
lean_object* v_type_223_; lean_object* v_value_224_; lean_object* v_body_225_; uint8_t v___x_226_; 
v_type_223_ = lean_ctor_get(v_e_205_, 1);
lean_inc_ref(v_type_223_);
v_value_224_ = lean_ctor_get(v_e_205_, 2);
lean_inc_ref(v_value_224_);
v_body_225_ = lean_ctor_get(v_e_205_, 3);
lean_inc_ref(v_body_225_);
lean_dec_ref_known(v_e_205_, 4);
v___x_226_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_204_, v_type_223_);
if (v___x_226_ == 0)
{
uint8_t v___x_227_; 
v___x_227_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_204_, v_value_224_);
if (v___x_227_ == 0)
{
v_e_205_ = v_body_225_;
goto _start;
}
else
{
lean_dec_ref(v_body_225_);
return v___x_206_;
}
}
else
{
lean_dec_ref(v_body_225_);
lean_dec_ref(v_value_224_);
return v___x_206_;
}
}
case 10:
{
lean_object* v_expr_229_; 
v_expr_229_ = lean_ctor_get(v_e_205_, 1);
lean_inc_ref(v_expr_229_);
lean_dec_ref_known(v_e_205_, 2);
v_e_205_ = v_expr_229_;
goto _start;
}
case 11:
{
lean_object* v_struct_231_; 
v_struct_231_ = lean_ctor_get(v_e_205_, 2);
lean_inc_ref(v_struct_231_);
lean_dec_ref_known(v_e_205_, 3);
v_e_205_ = v_struct_231_;
goto _start;
}
default: 
{
uint8_t v___x_233_; 
lean_dec_ref(v_e_205_);
v___x_233_ = 0;
return v___x_233_;
}
}
}
v___jp_207_:
{
uint8_t v___x_210_; 
v___x_210_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_204_, v_d_208_);
if (v___x_210_ == 0)
{
v_e_205_ = v_b_209_;
goto _start;
}
else
{
lean_dec_ref(v_b_209_);
return v___x_206_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1___boxed(lean_object* v_fvars_234_, lean_object* v_e_235_){
_start:
{
uint8_t v_res_236_; lean_object* v_r_237_; 
v_res_236_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_234_, v_e_235_);
lean_dec(v_fvars_234_);
v_r_237_ = lean_box(v_res_236_);
return v_r_237_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_extractable(lean_object* v_fvars_238_, lean_object* v_e_239_){
_start:
{
uint8_t v___x_240_; 
v___x_240_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_238_, v_e_239_);
if (v___x_240_ == 0)
{
uint8_t v___x_241_; 
v___x_241_ = 1;
return v___x_241_;
}
else
{
uint8_t v___x_242_; 
v___x_242_ = 0;
return v___x_242_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractable___boxed(lean_object* v_fvars_243_, lean_object* v_e_244_){
_start:
{
uint8_t v_res_245_; lean_object* v_r_246_; 
v_res_245_ = l_Lean_Meta_ExtractLets_extractable(v_fvars_243_, v_e_244_);
lean_dec(v_fvars_243_);
v_r_246_ = lean_box(v_res_245_);
return v_r_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___redArg(lean_object* v_fvars_247_, lean_object* v_n_248_, lean_object* v_t_249_, lean_object* v_v_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_){
_start:
{
lean_object* v___y_257_; lean_object* v___x_262_; lean_object* v_a_263_; uint8_t v___x_264_; 
v___x_262_ = l_Lean_Meta_ExtractLets_hasNextName___redArg(v_a_251_, v_a_252_);
v_a_263_ = lean_ctor_get(v___x_262_, 0);
lean_inc(v_a_263_);
lean_dec_ref(v___x_262_);
v___x_264_ = lean_unbox(v_a_263_);
lean_dec(v_a_263_);
if (v___x_264_ == 0)
{
lean_dec_ref(v_v_250_);
lean_dec_ref(v_t_249_);
v___y_257_ = v_a_251_;
goto v___jp_256_;
}
else
{
uint8_t v___x_265_; 
v___x_265_ = l_Lean_Meta_ExtractLets_extractable(v_fvars_247_, v_t_249_);
if (v___x_265_ == 0)
{
lean_dec_ref(v_v_250_);
v___y_257_ = v_a_251_;
goto v___jp_256_;
}
else
{
uint8_t v___x_266_; 
v___x_266_ = l_Lean_Meta_ExtractLets_extractable(v_fvars_247_, v_v_250_);
if (v___x_266_ == 0)
{
v___y_257_ = v_a_251_;
goto v___jp_256_;
}
else
{
lean_object* v___x_267_; 
lean_inc(v_n_248_);
v___x_267_ = l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(v_n_248_, v_a_251_, v_a_252_, v_a_253_, v_a_254_);
if (lean_obj_tag(v___x_267_) == 0)
{
lean_object* v_a_268_; lean_object* v___x_270_; uint8_t v_isShared_271_; uint8_t v_isSharedCheck_278_; 
v_a_268_ = lean_ctor_get(v___x_267_, 0);
v_isSharedCheck_278_ = !lean_is_exclusive(v___x_267_);
if (v_isSharedCheck_278_ == 0)
{
v___x_270_ = v___x_267_;
v_isShared_271_ = v_isSharedCheck_278_;
goto v_resetjp_269_;
}
else
{
lean_inc(v_a_268_);
lean_dec(v___x_267_);
v___x_270_ = lean_box(0);
v_isShared_271_ = v_isSharedCheck_278_;
goto v_resetjp_269_;
}
v_resetjp_269_:
{
if (lean_obj_tag(v_a_268_) == 0)
{
lean_del_object(v___x_270_);
v___y_257_ = v_a_251_;
goto v___jp_256_;
}
else
{
lean_object* v_val_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_276_; 
lean_dec(v_n_248_);
v_val_272_ = lean_ctor_get(v_a_268_, 0);
lean_inc(v_val_272_);
lean_dec_ref_known(v_a_268_, 1);
v___x_273_ = lean_box(v___x_265_);
v___x_274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_274_, 0, v___x_273_);
lean_ctor_set(v___x_274_, 1, v_val_272_);
if (v_isShared_271_ == 0)
{
lean_ctor_set(v___x_270_, 0, v___x_274_);
v___x_276_ = v___x_270_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_274_);
v___x_276_ = v_reuseFailAlloc_277_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
return v___x_276_;
}
}
}
}
else
{
lean_object* v_a_279_; lean_object* v___x_281_; uint8_t v_isShared_282_; uint8_t v_isSharedCheck_286_; 
lean_dec(v_n_248_);
v_a_279_ = lean_ctor_get(v___x_267_, 0);
v_isSharedCheck_286_ = !lean_is_exclusive(v___x_267_);
if (v_isSharedCheck_286_ == 0)
{
v___x_281_ = v___x_267_;
v_isShared_282_ = v_isSharedCheck_286_;
goto v_resetjp_280_;
}
else
{
lean_inc(v_a_279_);
lean_dec(v___x_267_);
v___x_281_ = lean_box(0);
v_isShared_282_ = v_isSharedCheck_286_;
goto v_resetjp_280_;
}
v_resetjp_280_:
{
lean_object* v___x_284_; 
if (v_isShared_282_ == 0)
{
v___x_284_ = v___x_281_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v_a_279_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
}
}
}
}
v___jp_256_:
{
uint8_t v_lift_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
v_lift_258_ = lean_ctor_get_uint8(v___y_257_, 10);
v___x_259_ = lean_box(v_lift_258_);
v___x_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v_n_248_);
v___x_261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_261_, 0, v___x_260_);
return v___x_261_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___redArg___boxed(lean_object* v_fvars_287_, lean_object* v_n_288_, lean_object* v_t_289_, lean_object* v_v_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l_Lean_Meta_ExtractLets_isExtractableLet___redArg(v_fvars_287_, v_n_288_, v_t_289_, v_v_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_);
lean_dec(v_a_294_);
lean_dec_ref(v_a_293_);
lean_dec(v_a_292_);
lean_dec_ref(v_a_291_);
lean_dec(v_fvars_287_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet(lean_object* v_fvars_297_, lean_object* v_n_298_, lean_object* v_t_299_, lean_object* v_v_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_){
_start:
{
lean_object* v___x_309_; 
v___x_309_ = l_Lean_Meta_ExtractLets_isExtractableLet___redArg(v_fvars_297_, v_n_298_, v_t_299_, v_v_300_, v_a_301_, v_a_303_, v_a_306_, v_a_307_);
return v___x_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___boxed(lean_object* v_fvars_310_, lean_object* v_n_311_, lean_object* v_t_312_, lean_object* v_v_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = l_Lean_Meta_ExtractLets_isExtractableLet(v_fvars_310_, v_n_311_, v_t_312_, v_v_313_, v_a_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_);
lean_dec(v_a_320_);
lean_dec_ref(v_a_319_);
lean_dec(v_a_318_);
lean_dec_ref(v_a_317_);
lean_dec(v_a_316_);
lean_dec(v_a_315_);
lean_dec_ref(v_a_314_);
lean_dec(v_fvars_310_);
return v_res_322_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(lean_object* v_a_323_, lean_object* v_x_324_){
_start:
{
if (lean_obj_tag(v_x_324_) == 0)
{
uint8_t v___x_325_; 
v___x_325_ = 0;
return v___x_325_;
}
else
{
lean_object* v_key_326_; lean_object* v_tail_327_; uint8_t v___x_328_; 
v_key_326_ = lean_ctor_get(v_x_324_, 0);
v_tail_327_ = lean_ctor_get(v_x_324_, 2);
v___x_328_ = l_Lean_ExprStructEq_beq(v_key_326_, v_a_323_);
if (v___x_328_ == 0)
{
v_x_324_ = v_tail_327_;
goto _start;
}
else
{
return v___x_328_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg___boxed(lean_object* v_a_330_, lean_object* v_x_331_){
_start:
{
uint8_t v_res_332_; lean_object* v_r_333_; 
v_res_332_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(v_a_330_, v_x_331_);
lean_dec(v_x_331_);
lean_dec_ref(v_a_330_);
v_r_333_ = lean_box(v_res_332_);
return v_r_333_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(lean_object* v_a_334_, lean_object* v_b_335_, lean_object* v_x_336_){
_start:
{
if (lean_obj_tag(v_x_336_) == 0)
{
lean_dec(v_b_335_);
lean_dec_ref(v_a_334_);
return v_x_336_;
}
else
{
lean_object* v_key_337_; lean_object* v_value_338_; lean_object* v_tail_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_351_; 
v_key_337_ = lean_ctor_get(v_x_336_, 0);
v_value_338_ = lean_ctor_get(v_x_336_, 1);
v_tail_339_ = lean_ctor_get(v_x_336_, 2);
v_isSharedCheck_351_ = !lean_is_exclusive(v_x_336_);
if (v_isSharedCheck_351_ == 0)
{
v___x_341_ = v_x_336_;
v_isShared_342_ = v_isSharedCheck_351_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_tail_339_);
lean_inc(v_value_338_);
lean_inc(v_key_337_);
lean_dec(v_x_336_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_351_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
uint8_t v___x_343_; 
v___x_343_ = l_Lean_ExprStructEq_beq(v_key_337_, v_a_334_);
if (v___x_343_ == 0)
{
lean_object* v___x_344_; lean_object* v___x_346_; 
v___x_344_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(v_a_334_, v_b_335_, v_tail_339_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 2, v___x_344_);
v___x_346_ = v___x_341_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v_key_337_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_value_338_);
lean_ctor_set(v_reuseFailAlloc_347_, 2, v___x_344_);
v___x_346_ = v_reuseFailAlloc_347_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
return v___x_346_;
}
}
else
{
lean_object* v___x_349_; 
lean_dec(v_value_338_);
lean_dec(v_key_337_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 1, v_b_335_);
lean_ctor_set(v___x_341_, 0, v_a_334_);
v___x_349_ = v___x_341_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v_a_334_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v_b_335_);
lean_ctor_set(v_reuseFailAlloc_350_, 2, v_tail_339_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
return v___x_349_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_352_, lean_object* v_x_353_){
_start:
{
if (lean_obj_tag(v_x_353_) == 0)
{
return v_x_352_;
}
else
{
lean_object* v_key_354_; lean_object* v_value_355_; lean_object* v_tail_356_; lean_object* v___x_358_; uint8_t v_isShared_359_; uint8_t v_isSharedCheck_379_; 
v_key_354_ = lean_ctor_get(v_x_353_, 0);
v_value_355_ = lean_ctor_get(v_x_353_, 1);
v_tail_356_ = lean_ctor_get(v_x_353_, 2);
v_isSharedCheck_379_ = !lean_is_exclusive(v_x_353_);
if (v_isSharedCheck_379_ == 0)
{
v___x_358_ = v_x_353_;
v_isShared_359_ = v_isSharedCheck_379_;
goto v_resetjp_357_;
}
else
{
lean_inc(v_tail_356_);
lean_inc(v_value_355_);
lean_inc(v_key_354_);
lean_dec(v_x_353_);
v___x_358_ = lean_box(0);
v_isShared_359_ = v_isSharedCheck_379_;
goto v_resetjp_357_;
}
v_resetjp_357_:
{
lean_object* v___x_360_; uint64_t v___x_361_; uint64_t v___x_362_; uint64_t v___x_363_; uint64_t v_fold_364_; uint64_t v___x_365_; uint64_t v___x_366_; uint64_t v___x_367_; size_t v___x_368_; size_t v___x_369_; size_t v___x_370_; size_t v___x_371_; size_t v___x_372_; lean_object* v___x_373_; lean_object* v___x_375_; 
v___x_360_ = lean_array_get_size(v_x_352_);
v___x_361_ = l_Lean_ExprStructEq_hash(v_key_354_);
v___x_362_ = 32ULL;
v___x_363_ = lean_uint64_shift_right(v___x_361_, v___x_362_);
v_fold_364_ = lean_uint64_xor(v___x_361_, v___x_363_);
v___x_365_ = 16ULL;
v___x_366_ = lean_uint64_shift_right(v_fold_364_, v___x_365_);
v___x_367_ = lean_uint64_xor(v_fold_364_, v___x_366_);
v___x_368_ = lean_uint64_to_usize(v___x_367_);
v___x_369_ = lean_usize_of_nat(v___x_360_);
v___x_370_ = ((size_t)1ULL);
v___x_371_ = lean_usize_sub(v___x_369_, v___x_370_);
v___x_372_ = lean_usize_land(v___x_368_, v___x_371_);
v___x_373_ = lean_array_uget_borrowed(v_x_352_, v___x_372_);
lean_inc(v___x_373_);
if (v_isShared_359_ == 0)
{
lean_ctor_set(v___x_358_, 2, v___x_373_);
v___x_375_ = v___x_358_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_key_354_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v_value_355_);
lean_ctor_set(v_reuseFailAlloc_378_, 2, v___x_373_);
v___x_375_ = v_reuseFailAlloc_378_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
lean_object* v___x_376_; 
v___x_376_ = lean_array_uset(v_x_352_, v___x_372_, v___x_375_);
v_x_352_ = v___x_376_;
v_x_353_ = v_tail_356_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(lean_object* v_i_380_, lean_object* v_source_381_, lean_object* v_target_382_){
_start:
{
lean_object* v___x_383_; uint8_t v___x_384_; 
v___x_383_ = lean_array_get_size(v_source_381_);
v___x_384_ = lean_nat_dec_lt(v_i_380_, v___x_383_);
if (v___x_384_ == 0)
{
lean_dec_ref(v_source_381_);
lean_dec(v_i_380_);
return v_target_382_;
}
else
{
lean_object* v_es_385_; lean_object* v___x_386_; lean_object* v_source_387_; lean_object* v_target_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v_es_385_ = lean_array_fget(v_source_381_, v_i_380_);
v___x_386_ = lean_box(0);
v_source_387_ = lean_array_fset(v_source_381_, v_i_380_, v___x_386_);
v_target_388_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(v_target_382_, v_es_385_);
v___x_389_ = lean_unsigned_to_nat(1u);
v___x_390_ = lean_nat_add(v_i_380_, v___x_389_);
lean_dec(v_i_380_);
v_i_380_ = v___x_390_;
v_source_381_ = v_source_387_;
v_target_382_ = v_target_388_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(lean_object* v_data_392_){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v_nbuckets_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_393_ = lean_array_get_size(v_data_392_);
v___x_394_ = lean_unsigned_to_nat(2u);
v_nbuckets_395_ = lean_nat_mul(v___x_393_, v___x_394_);
v___x_396_ = lean_unsigned_to_nat(0u);
v___x_397_ = lean_box(0);
v___x_398_ = lean_mk_array(v_nbuckets_395_, v___x_397_);
v___x_399_ = lean_array_propagate_mark(v_data_392_, v___x_398_);
v___x_400_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(v___x_396_, v_data_392_, v___x_399_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(lean_object* v_m_401_, lean_object* v_a_402_, lean_object* v_b_403_){
_start:
{
lean_object* v_size_404_; lean_object* v_buckets_405_; lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_448_; 
v_size_404_ = lean_ctor_get(v_m_401_, 0);
v_buckets_405_ = lean_ctor_get(v_m_401_, 1);
v_isSharedCheck_448_ = !lean_is_exclusive(v_m_401_);
if (v_isSharedCheck_448_ == 0)
{
v___x_407_ = v_m_401_;
v_isShared_408_ = v_isSharedCheck_448_;
goto v_resetjp_406_;
}
else
{
lean_inc(v_buckets_405_);
lean_inc(v_size_404_);
lean_dec(v_m_401_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_448_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v___x_409_; uint64_t v___x_410_; uint64_t v___x_411_; uint64_t v___x_412_; uint64_t v_fold_413_; uint64_t v___x_414_; uint64_t v___x_415_; uint64_t v___x_416_; size_t v___x_417_; size_t v___x_418_; size_t v___x_419_; size_t v___x_420_; size_t v___x_421_; lean_object* v_bkt_422_; uint8_t v___x_423_; 
v___x_409_ = lean_array_get_size(v_buckets_405_);
v___x_410_ = l_Lean_ExprStructEq_hash(v_a_402_);
v___x_411_ = 32ULL;
v___x_412_ = lean_uint64_shift_right(v___x_410_, v___x_411_);
v_fold_413_ = lean_uint64_xor(v___x_410_, v___x_412_);
v___x_414_ = 16ULL;
v___x_415_ = lean_uint64_shift_right(v_fold_413_, v___x_414_);
v___x_416_ = lean_uint64_xor(v_fold_413_, v___x_415_);
v___x_417_ = lean_uint64_to_usize(v___x_416_);
v___x_418_ = lean_usize_of_nat(v___x_409_);
v___x_419_ = ((size_t)1ULL);
v___x_420_ = lean_usize_sub(v___x_418_, v___x_419_);
v___x_421_ = lean_usize_land(v___x_417_, v___x_420_);
v_bkt_422_ = lean_array_uget_borrowed(v_buckets_405_, v___x_421_);
v___x_423_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(v_a_402_, v_bkt_422_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; lean_object* v_size_x27_425_; lean_object* v___x_426_; lean_object* v_buckets_x27_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; uint8_t v___x_433_; 
v___x_424_ = lean_unsigned_to_nat(1u);
v_size_x27_425_ = lean_nat_add(v_size_404_, v___x_424_);
lean_dec(v_size_404_);
lean_inc(v_bkt_422_);
v___x_426_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_426_, 0, v_a_402_);
lean_ctor_set(v___x_426_, 1, v_b_403_);
lean_ctor_set(v___x_426_, 2, v_bkt_422_);
v_buckets_x27_427_ = lean_array_uset(v_buckets_405_, v___x_421_, v___x_426_);
v___x_428_ = lean_unsigned_to_nat(4u);
v___x_429_ = lean_nat_mul(v_size_x27_425_, v___x_428_);
v___x_430_ = lean_unsigned_to_nat(3u);
v___x_431_ = lean_nat_div(v___x_429_, v___x_430_);
lean_dec(v___x_429_);
v___x_432_ = lean_array_get_size(v_buckets_x27_427_);
v___x_433_ = lean_nat_dec_le(v___x_431_, v___x_432_);
lean_dec(v___x_431_);
if (v___x_433_ == 0)
{
lean_object* v_val_434_; lean_object* v___x_436_; 
v_val_434_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(v_buckets_x27_427_);
if (v_isShared_408_ == 0)
{
lean_ctor_set(v___x_407_, 1, v_val_434_);
lean_ctor_set(v___x_407_, 0, v_size_x27_425_);
v___x_436_ = v___x_407_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v_size_x27_425_);
lean_ctor_set(v_reuseFailAlloc_437_, 1, v_val_434_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
return v___x_436_;
}
}
else
{
lean_object* v___x_439_; 
if (v_isShared_408_ == 0)
{
lean_ctor_set(v___x_407_, 1, v_buckets_x27_427_);
lean_ctor_set(v___x_407_, 0, v_size_x27_425_);
v___x_439_ = v___x_407_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v_size_x27_425_);
lean_ctor_set(v_reuseFailAlloc_440_, 1, v_buckets_x27_427_);
v___x_439_ = v_reuseFailAlloc_440_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
return v___x_439_;
}
}
}
else
{
lean_object* v___x_441_; lean_object* v_buckets_x27_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_446_; 
lean_inc(v_bkt_422_);
v___x_441_ = lean_box(0);
v_buckets_x27_442_ = lean_array_uset(v_buckets_405_, v___x_421_, v___x_441_);
v___x_443_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(v_a_402_, v_b_403_, v_bkt_422_);
v___x_444_ = lean_array_uset(v_buckets_x27_442_, v___x_421_, v___x_443_);
if (v_isShared_408_ == 0)
{
lean_ctor_set(v___x_407_, 1, v___x_444_);
v___x_446_ = v___x_407_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v_size_404_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v___x_444_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
return v___x_446_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___redArg(lean_object* v_decl_449_, uint8_t v_isLet_450_, lean_object* v_a_451_, lean_object* v_a_452_){
_start:
{
lean_object* v___x_454_; lean_object* v_fst_456_; lean_object* v_snd_457_; lean_object* v_givenNames_460_; lean_object* v_decls_461_; lean_object* v_valueMap_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_480_; 
v___x_454_ = lean_st_ref_take(v_a_452_);
v_givenNames_460_ = lean_ctor_get(v___x_454_, 0);
v_decls_461_ = lean_ctor_get(v___x_454_, 1);
v_valueMap_462_ = lean_ctor_get(v___x_454_, 2);
v_isSharedCheck_480_ = !lean_is_exclusive(v___x_454_);
if (v_isSharedCheck_480_ == 0)
{
v___x_464_ = v___x_454_;
v_isShared_465_ = v_isSharedCheck_480_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_valueMap_462_);
lean_inc(v_decls_461_);
lean_inc(v_givenNames_460_);
lean_dec(v___x_454_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_480_;
goto v_resetjp_463_;
}
v___jp_455_:
{
lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_458_ = lean_st_ref_put(v_a_452_, v_snd_457_);
v___x_459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_459_, 0, v_fst_456_);
return v___x_459_;
}
v_resetjp_463_:
{
uint8_t v_merge_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; 
v_merge_466_ = lean_ctor_get_uint8(v_a_451_, 6);
v___x_467_ = lean_box(0);
lean_inc_ref(v_decl_449_);
v___x_468_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_468_, 0, v_decl_449_);
lean_ctor_set_uint8(v___x_468_, sizeof(void*)*1, v_isLet_450_);
v___x_469_ = lean_array_push(v_decls_461_, v___x_468_);
if (v_merge_466_ == 0)
{
lean_object* v___x_471_; 
lean_dec_ref(v_decl_449_);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 1, v___x_469_);
v___x_471_ = v___x_464_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v_givenNames_460_);
lean_ctor_set(v_reuseFailAlloc_472_, 1, v___x_469_);
lean_ctor_set(v_reuseFailAlloc_472_, 2, v_valueMap_462_);
v___x_471_ = v_reuseFailAlloc_472_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
v_fst_456_ = v___x_467_;
v_snd_457_ = v___x_471_;
goto v___jp_455_;
}
}
else
{
uint8_t v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_478_; 
v___x_473_ = 0;
v___x_474_ = l_Lean_LocalDecl_value(v_decl_449_, v___x_473_);
v___x_475_ = l_Lean_LocalDecl_fvarId(v_decl_449_);
lean_dec_ref(v_decl_449_);
v___x_476_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_462_, v___x_474_, v___x_475_);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 2, v___x_476_);
lean_ctor_set(v___x_464_, 1, v___x_469_);
v___x_478_ = v___x_464_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v_givenNames_460_);
lean_ctor_set(v_reuseFailAlloc_479_, 1, v___x_469_);
lean_ctor_set(v_reuseFailAlloc_479_, 2, v___x_476_);
v___x_478_ = v_reuseFailAlloc_479_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
v_fst_456_ = v___x_467_;
v_snd_457_ = v___x_478_;
goto v___jp_455_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___redArg___boxed(lean_object* v_decl_481_, lean_object* v_isLet_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_){
_start:
{
uint8_t v_isLet_boxed_486_; lean_object* v_res_487_; 
v_isLet_boxed_486_ = lean_unbox(v_isLet_482_);
v_res_487_ = l_Lean_Meta_ExtractLets_addDecl___redArg(v_decl_481_, v_isLet_boxed_486_, v_a_483_, v_a_484_);
lean_dec(v_a_484_);
lean_dec_ref(v_a_483_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl(lean_object* v_decl_488_, uint8_t v_isLet_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
lean_object* v___x_498_; 
v___x_498_ = l_Lean_Meta_ExtractLets_addDecl___redArg(v_decl_488_, v_isLet_489_, v_a_490_, v_a_492_);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___boxed(lean_object* v_decl_499_, lean_object* v_isLet_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_){
_start:
{
uint8_t v_isLet_boxed_509_; lean_object* v_res_510_; 
v_isLet_boxed_509_ = lean_unbox(v_isLet_500_);
v_res_510_ = l_Lean_Meta_ExtractLets_addDecl(v_decl_499_, v_isLet_boxed_509_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_);
lean_dec(v_a_507_);
lean_dec_ref(v_a_506_);
lean_dec(v_a_505_);
lean_dec_ref(v_a_504_);
lean_dec(v_a_503_);
lean_dec(v_a_502_);
lean_dec_ref(v_a_501_);
return v_res_510_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0(lean_object* v_00_u03b2_511_, lean_object* v_m_512_, lean_object* v_a_513_, lean_object* v_b_514_){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_m_512_, v_a_513_, v_b_514_);
return v___x_515_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0(lean_object* v_00_u03b2_516_, lean_object* v_a_517_, lean_object* v_x_518_){
_start:
{
uint8_t v___x_519_; 
v___x_519_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(v_a_517_, v_x_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_520_, lean_object* v_a_521_, lean_object* v_x_522_){
_start:
{
uint8_t v_res_523_; lean_object* v_r_524_; 
v_res_523_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0(v_00_u03b2_520_, v_a_521_, v_x_522_);
lean_dec(v_x_522_);
lean_dec_ref(v_a_521_);
v_r_524_ = lean_box(v_res_523_);
return v_r_524_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1(lean_object* v_00_u03b2_525_, lean_object* v_data_526_){
_start:
{
lean_object* v___x_527_; 
v___x_527_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(v_data_526_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2(lean_object* v_00_u03b2_528_, lean_object* v_a_529_, lean_object* v_b_530_, lean_object* v_x_531_){
_start:
{
lean_object* v___x_532_; 
v___x_532_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(v_a_529_, v_b_530_, v_x_531_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_533_, lean_object* v_i_534_, lean_object* v_source_535_, lean_object* v_target_536_){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(v_i_534_, v_source_535_, v_target_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_538_, lean_object* v_x_539_, lean_object* v_x_540_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(v_x_539_, v_x_540_);
return v___x_541_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(lean_object* v_k_542_, lean_object* v_t_543_){
_start:
{
if (lean_obj_tag(v_t_543_) == 0)
{
lean_object* v_k_544_; lean_object* v_l_545_; lean_object* v_r_546_; uint8_t v___x_547_; 
v_k_544_ = lean_ctor_get(v_t_543_, 1);
v_l_545_ = lean_ctor_get(v_t_543_, 3);
v_r_546_ = lean_ctor_get(v_t_543_, 4);
v___x_547_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_542_, v_k_544_);
switch(v___x_547_)
{
case 0:
{
v_t_543_ = v_l_545_;
goto _start;
}
case 1:
{
uint8_t v___x_549_; 
v___x_549_ = 1;
return v___x_549_;
}
default: 
{
v_t_543_ = v_r_546_;
goto _start;
}
}
}
else
{
uint8_t v___x_551_; 
v___x_551_ = 0;
return v___x_551_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg___boxed(lean_object* v_k_552_, lean_object* v_t_553_){
_start:
{
uint8_t v_res_554_; lean_object* v_r_555_; 
v_res_554_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_k_552_, v_t_553_);
lean_dec(v_t_553_);
lean_dec(v_k_552_);
v_r_555_ = lean_box(v_res_554_);
return v_r_555_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(lean_object* v___x_556_, lean_object* v_e_557_){
_start:
{
uint8_t v___x_558_; lean_object* v_d_560_; lean_object* v_b_561_; 
v___x_558_ = l_Lean_Expr_hasFVar(v_e_557_);
if (v___x_558_ == 0)
{
return v___x_558_;
}
else
{
switch(lean_obj_tag(v_e_557_))
{
case 1:
{
lean_object* v_fvarId_564_; uint8_t v___x_565_; 
v_fvarId_564_ = lean_ctor_get(v_e_557_, 0);
v___x_565_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_fvarId_564_, v___x_556_);
return v___x_565_;
}
case 5:
{
lean_object* v_fn_566_; lean_object* v_arg_567_; uint8_t v___x_568_; 
v_fn_566_ = lean_ctor_get(v_e_557_, 0);
v_arg_567_ = lean_ctor_get(v_e_557_, 1);
v___x_568_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_556_, v_fn_566_);
if (v___x_568_ == 0)
{
v_e_557_ = v_arg_567_;
goto _start;
}
else
{
return v___x_558_;
}
}
case 6:
{
lean_object* v_binderType_570_; lean_object* v_body_571_; 
v_binderType_570_ = lean_ctor_get(v_e_557_, 1);
v_body_571_ = lean_ctor_get(v_e_557_, 2);
v_d_560_ = v_binderType_570_;
v_b_561_ = v_body_571_;
goto v___jp_559_;
}
case 7:
{
lean_object* v_binderType_572_; lean_object* v_body_573_; 
v_binderType_572_ = lean_ctor_get(v_e_557_, 1);
v_body_573_ = lean_ctor_get(v_e_557_, 2);
v_d_560_ = v_binderType_572_;
v_b_561_ = v_body_573_;
goto v___jp_559_;
}
case 8:
{
lean_object* v_type_574_; lean_object* v_value_575_; lean_object* v_body_576_; uint8_t v___x_577_; 
v_type_574_ = lean_ctor_get(v_e_557_, 1);
v_value_575_ = lean_ctor_get(v_e_557_, 2);
v_body_576_ = lean_ctor_get(v_e_557_, 3);
v___x_577_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_556_, v_type_574_);
if (v___x_577_ == 0)
{
uint8_t v___x_578_; 
v___x_578_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_556_, v_value_575_);
if (v___x_578_ == 0)
{
v_e_557_ = v_body_576_;
goto _start;
}
else
{
return v___x_558_;
}
}
else
{
return v___x_558_;
}
}
case 10:
{
lean_object* v_expr_580_; 
v_expr_580_ = lean_ctor_get(v_e_557_, 1);
v_e_557_ = v_expr_580_;
goto _start;
}
case 11:
{
lean_object* v_struct_582_; 
v_struct_582_ = lean_ctor_get(v_e_557_, 2);
v_e_557_ = v_struct_582_;
goto _start;
}
default: 
{
uint8_t v___x_584_; 
v___x_584_ = 0;
return v___x_584_;
}
}
}
v___jp_559_:
{
uint8_t v___x_562_; 
v___x_562_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_556_, v_d_560_);
if (v___x_562_ == 0)
{
v_e_557_ = v_b_561_;
goto _start;
}
else
{
return v___x_558_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1___boxed(lean_object* v___x_585_, lean_object* v_e_586_){
_start:
{
uint8_t v_res_587_; lean_object* v_r_588_; 
v_res_587_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_585_, v_e_586_);
lean_dec_ref(v_e_586_);
lean_dec(v___x_585_);
v_r_588_ = lean_box(v_res_587_);
return v_r_588_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___redArg(lean_object* v_as_589_, size_t v_sz_590_, size_t v_i_591_, lean_object* v_b_592_){
_start:
{
lean_object* v_a_595_; uint8_t v___x_599_; 
v___x_599_ = lean_usize_dec_lt(v_i_591_, v_sz_590_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; 
v___x_600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_600_, 0, v_b_592_);
return v___x_600_;
}
else
{
lean_object* v_snd_601_; lean_object* v_fst_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_631_; 
v_snd_601_ = lean_ctor_get(v_b_592_, 1);
v_fst_602_ = lean_ctor_get(v_b_592_, 0);
v_isSharedCheck_631_ = !lean_is_exclusive(v_b_592_);
if (v_isSharedCheck_631_ == 0)
{
v___x_604_ = v_b_592_;
v_isShared_605_ = v_isSharedCheck_631_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_snd_601_);
lean_inc(v_fst_602_);
lean_dec(v_b_592_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_631_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
lean_object* v_fst_606_; lean_object* v_snd_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_630_; 
v_fst_606_ = lean_ctor_get(v_snd_601_, 0);
v_snd_607_ = lean_ctor_get(v_snd_601_, 1);
v_isSharedCheck_630_ = !lean_is_exclusive(v_snd_601_);
if (v_isSharedCheck_630_ == 0)
{
v___x_609_ = v_snd_601_;
v_isShared_610_ = v_isSharedCheck_630_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_snd_607_);
lean_inc(v_fst_606_);
lean_dec(v_snd_601_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_630_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v_a_611_; lean_object* v_decl_612_; lean_object* v___x_623_; uint8_t v___x_624_; 
v_a_611_ = lean_array_uget_borrowed(v_as_589_, v_i_591_);
v_decl_612_ = lean_ctor_get(v_a_611_, 0);
v___x_623_ = l_Lean_LocalDecl_type(v_decl_612_);
v___x_624_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v_fst_602_, v___x_623_);
lean_dec_ref(v___x_623_);
if (v___x_624_ == 0)
{
lean_object* v___x_625_; uint8_t v___x_626_; 
v___x_625_ = l_Lean_LocalDecl_value(v_decl_612_, v___x_624_);
v___x_626_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v_fst_602_, v___x_625_);
lean_dec_ref(v___x_625_);
if (v___x_626_ == 0)
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; 
lean_del_object(v___x_609_);
lean_del_object(v___x_604_);
lean_inc(v_a_611_);
v___x_627_ = lean_array_push(v_fst_606_, v_a_611_);
v___x_628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_628_, 0, v___x_627_);
lean_ctor_set(v___x_628_, 1, v_snd_607_);
v___x_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_629_, 0, v_fst_602_);
lean_ctor_set(v___x_629_, 1, v___x_628_);
v_a_595_ = v___x_629_;
goto v___jp_594_;
}
else
{
goto v___jp_613_;
}
}
else
{
goto v___jp_613_;
}
v___jp_613_:
{
lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_618_; 
lean_inc(v_a_611_);
v___x_614_ = lean_array_push(v_snd_607_, v_a_611_);
v___x_615_ = l_Lean_LocalDecl_fvarId(v_decl_612_);
v___x_616_ = l_Lean_FVarIdSet_insert(v_fst_602_, v___x_615_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 1, v___x_614_);
v___x_618_ = v___x_609_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_fst_606_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v___x_614_);
v___x_618_ = v_reuseFailAlloc_622_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
lean_object* v___x_620_; 
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 1, v___x_618_);
lean_ctor_set(v___x_604_, 0, v___x_616_);
v___x_620_ = v___x_604_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_616_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v___x_618_);
v___x_620_ = v_reuseFailAlloc_621_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
v_a_595_ = v___x_620_;
goto v___jp_594_;
}
}
}
}
}
}
v___jp_594_:
{
size_t v___x_596_; size_t v___x_597_; 
v___x_596_ = ((size_t)1ULL);
v___x_597_ = lean_usize_add(v_i_591_, v___x_596_);
v_i_591_ = v___x_597_;
v_b_592_ = v_a_595_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___redArg___boxed(lean_object* v_as_632_, lean_object* v_sz_633_, lean_object* v_i_634_, lean_object* v_b_635_, lean_object* v___y_636_){
_start:
{
size_t v_sz_boxed_637_; size_t v_i_boxed_638_; lean_object* v_res_639_; 
v_sz_boxed_637_ = lean_unbox_usize(v_sz_633_);
lean_dec(v_sz_633_);
v_i_boxed_638_ = lean_unbox_usize(v_i_634_);
lean_dec(v_i_634_);
v_res_639_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___redArg(v_as_632_, v_sz_boxed_637_, v_i_boxed_638_, v_b_635_);
lean_dec_ref(v_as_632_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls(lean_object* v_fvar_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
lean_object* v_fvarSet_651_; lean_object* v_fvarSet_652_; lean_object* v___x_653_; lean_object* v_decls_654_; lean_object* v___x_655_; lean_object* v___x_656_; size_t v_sz_657_; size_t v___x_658_; lean_object* v___x_659_; 
v_fvarSet_651_ = lean_box(1);
v_fvarSet_652_ = l_Lean_FVarIdSet_insert(v_fvarSet_651_, v_fvar_642_);
v___x_653_ = lean_st_ref_get(v_a_645_);
v_decls_654_ = lean_ctor_get(v___x_653_, 1);
lean_inc_ref(v_decls_654_);
lean_dec(v___x_653_);
v___x_655_ = ((lean_object*)(l_Lean_Meta_ExtractLets_flushDecls___closed__0));
v___x_656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_656_, 0, v_fvarSet_652_);
lean_ctor_set(v___x_656_, 1, v___x_655_);
v_sz_657_ = lean_array_size(v_decls_654_);
v___x_658_ = ((size_t)0ULL);
v___x_659_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___redArg(v_decls_654_, v_sz_657_, v___x_658_, v___x_656_);
lean_dec_ref(v_decls_654_);
if (lean_obj_tag(v___x_659_) == 0)
{
lean_object* v_a_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_682_; 
v_a_660_ = lean_ctor_get(v___x_659_, 0);
v_isSharedCheck_682_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_682_ == 0)
{
v___x_662_ = v___x_659_;
v_isShared_663_ = v_isSharedCheck_682_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_a_660_);
lean_dec(v___x_659_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_682_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v_snd_664_; lean_object* v_fst_665_; lean_object* v_snd_666_; lean_object* v___x_667_; lean_object* v_givenNames_668_; lean_object* v_valueMap_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_680_; 
v_snd_664_ = lean_ctor_get(v_a_660_, 1);
lean_inc(v_snd_664_);
lean_dec(v_a_660_);
v_fst_665_ = lean_ctor_get(v_snd_664_, 0);
lean_inc(v_fst_665_);
v_snd_666_ = lean_ctor_get(v_snd_664_, 1);
lean_inc(v_snd_666_);
lean_dec(v_snd_664_);
v___x_667_ = lean_st_ref_take(v_a_645_);
v_givenNames_668_ = lean_ctor_get(v___x_667_, 0);
v_valueMap_669_ = lean_ctor_get(v___x_667_, 2);
v_isSharedCheck_680_ = !lean_is_exclusive(v___x_667_);
if (v_isSharedCheck_680_ == 0)
{
lean_object* v_unused_681_; 
v_unused_681_ = lean_ctor_get(v___x_667_, 1);
lean_dec(v_unused_681_);
v___x_671_ = v___x_667_;
v_isShared_672_ = v_isSharedCheck_680_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_valueMap_669_);
lean_inc(v_givenNames_668_);
lean_dec(v___x_667_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_680_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_674_; 
if (v_isShared_672_ == 0)
{
lean_ctor_set(v___x_671_, 1, v_fst_665_);
v___x_674_ = v___x_671_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_givenNames_668_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_fst_665_);
lean_ctor_set(v_reuseFailAlloc_679_, 2, v_valueMap_669_);
v___x_674_ = v_reuseFailAlloc_679_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
lean_object* v___x_675_; lean_object* v___x_677_; 
v___x_675_ = lean_st_ref_put(v_a_645_, v___x_674_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 0, v_snd_666_);
v___x_677_ = v___x_662_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_678_; 
v_reuseFailAlloc_678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_678_, 0, v_snd_666_);
v___x_677_ = v_reuseFailAlloc_678_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
return v___x_677_;
}
}
}
}
}
else
{
lean_object* v_a_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_690_; 
v_a_683_ = lean_ctor_get(v___x_659_, 0);
v_isSharedCheck_690_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v___x_659_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_a_683_);
lean_dec(v___x_659_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_688_; 
if (v_isShared_686_ == 0)
{
v___x_688_ = v___x_685_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_a_683_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls___boxed(lean_object* v_fvar_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l_Lean_Meta_ExtractLets_flushDecls(v_fvar_691_, v_a_692_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_);
lean_dec(v_a_698_);
lean_dec_ref(v_a_697_);
lean_dec(v_a_696_);
lean_dec_ref(v_a_695_);
lean_dec(v_a_694_);
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
return v_res_700_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0(lean_object* v_00_u03b2_701_, lean_object* v_k_702_, lean_object* v_t_703_){
_start:
{
uint8_t v___x_704_; 
v___x_704_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_k_702_, v_t_703_);
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___boxed(lean_object* v_00_u03b2_705_, lean_object* v_k_706_, lean_object* v_t_707_){
_start:
{
uint8_t v_res_708_; lean_object* v_r_709_; 
v_res_708_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0(v_00_u03b2_705_, v_k_706_, v_t_707_);
lean_dec(v_t_707_);
lean_dec(v_k_706_);
v_r_709_ = lean_box(v_res_708_);
return v_r_709_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(lean_object* v_as_710_, size_t v_sz_711_, size_t v_i_712_, lean_object* v_b_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_){
_start:
{
lean_object* v___x_722_; 
v___x_722_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___redArg(v_as_710_, v_sz_711_, v_i_712_, v_b_713_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___boxed(lean_object* v_as_723_, lean_object* v_sz_724_, lean_object* v_i_725_, lean_object* v_b_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_){
_start:
{
size_t v_sz_boxed_735_; size_t v_i_boxed_736_; lean_object* v_res_737_; 
v_sz_boxed_735_ = lean_unbox_usize(v_sz_724_);
lean_dec(v_sz_724_);
v_i_boxed_736_ = lean_unbox_usize(v_i_725_);
lean_dec(v_i_725_);
v_res_737_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v_as_723_, v_sz_boxed_735_, v_i_boxed_736_, v_b_726_, v___y_727_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_);
lean_dec(v___y_733_);
lean_dec_ref(v___y_732_);
lean_dec(v___y_731_);
lean_dec_ref(v___y_730_);
lean_dec(v___y_729_);
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
lean_dec_ref(v_as_723_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0(lean_object* v_x_738_){
_start:
{
lean_object* v_decl_739_; 
v_decl_739_ = lean_ctor_get(v_x_738_, 0);
lean_inc_ref(v_decl_739_);
return v_decl_739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0___boxed(lean_object* v_x_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0(v_x_740_);
lean_dec_ref(v_x_740_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1(lean_object* v_lctx_742_, lean_object* v_x1_743_, lean_object* v_x2_744_){
_start:
{
lean_object* v_decl_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v_decl_745_ = lean_ctor_get(v_x2_744_, 0);
v___x_746_ = l_Lean_LocalDecl_fvarId(v_decl_745_);
v___x_747_ = l_Lean_LocalContext_contains(v_lctx_742_, v___x_746_);
lean_dec(v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; 
v___x_748_ = lean_array_push(v_x1_743_, v_x2_744_);
return v___x_748_;
}
else
{
lean_dec_ref(v_x2_744_);
return v_x1_743_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1___boxed(lean_object* v_lctx_749_, lean_object* v_x1_750_, lean_object* v_x2_751_){
_start:
{
lean_object* v_res_752_; 
v_res_752_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1(v_lctx_749_, v_x1_750_, v_x2_751_);
lean_dec_ref(v_lctx_749_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2(lean_object* v___f_772_, lean_object* v_inst_773_, lean_object* v_inst_774_, lean_object* v_k_775_, lean_object* v_decls_776_, lean_object* v_lctx_777_){
_start:
{
lean_object* v___y_779_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; uint8_t v___x_790_; 
v___x_786_ = lean_unsigned_to_nat(0u);
v___x_787_ = lean_array_get_size(v_decls_776_);
v___x_788_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_789_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__9));
v___x_790_ = lean_nat_dec_lt(v___x_786_, v___x_787_);
if (v___x_790_ == 0)
{
lean_dec_ref(v_lctx_777_);
lean_dec_ref(v_decls_776_);
v___y_779_ = v___x_788_;
goto v___jp_778_;
}
else
{
lean_object* v___f_791_; size_t v___x_792_; size_t v___x_793_; lean_object* v___x_794_; 
v___f_791_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_791_, 0, v_lctx_777_);
v___x_792_ = ((size_t)0ULL);
v___x_793_ = lean_usize_of_nat(v___x_787_);
v___x_794_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_789_, v___f_791_, v_decls_776_, v___x_792_, v___x_793_, v___x_788_);
v___y_779_ = v___x_794_;
goto v___jp_778_;
}
v___jp_778_:
{
lean_object* v___x_780_; size_t v_sz_781_; size_t v___x_782_; lean_object* v_decls_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
v___x_780_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__9));
v_sz_781_ = lean_array_size(v___y_779_);
v___x_782_ = ((size_t)0ULL);
v_decls_783_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_780_, v___f_772_, v_sz_781_, v___x_782_, v___y_779_);
v___x_784_ = lean_array_to_list(v_decls_783_);
v___x_785_ = l_Lean_Meta_withExistingLocalDecls___redArg(v_inst_773_, v_inst_774_, v___x_784_, v_k_775_);
return v___x_785_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg(lean_object* v_inst_796_, lean_object* v_inst_797_, lean_object* v_inst_798_, lean_object* v_decls_799_, lean_object* v_k_800_){
_start:
{
lean_object* v_toBind_801_; lean_object* v___f_802_; lean_object* v___f_803_; lean_object* v___x_804_; 
v_toBind_801_ = lean_ctor_get(v_inst_796_, 1);
lean_inc(v_toBind_801_);
v___f_802_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___closed__0));
v___f_803_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2), 6, 5);
lean_closure_set(v___f_803_, 0, v___f_802_);
lean_closure_set(v___f_803_, 1, v_inst_797_);
lean_closure_set(v___f_803_, 2, v_inst_796_);
lean_closure_set(v___f_803_, 3, v_k_800_);
lean_closure_set(v___f_803_, 4, v_decls_799_);
v___x_804_ = lean_apply_4(v_toBind_801_, lean_box(0), lean_box(0), v_inst_798_, v___f_803_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext(lean_object* v_m_805_, lean_object* v_00_u03b1_806_, lean_object* v_inst_807_, lean_object* v_inst_808_, lean_object* v_inst_809_, lean_object* v_decls_810_, lean_object* v_k_811_){
_start:
{
lean_object* v___x_812_; 
v___x_812_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg(v_inst_807_, v_inst_808_, v_inst_809_, v_decls_810_, v_k_811_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(lean_object* v_as_813_, size_t v_i_814_, size_t v_stop_815_, lean_object* v_b_816_){
_start:
{
uint8_t v___x_817_; 
v___x_817_ = lean_usize_dec_eq(v_i_814_, v_stop_815_);
if (v___x_817_ == 0)
{
size_t v___x_818_; size_t v___x_819_; lean_object* v___x_820_; lean_object* v_decl_821_; uint8_t v_isLet_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
v___x_818_ = ((size_t)1ULL);
v___x_819_ = lean_usize_sub(v_i_814_, v___x_818_);
v___x_820_ = lean_array_uget_borrowed(v_as_813_, v___x_819_);
v_decl_821_ = lean_ctor_get(v___x_820_, 0);
v_isLet_822_ = lean_ctor_get_uint8(v___x_820_, sizeof(void*)*1);
v___x_823_ = l_Lean_LocalDecl_userName(v_decl_821_);
v___x_824_ = l_Lean_LocalDecl_type(v_decl_821_);
v___x_825_ = l_Lean_LocalDecl_value(v_decl_821_, v___x_817_);
lean_inc_ref(v_decl_821_);
v___x_826_ = l_Lean_LocalDecl_toExpr(v_decl_821_);
v___x_827_ = lean_unsigned_to_nat(1u);
v___x_828_ = lean_mk_empty_array_with_capacity(v___x_827_);
v___x_829_ = lean_array_push(v___x_828_, v___x_826_);
v___x_830_ = lean_expr_abstract(v_b_816_, v___x_829_);
lean_dec_ref(v___x_829_);
lean_dec_ref(v_b_816_);
if (v_isLet_822_ == 0)
{
uint8_t v___x_831_; lean_object* v___x_832_; 
v___x_831_ = 1;
v___x_832_ = l_Lean_Expr_letE___override(v___x_823_, v___x_824_, v___x_825_, v___x_830_, v___x_831_);
v_i_814_ = v___x_819_;
v_b_816_ = v___x_832_;
goto _start;
}
else
{
lean_object* v___x_834_; 
v___x_834_ = l_Lean_Expr_letE___override(v___x_823_, v___x_824_, v___x_825_, v___x_830_, v___x_817_);
v_i_814_ = v___x_819_;
v_b_816_ = v___x_834_;
goto _start;
}
}
else
{
return v_b_816_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0___boxed(lean_object* v_as_836_, lean_object* v_i_837_, lean_object* v_stop_838_, lean_object* v_b_839_){
_start:
{
size_t v_i_boxed_840_; size_t v_stop_boxed_841_; lean_object* v_res_842_; 
v_i_boxed_840_ = lean_unbox_usize(v_i_837_);
lean_dec(v_i_837_);
v_stop_boxed_841_ = lean_unbox_usize(v_stop_838_);
lean_dec(v_stop_838_);
v_res_842_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(v_as_836_, v_i_boxed_840_, v_stop_boxed_841_, v_b_839_);
lean_dec_ref(v_as_836_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_mkLetDecls(lean_object* v_decls_843_, lean_object* v_e_844_){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; uint8_t v___x_847_; 
v___x_845_ = lean_array_get_size(v_decls_843_);
v___x_846_ = lean_unsigned_to_nat(0u);
v___x_847_ = lean_nat_dec_lt(v___x_846_, v___x_845_);
if (v___x_847_ == 0)
{
return v_e_844_;
}
else
{
size_t v___x_848_; size_t v___x_849_; lean_object* v___x_850_; 
v___x_848_ = lean_usize_of_nat(v___x_845_);
v___x_849_ = ((size_t)0ULL);
v___x_850_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(v_decls_843_, v___x_848_, v___x_849_, v_e_844_);
return v___x_850_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_mkLetDecls___boxed(lean_object* v_decls_851_, lean_object* v_e_852_){
_start:
{
lean_object* v_res_853_; 
v_res_853_ = l_Lean_Meta_ExtractLets_mkLetDecls(v_decls_851_, v_e_852_);
lean_dec_ref(v_decls_851_);
return v_res_853_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(lean_object* v_fvarId_854_, size_t v_sz_855_, size_t v_i_856_, lean_object* v_bs_857_){
_start:
{
uint8_t v___x_858_; 
v___x_858_ = lean_usize_dec_lt(v_i_856_, v_sz_855_);
if (v___x_858_ == 0)
{
return v_bs_857_;
}
else
{
lean_object* v_v_859_; lean_object* v_decl_860_; lean_object* v___x_861_; lean_object* v_bs_x27_862_; lean_object* v___y_864_; lean_object* v___x_869_; uint8_t v___x_870_; 
v_v_859_ = lean_array_uget(v_bs_857_, v_i_856_);
v_decl_860_ = lean_ctor_get(v_v_859_, 0);
v___x_861_ = lean_unsigned_to_nat(0u);
v_bs_x27_862_ = lean_array_uset(v_bs_857_, v_i_856_, v___x_861_);
v___x_869_ = l_Lean_LocalDecl_fvarId(v_decl_860_);
v___x_870_ = l_Lean_instBEqFVarId_beq(v___x_869_, v_fvarId_854_);
lean_dec(v___x_869_);
if (v___x_870_ == 0)
{
v___y_864_ = v_v_859_;
goto v___jp_863_;
}
else
{
lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_877_; 
lean_inc_ref(v_decl_860_);
v_isSharedCheck_877_ = !lean_is_exclusive(v_v_859_);
if (v_isSharedCheck_877_ == 0)
{
lean_object* v_unused_878_; 
v_unused_878_ = lean_ctor_get(v_v_859_, 0);
lean_dec(v_unused_878_);
v___x_872_ = v_v_859_;
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
else
{
lean_dec(v_v_859_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
lean_object* v___x_875_; 
if (v_isShared_873_ == 0)
{
v___x_875_ = v___x_872_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_decl_860_);
v___x_875_ = v_reuseFailAlloc_876_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
lean_ctor_set_uint8(v___x_875_, sizeof(void*)*1, v___x_870_);
v___y_864_ = v___x_875_;
goto v___jp_863_;
}
}
}
v___jp_863_:
{
size_t v___x_865_; size_t v___x_866_; lean_object* v___x_867_; 
v___x_865_ = ((size_t)1ULL);
v___x_866_ = lean_usize_add(v_i_856_, v___x_865_);
v___x_867_ = lean_array_uset(v_bs_x27_862_, v_i_856_, v___y_864_);
v_i_856_ = v___x_866_;
v_bs_857_ = v___x_867_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0___boxed(lean_object* v_fvarId_879_, lean_object* v_sz_880_, lean_object* v_i_881_, lean_object* v_bs_882_){
_start:
{
size_t v_sz_boxed_883_; size_t v_i_boxed_884_; lean_object* v_res_885_; 
v_sz_boxed_883_ = lean_unbox_usize(v_sz_880_);
lean_dec(v_sz_880_);
v_i_boxed_884_ = lean_unbox_usize(v_i_881_);
lean_dec(v_i_881_);
v_res_885_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(v_fvarId_879_, v_sz_boxed_883_, v_i_boxed_884_, v_bs_882_);
lean_dec(v_fvarId_879_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___redArg(lean_object* v_fvarId_886_, lean_object* v_a_887_){
_start:
{
lean_object* v___x_889_; lean_object* v_givenNames_890_; lean_object* v_decls_891_; lean_object* v_valueMap_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_905_; 
v___x_889_ = lean_st_ref_take(v_a_887_);
v_givenNames_890_ = lean_ctor_get(v___x_889_, 0);
v_decls_891_ = lean_ctor_get(v___x_889_, 1);
v_valueMap_892_ = lean_ctor_get(v___x_889_, 2);
v_isSharedCheck_905_ = !lean_is_exclusive(v___x_889_);
if (v_isSharedCheck_905_ == 0)
{
v___x_894_ = v___x_889_;
v_isShared_895_ = v_isSharedCheck_905_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_valueMap_892_);
lean_inc(v_decls_891_);
lean_inc(v_givenNames_890_);
lean_dec(v___x_889_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_905_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v___x_896_; size_t v_sz_897_; size_t v___x_898_; lean_object* v___x_899_; lean_object* v___x_901_; 
v___x_896_ = lean_box(0);
v_sz_897_ = lean_array_size(v_decls_891_);
v___x_898_ = ((size_t)0ULL);
v___x_899_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(v_fvarId_886_, v_sz_897_, v___x_898_, v_decls_891_);
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 1, v___x_899_);
v___x_901_ = v___x_894_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_givenNames_890_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v___x_899_);
lean_ctor_set(v_reuseFailAlloc_904_, 2, v_valueMap_892_);
v___x_901_ = v_reuseFailAlloc_904_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_902_ = lean_st_ref_put(v_a_887_, v___x_901_);
v___x_903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_903_, 0, v___x_896_);
return v___x_903_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___redArg___boxed(lean_object* v_fvarId_906_, lean_object* v_a_907_, lean_object* v_a_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_fvarId_906_, v_a_907_);
lean_dec(v_a_907_);
lean_dec(v_fvarId_906_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet(lean_object* v_fvarId_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_fvarId_910_, v_a_913_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___boxed(lean_object* v_fvarId_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_){
_start:
{
lean_object* v_res_929_; 
v_res_929_ = l_Lean_Meta_ExtractLets_ensureIsLet(v_fvarId_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_);
lean_dec(v_a_927_);
lean_dec_ref(v_a_926_);
lean_dec(v_a_925_);
lean_dec_ref(v_a_924_);
lean_dec(v_a_923_);
lean_dec(v_a_922_);
lean_dec_ref(v_a_921_);
lean_dec(v_fvarId_920_);
return v_res_929_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(size_t v_sz_930_, size_t v_i_931_, lean_object* v_bs_932_){
_start:
{
uint8_t v___x_933_; 
v___x_933_ = lean_usize_dec_lt(v_i_931_, v_sz_930_);
if (v___x_933_ == 0)
{
return v_bs_932_;
}
else
{
lean_object* v_v_934_; lean_object* v_decl_935_; lean_object* v___x_936_; lean_object* v_bs_x27_937_; size_t v___x_938_; size_t v___x_939_; lean_object* v___x_940_; 
v_v_934_ = lean_array_uget_borrowed(v_bs_932_, v_i_931_);
v_decl_935_ = lean_ctor_get(v_v_934_, 0);
lean_inc_ref(v_decl_935_);
v___x_936_ = lean_unsigned_to_nat(0u);
v_bs_x27_937_ = lean_array_uset(v_bs_932_, v_i_931_, v___x_936_);
v___x_938_ = ((size_t)1ULL);
v___x_939_ = lean_usize_add(v_i_931_, v___x_938_);
v___x_940_ = lean_array_uset(v_bs_x27_937_, v_i_931_, v_decl_935_);
v_i_931_ = v___x_939_;
v_bs_932_ = v___x_940_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1___boxed(lean_object* v_sz_942_, lean_object* v_i_943_, lean_object* v_bs_944_){
_start:
{
size_t v_sz_boxed_945_; size_t v_i_boxed_946_; lean_object* v_res_947_; 
v_sz_boxed_945_ = lean_unbox_usize(v_sz_942_);
lean_dec(v_sz_942_);
v_i_boxed_946_ = lean_unbox_usize(v_i_943_);
lean_dec(v_i_943_);
v_res_947_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_boxed_945_, v_i_boxed_946_, v_bs_944_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0(lean_object* v_x_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_){
_start:
{
lean_object* v___x_957_; 
lean_inc(v___y_951_);
lean_inc(v___y_950_);
lean_inc_ref(v___y_949_);
v___x_957_ = lean_apply_8(v_x_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, lean_box(0));
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0___boxed(lean_object* v_x_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_){
_start:
{
lean_object* v_res_967_; 
v_res_967_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0(v_x_958_, v___y_959_, v___y_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_);
lean_dec(v___y_961_);
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
return v_res_967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(lean_object* v_decls_968_, lean_object* v_x_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
lean_object* v___f_978_; lean_object* v___x_979_; 
lean_inc(v___y_972_);
lean_inc(v___y_971_);
lean_inc_ref(v___y_970_);
v___f_978_ = lean_alloc_closure((void*)(l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0___boxed), 9, 4);
lean_closure_set(v___f_978_, 0, v_x_969_);
lean_closure_set(v___f_978_, 1, v___y_970_);
lean_closure_set(v___f_978_, 2, v___y_971_);
lean_closure_set(v___f_978_, 3, v___y_972_);
v___x_979_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_968_, v___f_978_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
if (lean_obj_tag(v___x_979_) == 0)
{
return v___x_979_;
}
else
{
lean_object* v_a_980_; lean_object* v___x_982_; uint8_t v_isShared_983_; uint8_t v_isSharedCheck_987_; 
v_a_980_ = lean_ctor_get(v___x_979_, 0);
v_isSharedCheck_987_ = !lean_is_exclusive(v___x_979_);
if (v_isSharedCheck_987_ == 0)
{
v___x_982_ = v___x_979_;
v_isShared_983_ = v_isSharedCheck_987_;
goto v_resetjp_981_;
}
else
{
lean_inc(v_a_980_);
lean_dec(v___x_979_);
v___x_982_ = lean_box(0);
v_isShared_983_ = v_isSharedCheck_987_;
goto v_resetjp_981_;
}
v_resetjp_981_:
{
lean_object* v___x_985_; 
if (v_isShared_983_ == 0)
{
v___x_985_ = v___x_982_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v_a_980_);
v___x_985_ = v_reuseFailAlloc_986_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
return v___x_985_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___boxed(lean_object* v_decls_988_, lean_object* v_x_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_){
_start:
{
lean_object* v_res_998_; 
v_res_998_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v_decls_988_, v_x_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
lean_dec(v___y_994_);
lean_dec_ref(v___y_993_);
lean_dec(v___y_992_);
lean_dec(v___y_991_);
lean_dec_ref(v___y_990_);
return v_res_998_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(lean_object* v___x_999_, lean_object* v_as_1000_, size_t v_i_1001_, size_t v_stop_1002_, lean_object* v_b_1003_){
_start:
{
lean_object* v___y_1005_; uint8_t v___x_1009_; 
v___x_1009_ = lean_usize_dec_eq(v_i_1001_, v_stop_1002_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; lean_object* v_decl_1011_; lean_object* v___x_1012_; uint8_t v___x_1013_; 
v___x_1010_ = lean_array_uget_borrowed(v_as_1000_, v_i_1001_);
v_decl_1011_ = lean_ctor_get(v___x_1010_, 0);
v___x_1012_ = l_Lean_LocalDecl_fvarId(v_decl_1011_);
v___x_1013_ = l_Lean_LocalContext_contains(v___x_999_, v___x_1012_);
lean_dec(v___x_1012_);
if (v___x_1013_ == 0)
{
lean_object* v___x_1014_; 
lean_inc(v___x_1010_);
v___x_1014_ = lean_array_push(v_b_1003_, v___x_1010_);
v___y_1005_ = v___x_1014_;
goto v___jp_1004_;
}
else
{
v___y_1005_ = v_b_1003_;
goto v___jp_1004_;
}
}
else
{
return v_b_1003_;
}
v___jp_1004_:
{
size_t v___x_1006_; size_t v___x_1007_; 
v___x_1006_ = ((size_t)1ULL);
v___x_1007_ = lean_usize_add(v_i_1001_, v___x_1006_);
v_i_1001_ = v___x_1007_;
v_b_1003_ = v___y_1005_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3___boxed(lean_object* v___x_1015_, lean_object* v_as_1016_, lean_object* v_i_1017_, lean_object* v_stop_1018_, lean_object* v_b_1019_){
_start:
{
size_t v_i_boxed_1020_; size_t v_stop_boxed_1021_; lean_object* v_res_1022_; 
v_i_boxed_1020_ = lean_unbox_usize(v_i_1017_);
lean_dec(v_i_1017_);
v_stop_boxed_1021_ = lean_unbox_usize(v_stop_1018_);
lean_dec(v_stop_1018_);
v_res_1022_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(v___x_1015_, v_as_1016_, v_i_boxed_1020_, v_stop_boxed_1021_, v_b_1019_);
lean_dec_ref(v_as_1016_);
lean_dec_ref(v___x_1015_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(lean_object* v_decls_1023_, lean_object* v_k_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
lean_object* v___y_1034_; lean_object* v_lctx_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; uint8_t v___x_1044_; 
v_lctx_1040_ = lean_ctor_get(v___y_1028_, 2);
v___x_1041_ = lean_unsigned_to_nat(0u);
v___x_1042_ = lean_array_get_size(v_decls_1023_);
v___x_1043_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_1044_ = lean_nat_dec_lt(v___x_1041_, v___x_1042_);
if (v___x_1044_ == 0)
{
v___y_1034_ = v___x_1043_;
goto v___jp_1033_;
}
else
{
size_t v___x_1045_; size_t v___x_1046_; lean_object* v___x_1047_; 
v___x_1045_ = ((size_t)0ULL);
v___x_1046_ = lean_usize_of_nat(v___x_1042_);
v___x_1047_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(v_lctx_1040_, v_decls_1023_, v___x_1045_, v___x_1046_, v___x_1043_);
v___y_1034_ = v___x_1047_;
goto v___jp_1033_;
}
v___jp_1033_:
{
size_t v_sz_1035_; size_t v___x_1036_; lean_object* v_decls_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; 
v_sz_1035_ = lean_array_size(v___y_1034_);
v___x_1036_ = ((size_t)0ULL);
v_decls_1037_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_1035_, v___x_1036_, v___y_1034_);
v___x_1038_ = lean_array_to_list(v_decls_1037_);
v___x_1039_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v___x_1038_, v_k_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_);
return v___x_1039_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg___boxed(lean_object* v_decls_1048_, lean_object* v_k_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v_decls_1048_, v_k_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v___y_1052_);
lean_dec(v___y_1051_);
lean_dec_ref(v___y_1050_);
lean_dec_ref(v_decls_1048_);
return v_res_1058_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(lean_object* v_fvarId_1059_, lean_object* v_as_1060_, lean_object* v_j_1061_){
_start:
{
lean_object* v___x_1062_; uint8_t v___x_1063_; 
v___x_1062_ = lean_array_get_size(v_as_1060_);
v___x_1063_ = lean_nat_dec_lt(v_j_1061_, v___x_1062_);
if (v___x_1063_ == 0)
{
lean_object* v___x_1064_; 
lean_dec(v_j_1061_);
v___x_1064_ = lean_box(0);
return v___x_1064_;
}
else
{
lean_object* v___x_1065_; lean_object* v_decl_1066_; lean_object* v___x_1067_; uint8_t v___x_1068_; 
v___x_1065_ = lean_array_fget_borrowed(v_as_1060_, v_j_1061_);
v_decl_1066_ = lean_ctor_get(v___x_1065_, 0);
v___x_1067_ = l_Lean_LocalDecl_fvarId(v_decl_1066_);
v___x_1068_ = l_Lean_instBEqFVarId_beq(v___x_1067_, v_fvarId_1059_);
lean_dec(v___x_1067_);
if (v___x_1068_ == 0)
{
lean_object* v___x_1069_; lean_object* v___x_1070_; 
v___x_1069_ = lean_unsigned_to_nat(1u);
v___x_1070_ = lean_nat_add(v_j_1061_, v___x_1069_);
lean_dec(v_j_1061_);
v_j_1061_ = v___x_1070_;
goto _start;
}
else
{
lean_object* v___x_1072_; 
v___x_1072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1072_, 0, v_j_1061_);
return v___x_1072_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0___boxed(lean_object* v_fvarId_1073_, lean_object* v_as_1074_, lean_object* v_j_1075_){
_start:
{
lean_object* v_res_1076_; 
v_res_1076_ = l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(v_fvarId_1073_, v_as_1074_, v_j_1075_);
lean_dec_ref(v_as_1074_);
lean_dec(v_fvarId_1073_);
return v_res_1076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___redArg(lean_object* v_fvarId_1077_, lean_object* v_k_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_){
_start:
{
lean_object* v___x_1087_; lean_object* v_lctx_1088_; uint8_t v___x_1089_; 
v___x_1087_ = lean_st_ref_get(v_a_1081_);
v_lctx_1088_ = lean_ctor_get(v_a_1082_, 2);
v___x_1089_ = l_Lean_LocalContext_contains(v_lctx_1088_, v_fvarId_1077_);
if (v___x_1089_ == 0)
{
lean_object* v_decls_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
v_decls_1090_ = lean_ctor_get(v___x_1087_, 1);
lean_inc_ref(v_decls_1090_);
lean_dec(v___x_1087_);
v___x_1091_ = lean_unsigned_to_nat(0u);
v___x_1092_ = l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(v_fvarId_1077_, v_decls_1090_, v___x_1091_);
if (lean_obj_tag(v___x_1092_) == 0)
{
lean_object* v___x_1093_; 
lean_dec_ref(v_decls_1090_);
lean_inc(v_a_1085_);
lean_inc_ref(v_a_1084_);
lean_inc(v_a_1083_);
lean_inc_ref(v_a_1082_);
lean_inc(v_a_1081_);
lean_inc(v_a_1080_);
lean_inc_ref(v_a_1079_);
v___x_1093_ = lean_apply_8(v_k_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, lean_box(0));
return v___x_1093_;
}
else
{
lean_object* v_val_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; 
v_val_1094_ = lean_ctor_get(v___x_1092_, 0);
lean_inc(v_val_1094_);
lean_dec_ref_known(v___x_1092_, 1);
v___x_1095_ = lean_unsigned_to_nat(1u);
v___x_1096_ = lean_nat_add(v_val_1094_, v___x_1095_);
lean_dec(v_val_1094_);
v___x_1097_ = l_Array_toSubarray___redArg(v_decls_1090_, v___x_1091_, v___x_1096_);
v___x_1098_ = l_Subarray_copy___redArg(v___x_1097_);
v___x_1099_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v___x_1098_, v_k_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_);
lean_dec_ref(v___x_1098_);
return v___x_1099_;
}
}
else
{
lean_object* v___x_1100_; 
lean_dec(v___x_1087_);
lean_inc(v_a_1085_);
lean_inc_ref(v_a_1084_);
lean_inc(v_a_1083_);
lean_inc_ref(v_a_1082_);
lean_inc(v_a_1081_);
lean_inc(v_a_1080_);
lean_inc_ref(v_a_1079_);
v___x_1100_ = lean_apply_8(v_k_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, lean_box(0));
return v___x_1100_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___redArg___boxed(lean_object* v_fvarId_1101_, lean_object* v_k_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_){
_start:
{
lean_object* v_res_1111_; 
v_res_1111_ = l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v_fvarId_1101_, v_k_1102_, v_a_1103_, v_a_1104_, v_a_1105_, v_a_1106_, v_a_1107_, v_a_1108_, v_a_1109_);
lean_dec(v_a_1109_);
lean_dec_ref(v_a_1108_);
lean_dec(v_a_1107_);
lean_dec_ref(v_a_1106_);
lean_dec(v_a_1105_);
lean_dec(v_a_1104_);
lean_dec_ref(v_a_1103_);
lean_dec(v_fvarId_1101_);
return v_res_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext(lean_object* v_00_u03b1_1112_, lean_object* v_fvarId_1113_, lean_object* v_k_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_){
_start:
{
lean_object* v___x_1123_; 
v___x_1123_ = l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v_fvarId_1113_, v_k_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
return v___x_1123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___boxed(lean_object* v_00_u03b1_1124_, lean_object* v_fvarId_1125_, lean_object* v_k_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_Lean_Meta_ExtractLets_withDeclInContext(v_00_u03b1_1124_, v_fvarId_1125_, v_k_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_);
lean_dec(v_a_1133_);
lean_dec_ref(v_a_1132_);
lean_dec(v_a_1131_);
lean_dec_ref(v_a_1130_);
lean_dec(v_a_1129_);
lean_dec(v_a_1128_);
lean_dec_ref(v_a_1127_);
lean_dec(v_fvarId_1125_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2(lean_object* v_00_u03b1_1136_, lean_object* v_decls_1137_, lean_object* v_x_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_){
_start:
{
lean_object* v___x_1147_; 
v___x_1147_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v_decls_1137_, v_x_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1148_, lean_object* v_decls_1149_, lean_object* v_x_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_){
_start:
{
lean_object* v_res_1159_; 
v_res_1159_ = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2(v_00_u03b1_1148_, v_decls_1149_, v_x_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_);
lean_dec(v___y_1157_);
lean_dec_ref(v___y_1156_);
lean_dec(v___y_1155_);
lean_dec_ref(v___y_1154_);
lean_dec(v___y_1153_);
lean_dec(v___y_1152_);
lean_dec_ref(v___y_1151_);
return v_res_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1(lean_object* v_00_u03b1_1160_, lean_object* v_decls_1161_, lean_object* v_k_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_){
_start:
{
lean_object* v___x_1171_; 
v___x_1171_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v_decls_1161_, v_k_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_);
return v___x_1171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___boxed(lean_object* v_00_u03b1_1172_, lean_object* v_decls_1173_, lean_object* v_k_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
lean_object* v_res_1183_; 
v_res_1183_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1(v_00_u03b1_1172_, v_decls_1173_, v_k_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v___y_1179_);
lean_dec_ref(v___y_1178_);
lean_dec(v___y_1177_);
lean_dec(v___y_1176_);
lean_dec_ref(v___y_1175_);
lean_dec_ref(v_decls_1173_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(lean_object* v_e_1184_, lean_object* v___y_1185_){
_start:
{
uint8_t v___x_1187_; 
v___x_1187_ = l_Lean_Expr_hasMVar(v_e_1184_);
if (v___x_1187_ == 0)
{
lean_object* v___x_1188_; 
v___x_1188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1188_, 0, v_e_1184_);
return v___x_1188_;
}
else
{
lean_object* v___x_1189_; lean_object* v_mctx_1190_; lean_object* v___x_1191_; lean_object* v_fst_1192_; lean_object* v_snd_1193_; lean_object* v___x_1194_; lean_object* v_cache_1195_; lean_object* v_zetaDeltaFVarIds_1196_; lean_object* v_postponed_1197_; lean_object* v_diag_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1207_; 
v___x_1189_ = lean_st_ref_get(v___y_1185_);
v_mctx_1190_ = lean_ctor_get(v___x_1189_, 0);
lean_inc_ref(v_mctx_1190_);
lean_dec(v___x_1189_);
v___x_1191_ = l_Lean_instantiateMVarsCore(v_mctx_1190_, v_e_1184_);
v_fst_1192_ = lean_ctor_get(v___x_1191_, 0);
lean_inc(v_fst_1192_);
v_snd_1193_ = lean_ctor_get(v___x_1191_, 1);
lean_inc(v_snd_1193_);
lean_dec_ref(v___x_1191_);
v___x_1194_ = lean_st_ref_take(v___y_1185_);
v_cache_1195_ = lean_ctor_get(v___x_1194_, 1);
v_zetaDeltaFVarIds_1196_ = lean_ctor_get(v___x_1194_, 2);
v_postponed_1197_ = lean_ctor_get(v___x_1194_, 3);
v_diag_1198_ = lean_ctor_get(v___x_1194_, 4);
v_isSharedCheck_1207_ = !lean_is_exclusive(v___x_1194_);
if (v_isSharedCheck_1207_ == 0)
{
lean_object* v_unused_1208_; 
v_unused_1208_ = lean_ctor_get(v___x_1194_, 0);
lean_dec(v_unused_1208_);
v___x_1200_ = v___x_1194_;
v_isShared_1201_ = v_isSharedCheck_1207_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_diag_1198_);
lean_inc(v_postponed_1197_);
lean_inc(v_zetaDeltaFVarIds_1196_);
lean_inc(v_cache_1195_);
lean_dec(v___x_1194_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1207_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v___x_1203_; 
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 0, v_snd_1193_);
v___x_1203_ = v___x_1200_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_snd_1193_);
lean_ctor_set(v_reuseFailAlloc_1206_, 1, v_cache_1195_);
lean_ctor_set(v_reuseFailAlloc_1206_, 2, v_zetaDeltaFVarIds_1196_);
lean_ctor_set(v_reuseFailAlloc_1206_, 3, v_postponed_1197_);
lean_ctor_set(v_reuseFailAlloc_1206_, 4, v_diag_1198_);
v___x_1203_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___x_1204_ = lean_st_ref_put(v___y_1185_, v___x_1203_);
v___x_1205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1205_, 0, v_fst_1192_);
return v___x_1205_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg___boxed(lean_object* v_e_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
lean_object* v_res_1212_; 
v_res_1212_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_1209_, v___y_1210_);
lean_dec(v___y_1210_);
return v_res_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0(lean_object* v_e_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v___x_1222_; 
v___x_1222_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_1213_, v___y_1218_);
return v___x_1222_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___boxed(lean_object* v_e_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_){
_start:
{
lean_object* v_res_1232_; 
v_res_1232_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0(v_e_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_);
lean_dec(v___y_1230_);
lean_dec_ref(v___y_1229_);
lean_dec(v___y_1228_);
lean_dec_ref(v___y_1227_);
lean_dec(v___y_1226_);
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(lean_object* v_as_1233_, size_t v_i_1234_, size_t v_stop_1235_, lean_object* v_b_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_){
_start:
{
lean_object* v_a_1246_; uint8_t v___x_1252_; 
v___x_1252_ = lean_usize_dec_eq(v_i_1234_, v_stop_1235_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1253_; 
v___x_1253_ = lean_array_uget_borrowed(v_as_1233_, v_i_1234_);
if (lean_obj_tag(v___x_1253_) == 0)
{
lean_object* v___x_1254_; 
v___x_1254_ = lean_box(0);
v_a_1246_ = v___x_1254_;
goto v___jp_1245_;
}
else
{
lean_object* v_val_1255_; uint8_t v___x_1256_; 
v_val_1255_ = lean_ctor_get(v___x_1253_, 0);
v___x_1256_ = l_Lean_LocalDecl_isLet(v_val_1255_, v___x_1252_);
if (v___x_1256_ == 0)
{
goto v___jp_1250_;
}
else
{
uint8_t v___x_1257_; 
v___x_1257_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1255_);
if (v___x_1257_ == 0)
{
lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1258_ = l_Lean_LocalDecl_value(v_val_1255_, v___x_1252_);
v___x_1259_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v___x_1258_, v___y_1241_);
if (lean_obj_tag(v___x_1259_) == 0)
{
lean_object* v_a_1260_; lean_object* v___x_1261_; lean_object* v_givenNames_1262_; lean_object* v_decls_1263_; lean_object* v_valueMap_1264_; lean_object* v___x_1266_; uint8_t v_isShared_1267_; uint8_t v_isSharedCheck_1275_; 
v_a_1260_ = lean_ctor_get(v___x_1259_, 0);
lean_inc(v_a_1260_);
lean_dec_ref_known(v___x_1259_, 1);
v___x_1261_ = lean_st_ref_take(v___y_1239_);
v_givenNames_1262_ = lean_ctor_get(v___x_1261_, 0);
v_decls_1263_ = lean_ctor_get(v___x_1261_, 1);
v_valueMap_1264_ = lean_ctor_get(v___x_1261_, 2);
v_isSharedCheck_1275_ = !lean_is_exclusive(v___x_1261_);
if (v_isSharedCheck_1275_ == 0)
{
v___x_1266_ = v___x_1261_;
v_isShared_1267_ = v_isSharedCheck_1275_;
goto v_resetjp_1265_;
}
else
{
lean_inc(v_valueMap_1264_);
lean_inc(v_decls_1263_);
lean_inc(v_givenNames_1262_);
lean_dec(v___x_1261_);
v___x_1266_ = lean_box(0);
v_isShared_1267_ = v_isSharedCheck_1275_;
goto v_resetjp_1265_;
}
v_resetjp_1265_:
{
lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1272_; 
v___x_1268_ = lean_box(0);
v___x_1269_ = l_Lean_LocalDecl_fvarId(v_val_1255_);
v___x_1270_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_1264_, v_a_1260_, v___x_1269_);
if (v_isShared_1267_ == 0)
{
lean_ctor_set(v___x_1266_, 2, v___x_1270_);
v___x_1272_ = v___x_1266_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v_givenNames_1262_);
lean_ctor_set(v_reuseFailAlloc_1274_, 1, v_decls_1263_);
lean_ctor_set(v_reuseFailAlloc_1274_, 2, v___x_1270_);
v___x_1272_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
lean_object* v___x_1273_; 
v___x_1273_ = lean_st_ref_put(v___y_1239_, v___x_1272_);
v_a_1246_ = v___x_1268_;
goto v___jp_1245_;
}
}
}
else
{
lean_object* v_a_1276_; lean_object* v___x_1278_; uint8_t v_isShared_1279_; uint8_t v_isSharedCheck_1283_; 
v_a_1276_ = lean_ctor_get(v___x_1259_, 0);
v_isSharedCheck_1283_ = !lean_is_exclusive(v___x_1259_);
if (v_isSharedCheck_1283_ == 0)
{
v___x_1278_ = v___x_1259_;
v_isShared_1279_ = v_isSharedCheck_1283_;
goto v_resetjp_1277_;
}
else
{
lean_inc(v_a_1276_);
lean_dec(v___x_1259_);
v___x_1278_ = lean_box(0);
v_isShared_1279_ = v_isSharedCheck_1283_;
goto v_resetjp_1277_;
}
v_resetjp_1277_:
{
lean_object* v___x_1281_; 
if (v_isShared_1279_ == 0)
{
v___x_1281_ = v___x_1278_;
goto v_reusejp_1280_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v_a_1276_);
v___x_1281_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1280_;
}
v_reusejp_1280_:
{
return v___x_1281_;
}
}
}
}
else
{
goto v___jp_1250_;
}
}
}
}
else
{
lean_object* v___x_1284_; 
v___x_1284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1284_, 0, v_b_1236_);
return v___x_1284_;
}
v___jp_1245_:
{
size_t v___x_1247_; size_t v___x_1248_; 
v___x_1247_ = ((size_t)1ULL);
v___x_1248_ = lean_usize_add(v_i_1234_, v___x_1247_);
v_i_1234_ = v___x_1248_;
v_b_1236_ = v_a_1246_;
goto _start;
}
v___jp_1250_:
{
lean_object* v___x_1251_; 
v___x_1251_ = lean_box(0);
v_a_1246_ = v___x_1251_;
goto v___jp_1245_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6___boxed(lean_object* v_as_1285_, lean_object* v_i_1286_, lean_object* v_stop_1287_, lean_object* v_b_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_){
_start:
{
size_t v_i_boxed_1297_; size_t v_stop_boxed_1298_; lean_object* v_res_1299_; 
v_i_boxed_1297_ = lean_unbox_usize(v_i_1286_);
lean_dec(v_i_1286_);
v_stop_boxed_1298_ = lean_unbox_usize(v_stop_1287_);
lean_dec(v_stop_1287_);
v_res_1299_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(v_as_1285_, v_i_boxed_1297_, v_stop_boxed_1298_, v_b_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_);
lean_dec(v___y_1295_);
lean_dec_ref(v___y_1294_);
lean_dec(v___y_1293_);
lean_dec_ref(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec(v___y_1290_);
lean_dec_ref(v___y_1289_);
lean_dec_ref(v_as_1285_);
return v_res_1299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(lean_object* v_as_1300_, size_t v_i_1301_, size_t v_stop_1302_, lean_object* v_b_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_){
_start:
{
lean_object* v_a_1313_; uint8_t v___x_1319_; 
v___x_1319_ = lean_usize_dec_eq(v_i_1301_, v_stop_1302_);
if (v___x_1319_ == 0)
{
lean_object* v___x_1320_; 
v___x_1320_ = lean_array_uget_borrowed(v_as_1300_, v_i_1301_);
if (lean_obj_tag(v___x_1320_) == 0)
{
lean_object* v___x_1321_; 
v___x_1321_ = lean_box(0);
v_a_1313_ = v___x_1321_;
goto v___jp_1312_;
}
else
{
lean_object* v_val_1322_; uint8_t v___x_1323_; 
v_val_1322_ = lean_ctor_get(v___x_1320_, 0);
v___x_1323_ = l_Lean_LocalDecl_isLet(v_val_1322_, v___x_1319_);
if (v___x_1323_ == 0)
{
goto v___jp_1317_;
}
else
{
uint8_t v___x_1324_; 
v___x_1324_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1322_);
if (v___x_1324_ == 0)
{
lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1325_ = l_Lean_LocalDecl_value(v_val_1322_, v___x_1319_);
v___x_1326_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v___x_1325_, v___y_1308_);
if (lean_obj_tag(v___x_1326_) == 0)
{
lean_object* v_a_1327_; lean_object* v___x_1328_; lean_object* v_givenNames_1329_; lean_object* v_decls_1330_; lean_object* v_valueMap_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1342_; 
v_a_1327_ = lean_ctor_get(v___x_1326_, 0);
lean_inc(v_a_1327_);
lean_dec_ref_known(v___x_1326_, 1);
v___x_1328_ = lean_st_ref_take(v___y_1306_);
v_givenNames_1329_ = lean_ctor_get(v___x_1328_, 0);
v_decls_1330_ = lean_ctor_get(v___x_1328_, 1);
v_valueMap_1331_ = lean_ctor_get(v___x_1328_, 2);
v_isSharedCheck_1342_ = !lean_is_exclusive(v___x_1328_);
if (v_isSharedCheck_1342_ == 0)
{
v___x_1333_ = v___x_1328_;
v_isShared_1334_ = v_isSharedCheck_1342_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_valueMap_1331_);
lean_inc(v_decls_1330_);
lean_inc(v_givenNames_1329_);
lean_dec(v___x_1328_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1342_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1339_; 
v___x_1335_ = lean_box(0);
v___x_1336_ = l_Lean_LocalDecl_fvarId(v_val_1322_);
v___x_1337_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_1331_, v_a_1327_, v___x_1336_);
if (v_isShared_1334_ == 0)
{
lean_ctor_set(v___x_1333_, 2, v___x_1337_);
v___x_1339_ = v___x_1333_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v_givenNames_1329_);
lean_ctor_set(v_reuseFailAlloc_1341_, 1, v_decls_1330_);
lean_ctor_set(v_reuseFailAlloc_1341_, 2, v___x_1337_);
v___x_1339_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
lean_object* v___x_1340_; 
v___x_1340_ = lean_st_ref_put(v___y_1306_, v___x_1339_);
v_a_1313_ = v___x_1335_;
goto v___jp_1312_;
}
}
}
else
{
lean_object* v_a_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1350_; 
v_a_1343_ = lean_ctor_get(v___x_1326_, 0);
v_isSharedCheck_1350_ = !lean_is_exclusive(v___x_1326_);
if (v_isSharedCheck_1350_ == 0)
{
v___x_1345_ = v___x_1326_;
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_a_1343_);
lean_dec(v___x_1326_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1348_; 
if (v_isShared_1346_ == 0)
{
v___x_1348_ = v___x_1345_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1349_; 
v_reuseFailAlloc_1349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1349_, 0, v_a_1343_);
v___x_1348_ = v_reuseFailAlloc_1349_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
return v___x_1348_;
}
}
}
}
else
{
goto v___jp_1317_;
}
}
}
}
else
{
lean_object* v___x_1351_; 
v___x_1351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1351_, 0, v_b_1303_);
return v___x_1351_;
}
v___jp_1312_:
{
size_t v___x_1314_; size_t v___x_1315_; lean_object* v___x_1316_; 
v___x_1314_ = ((size_t)1ULL);
v___x_1315_ = lean_usize_add(v_i_1301_, v___x_1314_);
v___x_1316_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(v_as_1300_, v___x_1315_, v_stop_1302_, v_a_1313_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_);
return v___x_1316_;
}
v___jp_1317_:
{
lean_object* v___x_1318_; 
v___x_1318_ = lean_box(0);
v_a_1313_ = v___x_1318_;
goto v___jp_1312_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3___boxed(lean_object* v_as_1352_, lean_object* v_i_1353_, lean_object* v_stop_1354_, lean_object* v_b_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_){
_start:
{
size_t v_i_boxed_1364_; size_t v_stop_boxed_1365_; lean_object* v_res_1366_; 
v_i_boxed_1364_ = lean_unbox_usize(v_i_1353_);
lean_dec(v_i_1353_);
v_stop_boxed_1365_ = lean_unbox_usize(v_stop_1354_);
lean_dec(v_stop_1354_);
v_res_1366_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_as_1352_, v_i_boxed_1364_, v_stop_boxed_1365_, v_b_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_);
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec(v___y_1358_);
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec_ref(v_as_1352_);
return v_res_1366_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(lean_object* v_x_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_){
_start:
{
if (lean_obj_tag(v_x_1367_) == 0)
{
lean_object* v_cs_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1390_; 
v_cs_1376_ = lean_ctor_get(v_x_1367_, 0);
v_isSharedCheck_1390_ = !lean_is_exclusive(v_x_1367_);
if (v_isSharedCheck_1390_ == 0)
{
v___x_1378_ = v_x_1367_;
v_isShared_1379_ = v_isSharedCheck_1390_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_cs_1376_);
lean_dec(v_x_1367_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1390_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; uint8_t v___x_1383_; 
v___x_1380_ = lean_unsigned_to_nat(0u);
v___x_1381_ = lean_array_get_size(v_cs_1376_);
v___x_1382_ = lean_box(0);
v___x_1383_ = lean_nat_dec_lt(v___x_1380_, v___x_1381_);
if (v___x_1383_ == 0)
{
lean_object* v___x_1385_; 
lean_dec_ref(v_cs_1376_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 0, v___x_1382_);
v___x_1385_ = v___x_1378_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1386_; 
v_reuseFailAlloc_1386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1386_, 0, v___x_1382_);
v___x_1385_ = v_reuseFailAlloc_1386_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
return v___x_1385_;
}
}
else
{
size_t v___x_1387_; size_t v___x_1388_; lean_object* v___x_1389_; 
lean_del_object(v___x_1378_);
v___x_1387_ = ((size_t)0ULL);
v___x_1388_ = lean_usize_of_nat(v___x_1381_);
v___x_1389_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_cs_1376_, v___x_1387_, v___x_1388_, v___x_1382_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
lean_dec_ref(v_cs_1376_);
return v___x_1389_;
}
}
}
else
{
lean_object* v_vs_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1405_; 
v_vs_1391_ = lean_ctor_get(v_x_1367_, 0);
v_isSharedCheck_1405_ = !lean_is_exclusive(v_x_1367_);
if (v_isSharedCheck_1405_ == 0)
{
v___x_1393_ = v_x_1367_;
v_isShared_1394_ = v_isSharedCheck_1405_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_vs_1391_);
lean_dec(v_x_1367_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1405_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; uint8_t v___x_1398_; 
v___x_1395_ = lean_unsigned_to_nat(0u);
v___x_1396_ = lean_array_get_size(v_vs_1391_);
v___x_1397_ = lean_box(0);
v___x_1398_ = lean_nat_dec_lt(v___x_1395_, v___x_1396_);
if (v___x_1398_ == 0)
{
lean_object* v___x_1400_; 
lean_dec_ref(v_vs_1391_);
if (v_isShared_1394_ == 0)
{
lean_ctor_set_tag(v___x_1393_, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1397_);
v___x_1400_ = v___x_1393_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v___x_1397_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
return v___x_1400_;
}
}
else
{
size_t v___x_1402_; size_t v___x_1403_; lean_object* v___x_1404_; 
lean_del_object(v___x_1393_);
v___x_1402_ = ((size_t)0ULL);
v___x_1403_ = lean_usize_of_nat(v___x_1396_);
v___x_1404_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_vs_1391_, v___x_1402_, v___x_1403_, v___x_1397_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
lean_dec_ref(v_vs_1391_);
return v___x_1404_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(lean_object* v_as_1406_, size_t v_i_1407_, size_t v_stop_1408_, lean_object* v_b_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_){
_start:
{
uint8_t v___x_1418_; 
v___x_1418_ = lean_usize_dec_eq(v_i_1407_, v_stop_1408_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; lean_object* v___x_1420_; 
v___x_1419_ = lean_array_uget_borrowed(v_as_1406_, v_i_1407_);
lean_inc(v___x_1419_);
v___x_1420_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v___x_1419_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
if (lean_obj_tag(v___x_1420_) == 0)
{
lean_object* v_a_1421_; size_t v___x_1422_; size_t v___x_1423_; 
v_a_1421_ = lean_ctor_get(v___x_1420_, 0);
lean_inc(v_a_1421_);
lean_dec_ref_known(v___x_1420_, 1);
v___x_1422_ = ((size_t)1ULL);
v___x_1423_ = lean_usize_add(v_i_1407_, v___x_1422_);
v_i_1407_ = v___x_1423_;
v_b_1409_ = v_a_1421_;
goto _start;
}
else
{
return v___x_1420_;
}
}
else
{
lean_object* v___x_1425_; 
v___x_1425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1425_, 0, v_b_1409_);
return v___x_1425_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_as_1426_, lean_object* v_i_1427_, lean_object* v_stop_1428_, lean_object* v_b_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_){
_start:
{
size_t v_i_boxed_1438_; size_t v_stop_boxed_1439_; lean_object* v_res_1440_; 
v_i_boxed_1438_ = lean_unbox_usize(v_i_1427_);
lean_dec(v_i_1427_);
v_stop_boxed_1439_ = lean_unbox_usize(v_stop_1428_);
lean_dec(v_stop_1428_);
v_res_1440_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_as_1426_, v_i_boxed_1438_, v_stop_boxed_1439_, v_b_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec_ref(v_as_1426_);
return v_res_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3___boxed(lean_object* v_x_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v_res_1450_; 
v_res_1450_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v_x_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_);
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
lean_dec(v___y_1444_);
lean_dec(v___y_1443_);
lean_dec_ref(v___y_1442_);
return v_res_1450_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(lean_object* v_t_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_){
_start:
{
lean_object* v_root_1460_; lean_object* v_tail_1461_; lean_object* v___x_1462_; 
v_root_1460_ = lean_ctor_get(v_t_1451_, 0);
lean_inc_ref(v_root_1460_);
v_tail_1461_ = lean_ctor_get(v_t_1451_, 1);
lean_inc_ref(v_tail_1461_);
lean_dec_ref(v_t_1451_);
v___x_1462_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v_root_1460_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_);
if (lean_obj_tag(v___x_1462_) == 0)
{
lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1476_; 
v_isSharedCheck_1476_ = !lean_is_exclusive(v___x_1462_);
if (v_isSharedCheck_1476_ == 0)
{
lean_object* v_unused_1477_; 
v_unused_1477_ = lean_ctor_get(v___x_1462_, 0);
lean_dec(v_unused_1477_);
v___x_1464_ = v___x_1462_;
v_isShared_1465_ = v_isSharedCheck_1476_;
goto v_resetjp_1463_;
}
else
{
lean_dec(v___x_1462_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1476_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; uint8_t v___x_1469_; 
v___x_1466_ = lean_unsigned_to_nat(0u);
v___x_1467_ = lean_array_get_size(v_tail_1461_);
v___x_1468_ = lean_box(0);
v___x_1469_ = lean_nat_dec_lt(v___x_1466_, v___x_1467_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1471_; 
lean_dec_ref(v_tail_1461_);
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 0, v___x_1468_);
v___x_1471_ = v___x_1464_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v___x_1468_);
v___x_1471_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
return v___x_1471_;
}
}
else
{
size_t v___x_1473_; size_t v___x_1474_; lean_object* v___x_1475_; 
lean_del_object(v___x_1464_);
v___x_1473_ = ((size_t)0ULL);
v___x_1474_ = lean_usize_of_nat(v___x_1467_);
v___x_1475_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1461_, v___x_1473_, v___x_1474_, v___x_1468_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_);
lean_dec_ref(v_tail_1461_);
return v___x_1475_;
}
}
}
else
{
lean_dec_ref(v_tail_1461_);
return v___x_1462_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4___boxed(lean_object* v_t_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_){
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(v_t_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_);
lean_dec(v___y_1485_);
lean_dec_ref(v___y_1484_);
lean_dec(v___y_1483_);
lean_dec_ref(v___y_1482_);
lean_dec(v___y_1481_);
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
return v_res_1487_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1488_; 
v___x_1488_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(lean_object* v_x_1489_, size_t v_x_1490_, size_t v_x_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
if (lean_obj_tag(v_x_1489_) == 0)
{
lean_object* v_cs_1500_; lean_object* v___x_1501_; size_t v___x_1502_; lean_object* v_j_1503_; lean_object* v___x_1504_; size_t v___x_1505_; size_t v___x_1506_; size_t v___x_1507_; size_t v___x_1508_; size_t v___x_1509_; size_t v___x_1510_; lean_object* v___x_1511_; 
v_cs_1500_ = lean_ctor_get(v_x_1489_, 0);
lean_inc_ref(v_cs_1500_);
lean_dec_ref_known(v_x_1489_, 1);
v___x_1501_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0);
v___x_1502_ = lean_usize_shift_right(v_x_1490_, v_x_1491_);
v_j_1503_ = lean_usize_to_nat(v___x_1502_);
v___x_1504_ = lean_array_get_borrowed(v___x_1501_, v_cs_1500_, v_j_1503_);
v___x_1505_ = ((size_t)1ULL);
v___x_1506_ = lean_usize_shift_left(v___x_1505_, v_x_1491_);
v___x_1507_ = lean_usize_sub(v___x_1506_, v___x_1505_);
v___x_1508_ = lean_usize_land(v_x_1490_, v___x_1507_);
v___x_1509_ = ((size_t)5ULL);
v___x_1510_ = lean_usize_sub(v_x_1491_, v___x_1509_);
lean_inc(v___x_1504_);
v___x_1511_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v___x_1504_, v___x_1508_, v___x_1510_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
if (lean_obj_tag(v___x_1511_) == 0)
{
lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1526_; 
v_isSharedCheck_1526_ = !lean_is_exclusive(v___x_1511_);
if (v_isSharedCheck_1526_ == 0)
{
lean_object* v_unused_1527_; 
v_unused_1527_ = lean_ctor_get(v___x_1511_, 0);
lean_dec(v_unused_1527_);
v___x_1513_ = v___x_1511_;
v_isShared_1514_ = v_isSharedCheck_1526_;
goto v_resetjp_1512_;
}
else
{
lean_dec(v___x_1511_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1526_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; uint8_t v___x_1519_; 
v___x_1515_ = lean_unsigned_to_nat(1u);
v___x_1516_ = lean_nat_add(v_j_1503_, v___x_1515_);
lean_dec(v_j_1503_);
v___x_1517_ = lean_array_get_size(v_cs_1500_);
v___x_1518_ = lean_box(0);
v___x_1519_ = lean_nat_dec_lt(v___x_1516_, v___x_1517_);
if (v___x_1519_ == 0)
{
lean_object* v___x_1521_; 
lean_dec(v___x_1516_);
lean_dec_ref(v_cs_1500_);
if (v_isShared_1514_ == 0)
{
lean_ctor_set(v___x_1513_, 0, v___x_1518_);
v___x_1521_ = v___x_1513_;
goto v_reusejp_1520_;
}
else
{
lean_object* v_reuseFailAlloc_1522_; 
v_reuseFailAlloc_1522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1522_, 0, v___x_1518_);
v___x_1521_ = v_reuseFailAlloc_1522_;
goto v_reusejp_1520_;
}
v_reusejp_1520_:
{
return v___x_1521_;
}
}
else
{
size_t v___x_1523_; size_t v___x_1524_; lean_object* v___x_1525_; 
lean_del_object(v___x_1513_);
v___x_1523_ = lean_usize_of_nat(v___x_1516_);
lean_dec(v___x_1516_);
v___x_1524_ = lean_usize_of_nat(v___x_1517_);
v___x_1525_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_cs_1500_, v___x_1523_, v___x_1524_, v___x_1518_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
lean_dec_ref(v_cs_1500_);
return v___x_1525_;
}
}
}
else
{
lean_dec(v_j_1503_);
lean_dec_ref(v_cs_1500_);
return v___x_1511_;
}
}
else
{
lean_object* v_vs_1528_; lean_object* v___x_1530_; uint8_t v_isShared_1531_; uint8_t v_isSharedCheck_1542_; 
v_vs_1528_ = lean_ctor_get(v_x_1489_, 0);
v_isSharedCheck_1542_ = !lean_is_exclusive(v_x_1489_);
if (v_isSharedCheck_1542_ == 0)
{
v___x_1530_ = v_x_1489_;
v_isShared_1531_ = v_isSharedCheck_1542_;
goto v_resetjp_1529_;
}
else
{
lean_inc(v_vs_1528_);
lean_dec(v_x_1489_);
v___x_1530_ = lean_box(0);
v_isShared_1531_ = v_isSharedCheck_1542_;
goto v_resetjp_1529_;
}
v_resetjp_1529_:
{
lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; uint8_t v___x_1535_; 
v___x_1532_ = lean_usize_to_nat(v_x_1490_);
v___x_1533_ = lean_array_get_size(v_vs_1528_);
v___x_1534_ = lean_box(0);
v___x_1535_ = lean_nat_dec_lt(v___x_1532_, v___x_1533_);
if (v___x_1535_ == 0)
{
lean_object* v___x_1537_; 
lean_dec(v___x_1532_);
lean_dec_ref(v_vs_1528_);
if (v_isShared_1531_ == 0)
{
lean_ctor_set_tag(v___x_1530_, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1534_);
v___x_1537_ = v___x_1530_;
goto v_reusejp_1536_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v___x_1534_);
v___x_1537_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1536_;
}
v_reusejp_1536_:
{
return v___x_1537_;
}
}
else
{
size_t v___x_1539_; size_t v___x_1540_; lean_object* v___x_1541_; 
lean_del_object(v___x_1530_);
v___x_1539_ = lean_usize_of_nat(v___x_1532_);
lean_dec(v___x_1532_);
v___x_1540_ = lean_usize_of_nat(v___x_1533_);
v___x_1541_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_vs_1528_, v___x_1539_, v___x_1540_, v___x_1534_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
lean_dec_ref(v_vs_1528_);
return v___x_1541_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___boxed(lean_object* v_x_1543_, lean_object* v_x_1544_, lean_object* v_x_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_){
_start:
{
size_t v_x_9267__boxed_1554_; size_t v_x_9268__boxed_1555_; lean_object* v_res_1556_; 
v_x_9267__boxed_1554_ = lean_unbox_usize(v_x_1544_);
lean_dec(v_x_1544_);
v_x_9268__boxed_1555_ = lean_unbox_usize(v_x_1545_);
lean_dec(v_x_1545_);
v_res_1556_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v_x_1543_, v_x_9267__boxed_1554_, v_x_9268__boxed_1555_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_, v___y_1552_);
lean_dec(v___y_1552_);
lean_dec_ref(v___y_1551_);
lean_dec(v___y_1550_);
lean_dec_ref(v___y_1549_);
lean_dec(v___y_1548_);
lean_dec(v___y_1547_);
lean_dec_ref(v___y_1546_);
return v_res_1556_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(lean_object* v_t_1557_, lean_object* v_start_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v___x_1567_; uint8_t v___x_1568_; 
v___x_1567_ = lean_unsigned_to_nat(0u);
v___x_1568_ = lean_nat_dec_eq(v_start_1558_, v___x_1567_);
if (v___x_1568_ == 0)
{
lean_object* v_root_1569_; lean_object* v_tail_1570_; size_t v_shift_1571_; lean_object* v_tailOff_1572_; uint8_t v___x_1573_; 
v_root_1569_ = lean_ctor_get(v_t_1557_, 0);
lean_inc_ref(v_root_1569_);
v_tail_1570_ = lean_ctor_get(v_t_1557_, 1);
lean_inc_ref(v_tail_1570_);
v_shift_1571_ = lean_ctor_get_usize(v_t_1557_, 4);
v_tailOff_1572_ = lean_ctor_get(v_t_1557_, 3);
lean_inc(v_tailOff_1572_);
lean_dec_ref(v_t_1557_);
v___x_1573_ = lean_nat_dec_le(v_tailOff_1572_, v_start_1558_);
if (v___x_1573_ == 0)
{
size_t v___x_1574_; lean_object* v___x_1575_; 
lean_dec(v_tailOff_1572_);
v___x_1574_ = lean_usize_of_nat(v_start_1558_);
v___x_1575_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v_root_1569_, v___x_1574_, v_shift_1571_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
if (lean_obj_tag(v___x_1575_) == 0)
{
lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1588_; 
v_isSharedCheck_1588_ = !lean_is_exclusive(v___x_1575_);
if (v_isSharedCheck_1588_ == 0)
{
lean_object* v_unused_1589_; 
v_unused_1589_ = lean_ctor_get(v___x_1575_, 0);
lean_dec(v_unused_1589_);
v___x_1577_ = v___x_1575_;
v_isShared_1578_ = v_isSharedCheck_1588_;
goto v_resetjp_1576_;
}
else
{
lean_dec(v___x_1575_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1588_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v___x_1579_; lean_object* v___x_1580_; uint8_t v___x_1581_; 
v___x_1579_ = lean_array_get_size(v_tail_1570_);
v___x_1580_ = lean_box(0);
v___x_1581_ = lean_nat_dec_lt(v___x_1567_, v___x_1579_);
if (v___x_1581_ == 0)
{
lean_object* v___x_1583_; 
lean_dec_ref(v_tail_1570_);
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 0, v___x_1580_);
v___x_1583_ = v___x_1577_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v___x_1580_);
v___x_1583_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
return v___x_1583_;
}
}
else
{
size_t v___x_1585_; size_t v___x_1586_; lean_object* v___x_1587_; 
lean_del_object(v___x_1577_);
v___x_1585_ = ((size_t)0ULL);
v___x_1586_ = lean_usize_of_nat(v___x_1579_);
v___x_1587_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1570_, v___x_1585_, v___x_1586_, v___x_1580_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
lean_dec_ref(v_tail_1570_);
return v___x_1587_;
}
}
}
else
{
lean_dec_ref(v_tail_1570_);
return v___x_1575_;
}
}
else
{
lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; uint8_t v___x_1593_; 
lean_dec_ref(v_root_1569_);
v___x_1590_ = lean_nat_sub(v_start_1558_, v_tailOff_1572_);
lean_dec(v_tailOff_1572_);
v___x_1591_ = lean_array_get_size(v_tail_1570_);
v___x_1592_ = lean_box(0);
v___x_1593_ = lean_nat_dec_lt(v___x_1590_, v___x_1591_);
if (v___x_1593_ == 0)
{
lean_object* v___x_1594_; 
lean_dec(v___x_1590_);
lean_dec_ref(v_tail_1570_);
v___x_1594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1592_);
return v___x_1594_;
}
else
{
size_t v___x_1595_; size_t v___x_1596_; lean_object* v___x_1597_; 
v___x_1595_ = lean_usize_of_nat(v___x_1590_);
lean_dec(v___x_1590_);
v___x_1596_ = lean_usize_of_nat(v___x_1591_);
v___x_1597_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1570_, v___x_1595_, v___x_1596_, v___x_1592_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
lean_dec_ref(v_tail_1570_);
return v___x_1597_;
}
}
}
else
{
lean_object* v___x_1598_; 
v___x_1598_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(v_t_1557_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
return v___x_1598_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1___boxed(lean_object* v_t_1599_, lean_object* v_start_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_){
_start:
{
lean_object* v_res_1609_; 
v_res_1609_ = l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(v_t_1599_, v_start_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v___y_1604_);
lean_dec(v___y_1603_);
lean_dec(v___y_1602_);
lean_dec_ref(v___y_1601_);
lean_dec(v_start_1600_);
return v_res_1609_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(lean_object* v_lctx_1610_, lean_object* v_start_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_){
_start:
{
lean_object* v_decls_1620_; lean_object* v___x_1621_; 
v_decls_1620_ = lean_ctor_get(v_lctx_1610_, 1);
lean_inc_ref(v_decls_1620_);
lean_dec_ref(v_lctx_1610_);
v___x_1621_ = l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(v_decls_1620_, v_start_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
return v___x_1621_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1___boxed(lean_object* v_lctx_1622_, lean_object* v_start_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_){
_start:
{
lean_object* v_res_1632_; 
v_res_1632_ = l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(v_lctx_1622_, v_start_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_, v___y_1628_, v___y_1629_, v___y_1630_);
lean_dec(v___y_1630_);
lean_dec_ref(v___y_1629_);
lean_dec(v___y_1628_);
lean_dec_ref(v___y_1627_);
lean_dec(v___y_1626_);
lean_dec(v___y_1625_);
lean_dec_ref(v___y_1624_);
lean_dec(v_start_1623_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_initializeValueMap(lean_object* v_a_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_){
_start:
{
lean_object* v_lctx_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; 
v_lctx_1641_ = lean_ctor_get(v_a_1636_, 2);
v___x_1642_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_lctx_1641_);
v___x_1643_ = l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(v_lctx_1641_, v___x_1642_, v_a_1633_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_);
return v___x_1643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_initializeValueMap___boxed(lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_){
_start:
{
lean_object* v_res_1652_; 
v_res_1652_ = l_Lean_Meta_ExtractLets_initializeValueMap(v_a_1644_, v_a_1645_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_);
lean_dec(v_a_1650_);
lean_dec_ref(v_a_1649_);
lean_dec(v_a_1648_);
lean_dec_ref(v_a_1647_);
lean_dec(v_a_1646_);
lean_dec(v_a_1645_);
lean_dec_ref(v_a_1644_);
return v_res_1652_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_containsLet(lean_object* v_e_1654_){
_start:
{
lean_object* v___f_1655_; lean_object* v___x_1656_; 
v___f_1655_ = ((lean_object*)(l_Lean_Meta_ExtractLets_containsLet___closed__0));
v___x_1656_ = lean_find_expr(v___f_1655_, v_e_1654_);
if (lean_obj_tag(v___x_1656_) == 0)
{
uint8_t v___x_1657_; 
v___x_1657_ = 0;
return v___x_1657_;
}
else
{
uint8_t v___x_1658_; 
lean_dec_ref_known(v___x_1656_, 1);
v___x_1658_ = 1;
return v___x_1658_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_containsLet___boxed(lean_object* v_e_1659_){
_start:
{
uint8_t v_res_1660_; lean_object* v_r_1661_; 
v_res_1660_ = l_Lean_Meta_ExtractLets_containsLet(v_e_1659_);
lean_dec_ref(v_e_1659_);
v_r_1661_ = lean_box(v_res_1660_);
return v_r_1661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0(lean_object* v_k_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v_b_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_){
_start:
{
lean_object* v___x_1672_; 
lean_inc(v___y_1670_);
lean_inc_ref(v___y_1669_);
lean_inc(v___y_1668_);
lean_inc_ref(v___y_1667_);
lean_inc(v___y_1665_);
lean_inc(v___y_1664_);
lean_inc_ref(v___y_1663_);
v___x_1672_ = lean_apply_9(v_k_1662_, v_b_1666_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, lean_box(0));
return v___x_1672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed(lean_object* v_k_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v_b_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_){
_start:
{
lean_object* v_res_1683_; 
v_res_1683_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0(v_k_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v_b_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
lean_dec(v___y_1676_);
lean_dec(v___y_1675_);
lean_dec_ref(v___y_1674_);
return v_res_1683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(lean_object* v_name_1684_, uint8_t v_bi_1685_, lean_object* v_type_1686_, lean_object* v_k_1687_, uint8_t v_kind_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_){
_start:
{
lean_object* v___f_1697_; lean_object* v___x_1698_; 
lean_inc(v___y_1691_);
lean_inc(v___y_1690_);
lean_inc_ref(v___y_1689_);
v___f_1697_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1697_, 0, v_k_1687_);
lean_closure_set(v___f_1697_, 1, v___y_1689_);
lean_closure_set(v___f_1697_, 2, v___y_1690_);
lean_closure_set(v___f_1697_, 3, v___y_1691_);
v___x_1698_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1684_, v_bi_1685_, v_type_1686_, v___f_1697_, v_kind_1688_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_);
if (lean_obj_tag(v___x_1698_) == 0)
{
return v___x_1698_;
}
else
{
lean_object* v_a_1699_; lean_object* v___x_1701_; uint8_t v_isShared_1702_; uint8_t v_isSharedCheck_1706_; 
v_a_1699_ = lean_ctor_get(v___x_1698_, 0);
v_isSharedCheck_1706_ = !lean_is_exclusive(v___x_1698_);
if (v_isSharedCheck_1706_ == 0)
{
v___x_1701_ = v___x_1698_;
v_isShared_1702_ = v_isSharedCheck_1706_;
goto v_resetjp_1700_;
}
else
{
lean_inc(v_a_1699_);
lean_dec(v___x_1698_);
v___x_1701_ = lean_box(0);
v_isShared_1702_ = v_isSharedCheck_1706_;
goto v_resetjp_1700_;
}
v_resetjp_1700_:
{
lean_object* v___x_1704_; 
if (v_isShared_1702_ == 0)
{
v___x_1704_ = v___x_1701_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1705_; 
v_reuseFailAlloc_1705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1705_, 0, v_a_1699_);
v___x_1704_ = v_reuseFailAlloc_1705_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
return v___x_1704_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___boxed(lean_object* v_name_1707_, lean_object* v_bi_1708_, lean_object* v_type_1709_, lean_object* v_k_1710_, lean_object* v_kind_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_){
_start:
{
uint8_t v_bi_boxed_1720_; uint8_t v_kind_boxed_1721_; lean_object* v_res_1722_; 
v_bi_boxed_1720_ = lean_unbox(v_bi_1708_);
v_kind_boxed_1721_ = lean_unbox(v_kind_1711_);
v_res_1722_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_name_1707_, v_bi_boxed_1720_, v_type_1709_, v_k_1710_, v_kind_boxed_1721_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_);
lean_dec(v___y_1718_);
lean_dec_ref(v___y_1717_);
lean_dec(v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec(v___y_1714_);
lean_dec(v___y_1713_);
lean_dec_ref(v___y_1712_);
return v_res_1722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0(lean_object* v_00_u03b1_1723_, lean_object* v_name_1724_, uint8_t v_bi_1725_, lean_object* v_type_1726_, lean_object* v_k_1727_, uint8_t v_kind_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_){
_start:
{
lean_object* v___x_1737_; 
v___x_1737_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_name_1724_, v_bi_1725_, v_type_1726_, v_k_1727_, v_kind_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
return v___x_1737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___boxed(lean_object* v_00_u03b1_1738_, lean_object* v_name_1739_, lean_object* v_bi_1740_, lean_object* v_type_1741_, lean_object* v_k_1742_, lean_object* v_kind_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_){
_start:
{
uint8_t v_bi_boxed_1752_; uint8_t v_kind_boxed_1753_; lean_object* v_res_1754_; 
v_bi_boxed_1752_ = lean_unbox(v_bi_1740_);
v_kind_boxed_1753_ = lean_unbox(v_kind_1743_);
v_res_1754_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0(v_00_u03b1_1738_, v_name_1739_, v_bi_boxed_1752_, v_type_1741_, v_k_1742_, v_kind_boxed_1753_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
lean_dec(v___y_1750_);
lean_dec_ref(v___y_1749_);
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec(v___y_1745_);
lean_dec_ref(v___y_1744_);
return v_res_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__4(uint8_t v_types_1755_, lean_object* v_e_1756_, lean_object* v___f_1757_, lean_object* v_____r_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_){
_start:
{
if (v_types_1755_ == 0)
{
lean_object* v___x_1767_; 
lean_inc_ref(v_e_1756_);
v___x_1767_ = l_Lean_Meta_isType(v_e_1756_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
if (lean_obj_tag(v___x_1767_) == 0)
{
lean_object* v_a_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1778_; 
v_a_1768_ = lean_ctor_get(v___x_1767_, 0);
v_isSharedCheck_1778_ = !lean_is_exclusive(v___x_1767_);
if (v_isSharedCheck_1778_ == 0)
{
v___x_1770_ = v___x_1767_;
v_isShared_1771_ = v_isSharedCheck_1778_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_a_1768_);
lean_dec(v___x_1767_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1778_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
uint8_t v___x_1772_; 
v___x_1772_ = lean_unbox(v_a_1768_);
lean_dec(v_a_1768_);
if (v___x_1772_ == 0)
{
lean_object* v___x_1773_; lean_object* v___x_1774_; 
lean_del_object(v___x_1770_);
lean_dec_ref(v_e_1756_);
v___x_1773_ = lean_box(0);
lean_inc(v___y_1765_);
lean_inc_ref(v___y_1764_);
lean_inc(v___y_1763_);
lean_inc_ref(v___y_1762_);
lean_inc(v___y_1761_);
lean_inc(v___y_1760_);
lean_inc_ref(v___y_1759_);
v___x_1774_ = lean_apply_9(v___f_1757_, v___x_1773_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, lean_box(0));
return v___x_1774_;
}
else
{
lean_object* v___x_1776_; 
lean_dec_ref(v___f_1757_);
if (v_isShared_1771_ == 0)
{
lean_ctor_set(v___x_1770_, 0, v_e_1756_);
v___x_1776_ = v___x_1770_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v_e_1756_);
v___x_1776_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
return v___x_1776_;
}
}
}
}
else
{
lean_object* v_a_1779_; lean_object* v___x_1781_; uint8_t v_isShared_1782_; uint8_t v_isSharedCheck_1786_; 
lean_dec_ref(v___f_1757_);
lean_dec_ref(v_e_1756_);
v_a_1779_ = lean_ctor_get(v___x_1767_, 0);
v_isSharedCheck_1786_ = !lean_is_exclusive(v___x_1767_);
if (v_isSharedCheck_1786_ == 0)
{
v___x_1781_ = v___x_1767_;
v_isShared_1782_ = v_isSharedCheck_1786_;
goto v_resetjp_1780_;
}
else
{
lean_inc(v_a_1779_);
lean_dec(v___x_1767_);
v___x_1781_ = lean_box(0);
v_isShared_1782_ = v_isSharedCheck_1786_;
goto v_resetjp_1780_;
}
v_resetjp_1780_:
{
lean_object* v___x_1784_; 
if (v_isShared_1782_ == 0)
{
v___x_1784_ = v___x_1781_;
goto v_reusejp_1783_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v_a_1779_);
v___x_1784_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1783_;
}
v_reusejp_1783_:
{
return v___x_1784_;
}
}
}
}
else
{
lean_object* v___x_1787_; lean_object* v___x_1788_; 
lean_dec_ref(v_e_1756_);
v___x_1787_ = lean_box(0);
lean_inc(v___y_1765_);
lean_inc_ref(v___y_1764_);
lean_inc(v___y_1763_);
lean_inc_ref(v___y_1762_);
lean_inc(v___y_1761_);
lean_inc(v___y_1760_);
lean_inc_ref(v___y_1759_);
v___x_1788_ = lean_apply_9(v___f_1757_, v___x_1787_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, lean_box(0));
return v___x_1788_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__4___boxed(lean_object* v_types_1789_, lean_object* v_e_1790_, lean_object* v___f_1791_, lean_object* v_____r_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_){
_start:
{
uint8_t v_types_boxed_1801_; lean_object* v_res_1802_; 
v_types_boxed_1801_ = lean_unbox(v_types_1789_);
v_res_1802_ = l_Lean_Meta_ExtractLets_extractCore___lam__4(v_types_boxed_1801_, v_e_1790_, v___f_1791_, v_____r_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_);
lean_dec(v___y_1799_);
lean_dec_ref(v___y_1798_);
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
lean_dec(v___y_1795_);
lean_dec(v___y_1794_);
lean_dec_ref(v___y_1793_);
return v_res_1802_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0(uint8_t v___y_1803_, uint8_t v___y_1804_){
_start:
{
if (v___y_1804_ == 0)
{
if (v___y_1803_ == 0)
{
uint8_t v___x_1805_; 
v___x_1805_ = 1;
return v___x_1805_;
}
else
{
return v___y_1804_;
}
}
else
{
return v___y_1803_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0___boxed(lean_object* v___y_1806_, lean_object* v___y_1807_){
_start:
{
uint8_t v___y_41878__boxed_1808_; uint8_t v___y_41879__boxed_1809_; uint8_t v_res_1810_; lean_object* v_r_1811_; 
v___y_41878__boxed_1808_ = lean_unbox(v___y_1806_);
v___y_41879__boxed_1809_ = lean_unbox(v___y_1807_);
v_res_1810_ = l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0(v___y_41878__boxed_1808_, v___y_41879__boxed_1809_);
v_r_1811_ = lean_box(v_res_1810_);
return v_r_1811_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1812_; 
v___x_1812_ = l_instMonadEIO___redArg();
return v___x_1812_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(lean_object* v_msg_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_){
_start:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v_toApplicative_1832_; lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1903_; 
v___x_1829_ = lean_box(0);
v___x_1830_ = lean_obj_once(&l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0, &l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0_once, _init_l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0);
v___x_1831_ = l_StateRefT_x27_instMonad___redArg(v___x_1830_);
v_toApplicative_1832_ = lean_ctor_get(v___x_1831_, 0);
v_isSharedCheck_1903_ = !lean_is_exclusive(v___x_1831_);
if (v_isSharedCheck_1903_ == 0)
{
lean_object* v_unused_1904_; 
v_unused_1904_ = lean_ctor_get(v___x_1831_, 1);
lean_dec(v_unused_1904_);
v___x_1834_ = v___x_1831_;
v_isShared_1835_ = v_isSharedCheck_1903_;
goto v_resetjp_1833_;
}
else
{
lean_inc(v_toApplicative_1832_);
lean_dec(v___x_1831_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1903_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
lean_object* v_toFunctor_1836_; lean_object* v_toSeq_1837_; lean_object* v_toSeqLeft_1838_; lean_object* v_toSeqRight_1839_; lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1901_; 
v_toFunctor_1836_ = lean_ctor_get(v_toApplicative_1832_, 0);
v_toSeq_1837_ = lean_ctor_get(v_toApplicative_1832_, 2);
v_toSeqLeft_1838_ = lean_ctor_get(v_toApplicative_1832_, 3);
v_toSeqRight_1839_ = lean_ctor_get(v_toApplicative_1832_, 4);
v_isSharedCheck_1901_ = !lean_is_exclusive(v_toApplicative_1832_);
if (v_isSharedCheck_1901_ == 0)
{
lean_object* v_unused_1902_; 
v_unused_1902_ = lean_ctor_get(v_toApplicative_1832_, 1);
lean_dec(v_unused_1902_);
v___x_1841_ = v_toApplicative_1832_;
v_isShared_1842_ = v_isSharedCheck_1901_;
goto v_resetjp_1840_;
}
else
{
lean_inc(v_toSeqRight_1839_);
lean_inc(v_toSeqLeft_1838_);
lean_inc(v_toSeq_1837_);
lean_inc(v_toFunctor_1836_);
lean_dec(v_toApplicative_1832_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1901_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v___f_1843_; lean_object* v___f_1844_; lean_object* v___f_1845_; lean_object* v___f_1846_; lean_object* v___x_1847_; lean_object* v___f_1848_; lean_object* v___f_1849_; lean_object* v___f_1850_; lean_object* v___x_1852_; 
v___f_1843_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__1));
v___f_1844_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__2));
lean_inc_ref(v_toFunctor_1836_);
v___f_1845_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1845_, 0, v_toFunctor_1836_);
v___f_1846_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1846_, 0, v_toFunctor_1836_);
v___x_1847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1847_, 0, v___f_1845_);
lean_ctor_set(v___x_1847_, 1, v___f_1846_);
v___f_1848_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1848_, 0, v_toSeqRight_1839_);
v___f_1849_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1849_, 0, v_toSeqLeft_1838_);
v___f_1850_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1850_, 0, v_toSeq_1837_);
if (v_isShared_1842_ == 0)
{
lean_ctor_set(v___x_1841_, 4, v___f_1848_);
lean_ctor_set(v___x_1841_, 3, v___f_1849_);
lean_ctor_set(v___x_1841_, 2, v___f_1850_);
lean_ctor_set(v___x_1841_, 1, v___f_1843_);
lean_ctor_set(v___x_1841_, 0, v___x_1847_);
v___x_1852_ = v___x_1841_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1900_; 
v_reuseFailAlloc_1900_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1900_, 0, v___x_1847_);
lean_ctor_set(v_reuseFailAlloc_1900_, 1, v___f_1843_);
lean_ctor_set(v_reuseFailAlloc_1900_, 2, v___f_1850_);
lean_ctor_set(v_reuseFailAlloc_1900_, 3, v___f_1849_);
lean_ctor_set(v_reuseFailAlloc_1900_, 4, v___f_1848_);
v___x_1852_ = v_reuseFailAlloc_1900_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
lean_object* v___x_1854_; 
if (v_isShared_1835_ == 0)
{
lean_ctor_set(v___x_1834_, 1, v___f_1844_);
lean_ctor_set(v___x_1834_, 0, v___x_1852_);
v___x_1854_ = v___x_1834_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v___x_1852_);
lean_ctor_set(v_reuseFailAlloc_1899_, 1, v___f_1844_);
v___x_1854_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
lean_object* v___x_1855_; lean_object* v_toApplicative_1856_; lean_object* v___x_1858_; uint8_t v_isShared_1859_; uint8_t v_isSharedCheck_1897_; 
v___x_1855_ = l_StateRefT_x27_instMonad___redArg(v___x_1854_);
v_toApplicative_1856_ = lean_ctor_get(v___x_1855_, 0);
v_isSharedCheck_1897_ = !lean_is_exclusive(v___x_1855_);
if (v_isSharedCheck_1897_ == 0)
{
lean_object* v_unused_1898_; 
v_unused_1898_ = lean_ctor_get(v___x_1855_, 1);
lean_dec(v_unused_1898_);
v___x_1858_ = v___x_1855_;
v_isShared_1859_ = v_isSharedCheck_1897_;
goto v_resetjp_1857_;
}
else
{
lean_inc(v_toApplicative_1856_);
lean_dec(v___x_1855_);
v___x_1858_ = lean_box(0);
v_isShared_1859_ = v_isSharedCheck_1897_;
goto v_resetjp_1857_;
}
v_resetjp_1857_:
{
lean_object* v_toFunctor_1860_; lean_object* v_toSeq_1861_; lean_object* v_toSeqLeft_1862_; lean_object* v_toSeqRight_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1895_; 
v_toFunctor_1860_ = lean_ctor_get(v_toApplicative_1856_, 0);
v_toSeq_1861_ = lean_ctor_get(v_toApplicative_1856_, 2);
v_toSeqLeft_1862_ = lean_ctor_get(v_toApplicative_1856_, 3);
v_toSeqRight_1863_ = lean_ctor_get(v_toApplicative_1856_, 4);
v_isSharedCheck_1895_ = !lean_is_exclusive(v_toApplicative_1856_);
if (v_isSharedCheck_1895_ == 0)
{
lean_object* v_unused_1896_; 
v_unused_1896_ = lean_ctor_get(v_toApplicative_1856_, 1);
lean_dec(v_unused_1896_);
v___x_1865_ = v_toApplicative_1856_;
v_isShared_1866_ = v_isSharedCheck_1895_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_toSeqRight_1863_);
lean_inc(v_toSeqLeft_1862_);
lean_inc(v_toSeq_1861_);
lean_inc(v_toFunctor_1860_);
lean_dec(v_toApplicative_1856_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1895_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
lean_object* v___f_1867_; lean_object* v___f_1868_; lean_object* v___x_1869_; lean_object* v___f_1870_; lean_object* v___f_1871_; lean_object* v___x_1872_; lean_object* v___f_1873_; lean_object* v___f_1874_; lean_object* v___f_1875_; lean_object* v___f_1876_; lean_object* v___f_1877_; lean_object* v___x_1878_; lean_object* v___f_1879_; lean_object* v___f_1880_; lean_object* v___f_1881_; lean_object* v___x_1883_; 
v___f_1867_ = lean_alloc_closure((void*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0___boxed), 2, 0);
v___f_1868_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1868_, 0, v___f_1867_);
v___x_1869_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__3));
v___f_1870_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_1870_, 0, v___f_1868_);
lean_closure_set(v___f_1870_, 1, v___x_1869_);
v___f_1871_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__4));
v___x_1872_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__5));
v___f_1873_ = lean_alloc_closure((void*)(l_instHashableProd___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1873_, 0, v___f_1871_);
lean_closure_set(v___f_1873_, 1, v___x_1872_);
v___f_1874_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__6));
v___f_1875_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__7));
lean_inc_ref(v_toFunctor_1860_);
v___f_1876_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1876_, 0, v_toFunctor_1860_);
v___f_1877_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1877_, 0, v_toFunctor_1860_);
v___x_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1878_, 0, v___f_1876_);
lean_ctor_set(v___x_1878_, 1, v___f_1877_);
v___f_1879_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1879_, 0, v_toSeqRight_1863_);
v___f_1880_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1880_, 0, v_toSeqLeft_1862_);
v___f_1881_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1881_, 0, v_toSeq_1861_);
if (v_isShared_1866_ == 0)
{
lean_ctor_set(v___x_1865_, 4, v___f_1879_);
lean_ctor_set(v___x_1865_, 3, v___f_1880_);
lean_ctor_set(v___x_1865_, 2, v___f_1881_);
lean_ctor_set(v___x_1865_, 1, v___f_1874_);
lean_ctor_set(v___x_1865_, 0, v___x_1878_);
v___x_1883_ = v___x_1865_;
goto v_reusejp_1882_;
}
else
{
lean_object* v_reuseFailAlloc_1894_; 
v_reuseFailAlloc_1894_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1894_, 0, v___x_1878_);
lean_ctor_set(v_reuseFailAlloc_1894_, 1, v___f_1874_);
lean_ctor_set(v_reuseFailAlloc_1894_, 2, v___f_1881_);
lean_ctor_set(v_reuseFailAlloc_1894_, 3, v___f_1880_);
lean_ctor_set(v_reuseFailAlloc_1894_, 4, v___f_1879_);
v___x_1883_ = v_reuseFailAlloc_1894_;
goto v_reusejp_1882_;
}
v_reusejp_1882_:
{
lean_object* v___x_1885_; 
if (v_isShared_1859_ == 0)
{
lean_ctor_set(v___x_1858_, 1, v___f_1875_);
lean_ctor_set(v___x_1858_, 0, v___x_1883_);
v___x_1885_ = v___x_1858_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v___x_1883_);
lean_ctor_set(v_reuseFailAlloc_1893_, 1, v___f_1875_);
v___x_1885_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___f_1890_; lean_object* v___x_38720__overap_1891_; lean_object* v___x_1892_; 
v___x_1886_ = l_StateRefT_x27_instMonad___redArg(v___x_1885_);
v___x_1887_ = l_Lean_MonadCacheT_instMonad___redArg(v___x_1829_, v___f_1870_, v___f_1873_, v___x_1886_);
v___x_1888_ = l_Lean_instInhabitedExpr;
v___x_1889_ = l_instInhabitedOfMonad___redArg(v___x_1887_, v___x_1888_);
v___f_1890_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1890_, 0, v___x_1889_);
v___x_38720__overap_1891_ = lean_panic_fn_borrowed(v___f_1890_, v_msg_1820_);
lean_dec_ref(v___f_1890_);
lean_inc(v___y_1827_);
lean_inc_ref(v___y_1826_);
lean_inc(v___y_1825_);
lean_inc_ref(v___y_1824_);
lean_inc(v___y_1823_);
lean_inc(v___y_1822_);
lean_inc_ref(v___y_1821_);
v___x_1892_ = lean_apply_8(v___x_38720__overap_1891_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_, lean_box(0));
return v___x_1892_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___boxed(lean_object* v_msg_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_){
_start:
{
lean_object* v_res_1914_; 
v_res_1914_ = l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(v_msg_1905_, v___y_1906_, v___y_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_);
lean_dec(v___y_1912_);
lean_dec_ref(v___y_1911_);
lean_dec(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec(v___y_1908_);
lean_dec(v___y_1907_);
lean_dec_ref(v___y_1906_);
return v_res_1914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0(lean_object* v_binderType_1915_, lean_object* v_binderName_1916_, uint8_t v_binderInfo_1917_, lean_object* v_body_1918_, lean_object* v_e_1919_, lean_object* v_t_1920_, lean_object* v_b_1921_){
_start:
{
size_t v___x_1922_; size_t v___x_1923_; uint8_t v___x_1924_; 
v___x_1922_ = lean_ptr_addr(v_binderType_1915_);
v___x_1923_ = lean_ptr_addr(v_t_1920_);
v___x_1924_ = lean_usize_dec_eq(v___x_1922_, v___x_1923_);
if (v___x_1924_ == 0)
{
lean_object* v___x_1925_; 
v___x_1925_ = l_Lean_Expr_lam___override(v_binderName_1916_, v_t_1920_, v_b_1921_, v_binderInfo_1917_);
return v___x_1925_;
}
else
{
size_t v___x_1926_; size_t v___x_1927_; uint8_t v___x_1928_; 
v___x_1926_ = lean_ptr_addr(v_body_1918_);
v___x_1927_ = lean_ptr_addr(v_b_1921_);
v___x_1928_ = lean_usize_dec_eq(v___x_1926_, v___x_1927_);
if (v___x_1928_ == 0)
{
lean_object* v___x_1929_; 
v___x_1929_ = l_Lean_Expr_lam___override(v_binderName_1916_, v_t_1920_, v_b_1921_, v_binderInfo_1917_);
return v___x_1929_;
}
else
{
uint8_t v___x_1930_; 
v___x_1930_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1917_, v_binderInfo_1917_);
if (v___x_1930_ == 0)
{
lean_object* v___x_1931_; 
v___x_1931_ = l_Lean_Expr_lam___override(v_binderName_1916_, v_t_1920_, v_b_1921_, v_binderInfo_1917_);
return v___x_1931_;
}
else
{
lean_dec_ref(v_b_1921_);
lean_dec_ref(v_t_1920_);
lean_dec(v_binderName_1916_);
lean_inc_ref(v_e_1919_);
return v_e_1919_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0___boxed(lean_object* v_binderType_1932_, lean_object* v_binderName_1933_, lean_object* v_binderInfo_1934_, lean_object* v_body_1935_, lean_object* v_e_1936_, lean_object* v_t_1937_, lean_object* v_b_1938_){
_start:
{
uint8_t v_binderInfo_42066__boxed_1939_; lean_object* v_res_1940_; 
v_binderInfo_42066__boxed_1939_ = lean_unbox(v_binderInfo_1934_);
v_res_1940_ = l_Lean_Meta_ExtractLets_extractCore___lam__0(v_binderType_1932_, v_binderName_1933_, v_binderInfo_42066__boxed_1939_, v_body_1935_, v_e_1936_, v_t_1937_, v_b_1938_);
lean_dec_ref(v_e_1936_);
lean_dec_ref(v_body_1935_);
lean_dec_ref(v_binderType_1932_);
return v_res_1940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1(lean_object* v_binderType_1941_, lean_object* v_binderName_1942_, uint8_t v_binderInfo_1943_, lean_object* v_body_1944_, lean_object* v_e_1945_, lean_object* v_t_1946_, lean_object* v_b_1947_){
_start:
{
size_t v___x_1948_; size_t v___x_1949_; uint8_t v___x_1950_; 
v___x_1948_ = lean_ptr_addr(v_binderType_1941_);
v___x_1949_ = lean_ptr_addr(v_t_1946_);
v___x_1950_ = lean_usize_dec_eq(v___x_1948_, v___x_1949_);
if (v___x_1950_ == 0)
{
lean_object* v___x_1951_; 
v___x_1951_ = l_Lean_Expr_forallE___override(v_binderName_1942_, v_t_1946_, v_b_1947_, v_binderInfo_1943_);
return v___x_1951_;
}
else
{
size_t v___x_1952_; size_t v___x_1953_; uint8_t v___x_1954_; 
v___x_1952_ = lean_ptr_addr(v_body_1944_);
v___x_1953_ = lean_ptr_addr(v_b_1947_);
v___x_1954_ = lean_usize_dec_eq(v___x_1952_, v___x_1953_);
if (v___x_1954_ == 0)
{
lean_object* v___x_1955_; 
v___x_1955_ = l_Lean_Expr_forallE___override(v_binderName_1942_, v_t_1946_, v_b_1947_, v_binderInfo_1943_);
return v___x_1955_;
}
else
{
uint8_t v___x_1956_; 
v___x_1956_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1943_, v_binderInfo_1943_);
if (v___x_1956_ == 0)
{
lean_object* v___x_1957_; 
v___x_1957_ = l_Lean_Expr_forallE___override(v_binderName_1942_, v_t_1946_, v_b_1947_, v_binderInfo_1943_);
return v___x_1957_;
}
else
{
lean_dec_ref(v_b_1947_);
lean_dec_ref(v_t_1946_);
lean_dec(v_binderName_1942_);
lean_inc_ref(v_e_1945_);
return v_e_1945_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1___boxed(lean_object* v_binderType_1958_, lean_object* v_binderName_1959_, lean_object* v_binderInfo_1960_, lean_object* v_body_1961_, lean_object* v_e_1962_, lean_object* v_t_1963_, lean_object* v_b_1964_){
_start:
{
uint8_t v_binderInfo_42098__boxed_1965_; lean_object* v_res_1966_; 
v_binderInfo_42098__boxed_1965_ = lean_unbox(v_binderInfo_1960_);
v_res_1966_ = l_Lean_Meta_ExtractLets_extractCore___lam__1(v_binderType_1958_, v_binderName_1959_, v_binderInfo_42098__boxed_1965_, v_body_1961_, v_e_1962_, v_t_1963_, v_b_1964_);
lean_dec_ref(v_e_1962_);
lean_dec_ref(v_body_1961_);
lean_dec_ref(v_binderType_1958_);
return v_res_1966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(lean_object* v_name_1967_, lean_object* v_type_1968_, lean_object* v_val_1969_, lean_object* v_k_1970_, uint8_t v_nondep_1971_, uint8_t v_kind_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_){
_start:
{
lean_object* v___f_1981_; lean_object* v___x_1982_; 
lean_inc(v___y_1975_);
lean_inc(v___y_1974_);
lean_inc_ref(v___y_1973_);
v___f_1981_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1981_, 0, v_k_1970_);
lean_closure_set(v___f_1981_, 1, v___y_1973_);
lean_closure_set(v___f_1981_, 2, v___y_1974_);
lean_closure_set(v___f_1981_, 3, v___y_1975_);
v___x_1982_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1967_, v_type_1968_, v_val_1969_, v___f_1981_, v_nondep_1971_, v_kind_1972_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
if (lean_obj_tag(v___x_1982_) == 0)
{
return v___x_1982_;
}
else
{
lean_object* v_a_1983_; lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_1990_; 
v_a_1983_ = lean_ctor_get(v___x_1982_, 0);
v_isSharedCheck_1990_ = !lean_is_exclusive(v___x_1982_);
if (v_isSharedCheck_1990_ == 0)
{
v___x_1985_ = v___x_1982_;
v_isShared_1986_ = v_isSharedCheck_1990_;
goto v_resetjp_1984_;
}
else
{
lean_inc(v_a_1983_);
lean_dec(v___x_1982_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_1990_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
lean_object* v___x_1988_; 
if (v_isShared_1986_ == 0)
{
v___x_1988_ = v___x_1985_;
goto v_reusejp_1987_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v_a_1983_);
v___x_1988_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1987_;
}
v_reusejp_1987_:
{
return v___x_1988_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg___boxed(lean_object* v_name_1991_, lean_object* v_type_1992_, lean_object* v_val_1993_, lean_object* v_k_1994_, lean_object* v_nondep_1995_, lean_object* v_kind_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_){
_start:
{
uint8_t v_nondep_boxed_2005_; uint8_t v_kind_boxed_2006_; lean_object* v_res_2007_; 
v_nondep_boxed_2005_ = lean_unbox(v_nondep_1995_);
v_kind_boxed_2006_ = lean_unbox(v_kind_1996_);
v_res_2007_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v_name_1991_, v_type_1992_, v_val_1993_, v_k_1994_, v_nondep_boxed_2005_, v_kind_boxed_2006_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_);
lean_dec(v___y_2003_);
lean_dec_ref(v___y_2002_);
lean_dec(v___y_2001_);
lean_dec_ref(v___y_2000_);
lean_dec(v___y_1999_);
lean_dec(v___y_1998_);
lean_dec_ref(v___y_1997_);
return v_res_2007_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(lean_object* v_msg_2008_){
_start:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; 
v___x_2009_ = l_Lean_instInhabitedExpr;
v___x_2010_ = lean_panic_fn_borrowed(v___x_2009_, v_msg_2008_);
return v___x_2010_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(lean_object* v_a_2011_, lean_object* v_x_2012_){
_start:
{
if (lean_obj_tag(v_x_2012_) == 0)
{
lean_object* v___x_2013_; 
v___x_2013_ = lean_box(0);
return v___x_2013_;
}
else
{
lean_object* v_key_2014_; lean_object* v_value_2015_; lean_object* v_tail_2016_; uint8_t v___x_2017_; 
v_key_2014_ = lean_ctor_get(v_x_2012_, 0);
v_value_2015_ = lean_ctor_get(v_x_2012_, 1);
v_tail_2016_ = lean_ctor_get(v_x_2012_, 2);
v___x_2017_ = l_Lean_ExprStructEq_beq(v_key_2014_, v_a_2011_);
if (v___x_2017_ == 0)
{
v_x_2012_ = v_tail_2016_;
goto _start;
}
else
{
lean_object* v___x_2019_; 
lean_inc(v_value_2015_);
v___x_2019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2019_, 0, v_value_2015_);
return v___x_2019_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg___boxed(lean_object* v_a_2020_, lean_object* v_x_2021_){
_start:
{
lean_object* v_res_2022_; 
v_res_2022_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_2020_, v_x_2021_);
lean_dec(v_x_2021_);
lean_dec_ref(v_a_2020_);
return v_res_2022_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(lean_object* v_m_2023_, lean_object* v_a_2024_){
_start:
{
lean_object* v_buckets_2025_; lean_object* v___x_2026_; uint64_t v___x_2027_; uint64_t v___x_2028_; uint64_t v___x_2029_; uint64_t v_fold_2030_; uint64_t v___x_2031_; uint64_t v___x_2032_; uint64_t v___x_2033_; size_t v___x_2034_; size_t v___x_2035_; size_t v___x_2036_; size_t v___x_2037_; size_t v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; 
v_buckets_2025_ = lean_ctor_get(v_m_2023_, 1);
v___x_2026_ = lean_array_get_size(v_buckets_2025_);
v___x_2027_ = l_Lean_ExprStructEq_hash(v_a_2024_);
v___x_2028_ = 32ULL;
v___x_2029_ = lean_uint64_shift_right(v___x_2027_, v___x_2028_);
v_fold_2030_ = lean_uint64_xor(v___x_2027_, v___x_2029_);
v___x_2031_ = 16ULL;
v___x_2032_ = lean_uint64_shift_right(v_fold_2030_, v___x_2031_);
v___x_2033_ = lean_uint64_xor(v_fold_2030_, v___x_2032_);
v___x_2034_ = lean_uint64_to_usize(v___x_2033_);
v___x_2035_ = lean_usize_of_nat(v___x_2026_);
v___x_2036_ = ((size_t)1ULL);
v___x_2037_ = lean_usize_sub(v___x_2035_, v___x_2036_);
v___x_2038_ = lean_usize_land(v___x_2034_, v___x_2037_);
v___x_2039_ = lean_array_uget_borrowed(v_buckets_2025_, v___x_2038_);
v___x_2040_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_2024_, v___x_2039_);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg___boxed(lean_object* v_m_2041_, lean_object* v_a_2042_){
_start:
{
lean_object* v_res_2043_; 
v_res_2043_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_m_2041_, v_a_2042_);
lean_dec_ref(v_a_2042_);
lean_dec_ref(v_m_2041_);
return v_res_2043_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(lean_object* v_a_2044_, lean_object* v_x_2045_){
_start:
{
if (lean_obj_tag(v_x_2045_) == 0)
{
uint8_t v___x_2046_; 
v___x_2046_ = 0;
return v___x_2046_;
}
else
{
lean_object* v_key_2047_; lean_object* v_tail_2048_; lean_object* v_fst_2049_; lean_object* v_snd_2050_; lean_object* v_fst_2051_; lean_object* v_snd_2052_; uint8_t v___x_2056_; 
v_key_2047_ = lean_ctor_get(v_x_2045_, 0);
v_tail_2048_ = lean_ctor_get(v_x_2045_, 2);
v_fst_2049_ = lean_ctor_get(v_key_2047_, 0);
v_snd_2050_ = lean_ctor_get(v_key_2047_, 1);
v_fst_2051_ = lean_ctor_get(v_a_2044_, 0);
v_snd_2052_ = lean_ctor_get(v_a_2044_, 1);
v___x_2056_ = lean_unbox(v_fst_2051_);
if (v___x_2056_ == 0)
{
uint8_t v___x_2057_; 
v___x_2057_ = lean_unbox(v_fst_2049_);
if (v___x_2057_ == 0)
{
goto v___jp_2053_;
}
else
{
v_x_2045_ = v_tail_2048_;
goto _start;
}
}
else
{
uint8_t v___x_2059_; 
v___x_2059_ = lean_unbox(v_fst_2049_);
if (v___x_2059_ == 0)
{
v_x_2045_ = v_tail_2048_;
goto _start;
}
else
{
goto v___jp_2053_;
}
}
v___jp_2053_:
{
uint8_t v___x_2054_; 
v___x_2054_ = l_Lean_ExprStructEq_beq(v_snd_2050_, v_snd_2052_);
if (v___x_2054_ == 0)
{
v_x_2045_ = v_tail_2048_;
goto _start;
}
else
{
return v___x_2054_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg___boxed(lean_object* v_a_2061_, lean_object* v_x_2062_){
_start:
{
uint8_t v_res_2063_; lean_object* v_r_2064_; 
v_res_2063_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_2061_, v_x_2062_);
lean_dec(v_x_2062_);
lean_dec_ref(v_a_2061_);
v_r_2064_ = lean_box(v_res_2063_);
return v_r_2064_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(lean_object* v_a_2065_, lean_object* v_b_2066_, lean_object* v_x_2067_){
_start:
{
if (lean_obj_tag(v_x_2067_) == 0)
{
lean_dec(v_b_2066_);
lean_dec_ref(v_a_2065_);
return v_x_2067_;
}
else
{
lean_object* v_key_2068_; lean_object* v_value_2069_; lean_object* v_tail_2070_; lean_object* v___x_2072_; uint8_t v_isShared_2073_; uint8_t v_isSharedCheck_2089_; 
v_key_2068_ = lean_ctor_get(v_x_2067_, 0);
v_value_2069_ = lean_ctor_get(v_x_2067_, 1);
v_tail_2070_ = lean_ctor_get(v_x_2067_, 2);
v_isSharedCheck_2089_ = !lean_is_exclusive(v_x_2067_);
if (v_isSharedCheck_2089_ == 0)
{
v___x_2072_ = v_x_2067_;
v_isShared_2073_ = v_isSharedCheck_2089_;
goto v_resetjp_2071_;
}
else
{
lean_inc(v_tail_2070_);
lean_inc(v_value_2069_);
lean_inc(v_key_2068_);
lean_dec(v_x_2067_);
v___x_2072_ = lean_box(0);
v_isShared_2073_ = v_isSharedCheck_2089_;
goto v_resetjp_2071_;
}
v_resetjp_2071_:
{
lean_object* v_fst_2079_; lean_object* v_snd_2080_; lean_object* v_fst_2081_; lean_object* v_snd_2082_; uint8_t v___x_2086_; 
v_fst_2079_ = lean_ctor_get(v_key_2068_, 0);
v_snd_2080_ = lean_ctor_get(v_key_2068_, 1);
v_fst_2081_ = lean_ctor_get(v_a_2065_, 0);
v_snd_2082_ = lean_ctor_get(v_a_2065_, 1);
v___x_2086_ = lean_unbox(v_fst_2081_);
if (v___x_2086_ == 0)
{
uint8_t v___x_2087_; 
v___x_2087_ = lean_unbox(v_fst_2079_);
if (v___x_2087_ == 0)
{
goto v___jp_2083_;
}
else
{
goto v___jp_2074_;
}
}
else
{
uint8_t v___x_2088_; 
v___x_2088_ = lean_unbox(v_fst_2079_);
if (v___x_2088_ == 0)
{
goto v___jp_2074_;
}
else
{
goto v___jp_2083_;
}
}
v___jp_2074_:
{
lean_object* v___x_2075_; lean_object* v___x_2077_; 
v___x_2075_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_2065_, v_b_2066_, v_tail_2070_);
if (v_isShared_2073_ == 0)
{
lean_ctor_set(v___x_2072_, 2, v___x_2075_);
v___x_2077_ = v___x_2072_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2078_; 
v_reuseFailAlloc_2078_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2078_, 0, v_key_2068_);
lean_ctor_set(v_reuseFailAlloc_2078_, 1, v_value_2069_);
lean_ctor_set(v_reuseFailAlloc_2078_, 2, v___x_2075_);
v___x_2077_ = v_reuseFailAlloc_2078_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
return v___x_2077_;
}
}
v___jp_2083_:
{
uint8_t v___x_2084_; 
v___x_2084_ = l_Lean_ExprStructEq_beq(v_snd_2080_, v_snd_2082_);
if (v___x_2084_ == 0)
{
goto v___jp_2074_;
}
else
{
lean_object* v___x_2085_; 
lean_del_object(v___x_2072_);
lean_dec(v_value_2069_);
lean_dec(v_key_2068_);
v___x_2085_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2085_, 0, v_a_2065_);
lean_ctor_set(v___x_2085_, 1, v_b_2066_);
lean_ctor_set(v___x_2085_, 2, v_tail_2070_);
return v___x_2085_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(lean_object* v_x_2090_, lean_object* v_x_2091_){
_start:
{
if (lean_obj_tag(v_x_2091_) == 0)
{
return v_x_2090_;
}
else
{
lean_object* v_key_2092_; lean_object* v_value_2093_; lean_object* v_tail_2094_; lean_object* v___x_2096_; uint8_t v_isShared_2097_; uint8_t v_isSharedCheck_2125_; 
v_key_2092_ = lean_ctor_get(v_x_2091_, 0);
v_value_2093_ = lean_ctor_get(v_x_2091_, 1);
v_tail_2094_ = lean_ctor_get(v_x_2091_, 2);
v_isSharedCheck_2125_ = !lean_is_exclusive(v_x_2091_);
if (v_isSharedCheck_2125_ == 0)
{
v___x_2096_ = v_x_2091_;
v_isShared_2097_ = v_isSharedCheck_2125_;
goto v_resetjp_2095_;
}
else
{
lean_inc(v_tail_2094_);
lean_inc(v_value_2093_);
lean_inc(v_key_2092_);
lean_dec(v_x_2091_);
v___x_2096_ = lean_box(0);
v_isShared_2097_ = v_isSharedCheck_2125_;
goto v_resetjp_2095_;
}
v_resetjp_2095_:
{
lean_object* v_fst_2098_; lean_object* v_snd_2099_; lean_object* v___x_2100_; uint64_t v___y_2102_; uint8_t v___x_2122_; 
v_fst_2098_ = lean_ctor_get(v_key_2092_, 0);
v_snd_2099_ = lean_ctor_get(v_key_2092_, 1);
v___x_2100_ = lean_array_get_size(v_x_2090_);
v___x_2122_ = lean_unbox(v_fst_2098_);
if (v___x_2122_ == 0)
{
uint64_t v___x_2123_; 
v___x_2123_ = 13ULL;
v___y_2102_ = v___x_2123_;
goto v___jp_2101_;
}
else
{
uint64_t v___x_2124_; 
v___x_2124_ = 11ULL;
v___y_2102_ = v___x_2124_;
goto v___jp_2101_;
}
v___jp_2101_:
{
uint64_t v___x_2103_; uint64_t v___x_2104_; uint64_t v___x_2105_; uint64_t v___x_2106_; uint64_t v_fold_2107_; uint64_t v___x_2108_; uint64_t v___x_2109_; uint64_t v___x_2110_; size_t v___x_2111_; size_t v___x_2112_; size_t v___x_2113_; size_t v___x_2114_; size_t v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2118_; 
v___x_2103_ = l_Lean_ExprStructEq_hash(v_snd_2099_);
v___x_2104_ = lean_uint64_mix_hash(v___y_2102_, v___x_2103_);
v___x_2105_ = 32ULL;
v___x_2106_ = lean_uint64_shift_right(v___x_2104_, v___x_2105_);
v_fold_2107_ = lean_uint64_xor(v___x_2104_, v___x_2106_);
v___x_2108_ = 16ULL;
v___x_2109_ = lean_uint64_shift_right(v_fold_2107_, v___x_2108_);
v___x_2110_ = lean_uint64_xor(v_fold_2107_, v___x_2109_);
v___x_2111_ = lean_uint64_to_usize(v___x_2110_);
v___x_2112_ = lean_usize_of_nat(v___x_2100_);
v___x_2113_ = ((size_t)1ULL);
v___x_2114_ = lean_usize_sub(v___x_2112_, v___x_2113_);
v___x_2115_ = lean_usize_land(v___x_2111_, v___x_2114_);
v___x_2116_ = lean_array_uget_borrowed(v_x_2090_, v___x_2115_);
lean_inc(v___x_2116_);
if (v_isShared_2097_ == 0)
{
lean_ctor_set(v___x_2096_, 2, v___x_2116_);
v___x_2118_ = v___x_2096_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v_key_2092_);
lean_ctor_set(v_reuseFailAlloc_2121_, 1, v_value_2093_);
lean_ctor_set(v_reuseFailAlloc_2121_, 2, v___x_2116_);
v___x_2118_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
lean_object* v___x_2119_; 
v___x_2119_ = lean_array_uset(v_x_2090_, v___x_2115_, v___x_2118_);
v_x_2090_ = v___x_2119_;
v_x_2091_ = v_tail_2094_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(lean_object* v_i_2126_, lean_object* v_source_2127_, lean_object* v_target_2128_){
_start:
{
lean_object* v___x_2129_; uint8_t v___x_2130_; 
v___x_2129_ = lean_array_get_size(v_source_2127_);
v___x_2130_ = lean_nat_dec_lt(v_i_2126_, v___x_2129_);
if (v___x_2130_ == 0)
{
lean_dec_ref(v_source_2127_);
lean_dec(v_i_2126_);
return v_target_2128_;
}
else
{
lean_object* v_es_2131_; lean_object* v___x_2132_; lean_object* v_source_2133_; lean_object* v_target_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; 
v_es_2131_ = lean_array_fget(v_source_2127_, v_i_2126_);
v___x_2132_ = lean_box(0);
v_source_2133_ = lean_array_fset(v_source_2127_, v_i_2126_, v___x_2132_);
v_target_2134_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(v_target_2128_, v_es_2131_);
v___x_2135_ = lean_unsigned_to_nat(1u);
v___x_2136_ = lean_nat_add(v_i_2126_, v___x_2135_);
lean_dec(v_i_2126_);
v_i_2126_ = v___x_2136_;
v_source_2127_ = v_source_2133_;
v_target_2128_ = v_target_2134_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(lean_object* v_data_2138_){
_start:
{
lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v_nbuckets_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; 
v___x_2139_ = lean_array_get_size(v_data_2138_);
v___x_2140_ = lean_unsigned_to_nat(2u);
v_nbuckets_2141_ = lean_nat_mul(v___x_2139_, v___x_2140_);
v___x_2142_ = lean_unsigned_to_nat(0u);
v___x_2143_ = lean_box(0);
v___x_2144_ = lean_mk_array(v_nbuckets_2141_, v___x_2143_);
v___x_2145_ = lean_array_propagate_mark(v_data_2138_, v___x_2144_);
v___x_2146_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(v___x_2142_, v_data_2138_, v___x_2145_);
return v___x_2146_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(lean_object* v_m_2147_, lean_object* v_a_2148_, lean_object* v_b_2149_){
_start:
{
lean_object* v_size_2150_; lean_object* v_buckets_2151_; lean_object* v___x_2153_; uint8_t v_isShared_2154_; uint8_t v_isSharedCheck_2202_; 
v_size_2150_ = lean_ctor_get(v_m_2147_, 0);
v_buckets_2151_ = lean_ctor_get(v_m_2147_, 1);
v_isSharedCheck_2202_ = !lean_is_exclusive(v_m_2147_);
if (v_isSharedCheck_2202_ == 0)
{
v___x_2153_ = v_m_2147_;
v_isShared_2154_ = v_isSharedCheck_2202_;
goto v_resetjp_2152_;
}
else
{
lean_inc(v_buckets_2151_);
lean_inc(v_size_2150_);
lean_dec(v_m_2147_);
v___x_2153_ = lean_box(0);
v_isShared_2154_ = v_isSharedCheck_2202_;
goto v_resetjp_2152_;
}
v_resetjp_2152_:
{
lean_object* v_fst_2155_; lean_object* v_snd_2156_; lean_object* v___x_2157_; uint64_t v___y_2159_; uint8_t v___x_2199_; 
v_fst_2155_ = lean_ctor_get(v_a_2148_, 0);
v_snd_2156_ = lean_ctor_get(v_a_2148_, 1);
v___x_2157_ = lean_array_get_size(v_buckets_2151_);
v___x_2199_ = lean_unbox(v_fst_2155_);
if (v___x_2199_ == 0)
{
uint64_t v___x_2200_; 
v___x_2200_ = 13ULL;
v___y_2159_ = v___x_2200_;
goto v___jp_2158_;
}
else
{
uint64_t v___x_2201_; 
v___x_2201_ = 11ULL;
v___y_2159_ = v___x_2201_;
goto v___jp_2158_;
}
v___jp_2158_:
{
uint64_t v___x_2160_; uint64_t v___x_2161_; uint64_t v___x_2162_; uint64_t v___x_2163_; uint64_t v_fold_2164_; uint64_t v___x_2165_; uint64_t v___x_2166_; uint64_t v___x_2167_; size_t v___x_2168_; size_t v___x_2169_; size_t v___x_2170_; size_t v___x_2171_; size_t v___x_2172_; lean_object* v_bkt_2173_; uint8_t v___x_2174_; 
v___x_2160_ = l_Lean_ExprStructEq_hash(v_snd_2156_);
v___x_2161_ = lean_uint64_mix_hash(v___y_2159_, v___x_2160_);
v___x_2162_ = 32ULL;
v___x_2163_ = lean_uint64_shift_right(v___x_2161_, v___x_2162_);
v_fold_2164_ = lean_uint64_xor(v___x_2161_, v___x_2163_);
v___x_2165_ = 16ULL;
v___x_2166_ = lean_uint64_shift_right(v_fold_2164_, v___x_2165_);
v___x_2167_ = lean_uint64_xor(v_fold_2164_, v___x_2166_);
v___x_2168_ = lean_uint64_to_usize(v___x_2167_);
v___x_2169_ = lean_usize_of_nat(v___x_2157_);
v___x_2170_ = ((size_t)1ULL);
v___x_2171_ = lean_usize_sub(v___x_2169_, v___x_2170_);
v___x_2172_ = lean_usize_land(v___x_2168_, v___x_2171_);
v_bkt_2173_ = lean_array_uget_borrowed(v_buckets_2151_, v___x_2172_);
v___x_2174_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_2148_, v_bkt_2173_);
if (v___x_2174_ == 0)
{
lean_object* v___x_2175_; lean_object* v_size_x27_2176_; lean_object* v___x_2177_; lean_object* v_buckets_x27_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; uint8_t v___x_2184_; 
v___x_2175_ = lean_unsigned_to_nat(1u);
v_size_x27_2176_ = lean_nat_add(v_size_2150_, v___x_2175_);
lean_dec(v_size_2150_);
lean_inc(v_bkt_2173_);
v___x_2177_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2177_, 0, v_a_2148_);
lean_ctor_set(v___x_2177_, 1, v_b_2149_);
lean_ctor_set(v___x_2177_, 2, v_bkt_2173_);
v_buckets_x27_2178_ = lean_array_uset(v_buckets_2151_, v___x_2172_, v___x_2177_);
v___x_2179_ = lean_unsigned_to_nat(4u);
v___x_2180_ = lean_nat_mul(v_size_x27_2176_, v___x_2179_);
v___x_2181_ = lean_unsigned_to_nat(3u);
v___x_2182_ = lean_nat_div(v___x_2180_, v___x_2181_);
lean_dec(v___x_2180_);
v___x_2183_ = lean_array_get_size(v_buckets_x27_2178_);
v___x_2184_ = lean_nat_dec_le(v___x_2182_, v___x_2183_);
lean_dec(v___x_2182_);
if (v___x_2184_ == 0)
{
lean_object* v_val_2185_; lean_object* v___x_2187_; 
v_val_2185_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(v_buckets_x27_2178_);
if (v_isShared_2154_ == 0)
{
lean_ctor_set(v___x_2153_, 1, v_val_2185_);
lean_ctor_set(v___x_2153_, 0, v_size_x27_2176_);
v___x_2187_ = v___x_2153_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2188_; 
v_reuseFailAlloc_2188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2188_, 0, v_size_x27_2176_);
lean_ctor_set(v_reuseFailAlloc_2188_, 1, v_val_2185_);
v___x_2187_ = v_reuseFailAlloc_2188_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
return v___x_2187_;
}
}
else
{
lean_object* v___x_2190_; 
if (v_isShared_2154_ == 0)
{
lean_ctor_set(v___x_2153_, 1, v_buckets_x27_2178_);
lean_ctor_set(v___x_2153_, 0, v_size_x27_2176_);
v___x_2190_ = v___x_2153_;
goto v_reusejp_2189_;
}
else
{
lean_object* v_reuseFailAlloc_2191_; 
v_reuseFailAlloc_2191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2191_, 0, v_size_x27_2176_);
lean_ctor_set(v_reuseFailAlloc_2191_, 1, v_buckets_x27_2178_);
v___x_2190_ = v_reuseFailAlloc_2191_;
goto v_reusejp_2189_;
}
v_reusejp_2189_:
{
return v___x_2190_;
}
}
}
else
{
lean_object* v___x_2192_; lean_object* v_buckets_x27_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2197_; 
lean_inc(v_bkt_2173_);
v___x_2192_ = lean_box(0);
v_buckets_x27_2193_ = lean_array_uset(v_buckets_2151_, v___x_2172_, v___x_2192_);
v___x_2194_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_2148_, v_b_2149_, v_bkt_2173_);
v___x_2195_ = lean_array_uset(v_buckets_x27_2193_, v___x_2172_, v___x_2194_);
if (v_isShared_2154_ == 0)
{
lean_ctor_set(v___x_2153_, 1, v___x_2195_);
v___x_2197_ = v___x_2153_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v_size_2150_);
lean_ctor_set(v_reuseFailAlloc_2198_, 1, v___x_2195_);
v___x_2197_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
return v___x_2197_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(lean_object* v_a_2203_, lean_object* v_x_2204_){
_start:
{
if (lean_obj_tag(v_x_2204_) == 0)
{
lean_object* v___x_2205_; 
v___x_2205_ = lean_box(0);
return v___x_2205_;
}
else
{
lean_object* v_key_2206_; lean_object* v_value_2207_; lean_object* v_tail_2208_; lean_object* v_fst_2209_; lean_object* v_snd_2210_; lean_object* v_fst_2211_; lean_object* v_snd_2212_; uint8_t v___x_2217_; 
v_key_2206_ = lean_ctor_get(v_x_2204_, 0);
v_value_2207_ = lean_ctor_get(v_x_2204_, 1);
v_tail_2208_ = lean_ctor_get(v_x_2204_, 2);
v_fst_2209_ = lean_ctor_get(v_key_2206_, 0);
v_snd_2210_ = lean_ctor_get(v_key_2206_, 1);
v_fst_2211_ = lean_ctor_get(v_a_2203_, 0);
v_snd_2212_ = lean_ctor_get(v_a_2203_, 1);
v___x_2217_ = lean_unbox(v_fst_2211_);
if (v___x_2217_ == 0)
{
uint8_t v___x_2218_; 
v___x_2218_ = lean_unbox(v_fst_2209_);
if (v___x_2218_ == 0)
{
goto v___jp_2213_;
}
else
{
v_x_2204_ = v_tail_2208_;
goto _start;
}
}
else
{
uint8_t v___x_2220_; 
v___x_2220_ = lean_unbox(v_fst_2209_);
if (v___x_2220_ == 0)
{
v_x_2204_ = v_tail_2208_;
goto _start;
}
else
{
goto v___jp_2213_;
}
}
v___jp_2213_:
{
uint8_t v___x_2214_; 
v___x_2214_ = l_Lean_ExprStructEq_beq(v_snd_2210_, v_snd_2212_);
if (v___x_2214_ == 0)
{
v_x_2204_ = v_tail_2208_;
goto _start;
}
else
{
lean_object* v___x_2216_; 
lean_inc(v_value_2207_);
v___x_2216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2216_, 0, v_value_2207_);
return v___x_2216_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg___boxed(lean_object* v_a_2222_, lean_object* v_x_2223_){
_start:
{
lean_object* v_res_2224_; 
v_res_2224_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_2222_, v_x_2223_);
lean_dec(v_x_2223_);
lean_dec_ref(v_a_2222_);
return v_res_2224_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(lean_object* v_m_2225_, lean_object* v_a_2226_){
_start:
{
lean_object* v_buckets_2227_; lean_object* v_fst_2228_; lean_object* v_snd_2229_; lean_object* v___x_2230_; uint64_t v___y_2232_; uint8_t v___x_2248_; 
v_buckets_2227_ = lean_ctor_get(v_m_2225_, 1);
v_fst_2228_ = lean_ctor_get(v_a_2226_, 0);
v_snd_2229_ = lean_ctor_get(v_a_2226_, 1);
v___x_2230_ = lean_array_get_size(v_buckets_2227_);
v___x_2248_ = lean_unbox(v_fst_2228_);
if (v___x_2248_ == 0)
{
uint64_t v___x_2249_; 
v___x_2249_ = 13ULL;
v___y_2232_ = v___x_2249_;
goto v___jp_2231_;
}
else
{
uint64_t v___x_2250_; 
v___x_2250_ = 11ULL;
v___y_2232_ = v___x_2250_;
goto v___jp_2231_;
}
v___jp_2231_:
{
uint64_t v___x_2233_; uint64_t v___x_2234_; uint64_t v___x_2235_; uint64_t v___x_2236_; uint64_t v_fold_2237_; uint64_t v___x_2238_; uint64_t v___x_2239_; uint64_t v___x_2240_; size_t v___x_2241_; size_t v___x_2242_; size_t v___x_2243_; size_t v___x_2244_; size_t v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; 
v___x_2233_ = l_Lean_ExprStructEq_hash(v_snd_2229_);
v___x_2234_ = lean_uint64_mix_hash(v___y_2232_, v___x_2233_);
v___x_2235_ = 32ULL;
v___x_2236_ = lean_uint64_shift_right(v___x_2234_, v___x_2235_);
v_fold_2237_ = lean_uint64_xor(v___x_2234_, v___x_2236_);
v___x_2238_ = 16ULL;
v___x_2239_ = lean_uint64_shift_right(v_fold_2237_, v___x_2238_);
v___x_2240_ = lean_uint64_xor(v_fold_2237_, v___x_2239_);
v___x_2241_ = lean_uint64_to_usize(v___x_2240_);
v___x_2242_ = lean_usize_of_nat(v___x_2230_);
v___x_2243_ = ((size_t)1ULL);
v___x_2244_ = lean_usize_sub(v___x_2242_, v___x_2243_);
v___x_2245_ = lean_usize_land(v___x_2241_, v___x_2244_);
v___x_2246_ = lean_array_uget_borrowed(v_buckets_2227_, v___x_2245_);
v___x_2247_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_2226_, v___x_2246_);
return v___x_2247_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg___boxed(lean_object* v_m_2251_, lean_object* v_a_2252_){
_start:
{
lean_object* v_res_2253_; 
v_res_2253_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v_m_2251_, v_a_2252_);
lean_dec_ref(v_a_2252_);
lean_dec_ref(v_m_2251_);
return v_res_2253_;
}
}
static lean_object* _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0(void){
_start:
{
lean_object* v___x_2254_; lean_object* v_dummy_2255_; 
v___x_2254_ = lean_box(0);
v_dummy_2255_ = l_Lean_Expr_sort___override(v___x_2254_);
return v_dummy_2255_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(lean_object* v_upperBound_2256_, lean_object* v_fst_2257_, lean_object* v_fvars_2258_, lean_object* v_a_2259_, lean_object* v_b_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_){
_start:
{
lean_object* v_a_2270_; uint8_t v___x_2274_; 
v___x_2274_ = lean_nat_dec_lt(v_a_2259_, v_upperBound_2256_);
if (v___x_2274_ == 0)
{
lean_object* v___x_2275_; 
lean_dec(v_a_2259_);
lean_dec(v_fvars_2258_);
v___x_2275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2275_, 0, v_b_2260_);
return v___x_2275_;
}
else
{
lean_object* v___x_2276_; lean_object* v___x_2277_; uint8_t v_binderInfo_2278_; uint8_t v___x_2279_; 
v___x_2276_ = l_Lean_Meta_instInhabitedExprParamInfo_default;
v___x_2277_ = lean_array_get_borrowed(v___x_2276_, v_fst_2257_, v_a_2259_);
v_binderInfo_2278_ = lean_ctor_get_uint8(v___x_2277_, sizeof(void*)*2);
v___x_2279_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_2278_);
if (v___x_2279_ == 0)
{
v_a_2270_ = v_b_2260_;
goto v___jp_2269_;
}
else
{
lean_object* v___x_2280_; uint8_t v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; 
v___x_2280_ = l_Lean_instInhabitedExpr;
v___x_2281_ = 0;
v___x_2282_ = lean_array_get_borrowed(v___x_2280_, v_b_2260_, v_a_2259_);
lean_inc(v___x_2282_);
lean_inc(v_fvars_2258_);
v___x_2283_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2258_, v___x_2282_, v___x_2281_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_, v___y_2265_, v___y_2266_, v___y_2267_);
if (lean_obj_tag(v___x_2283_) == 0)
{
lean_object* v_a_2284_; lean_object* v___x_2285_; 
v_a_2284_ = lean_ctor_get(v___x_2283_, 0);
lean_inc(v_a_2284_);
lean_dec_ref_known(v___x_2283_, 1);
v___x_2285_ = lean_array_set(v_b_2260_, v_a_2259_, v_a_2284_);
v_a_2270_ = v___x_2285_;
goto v___jp_2269_;
}
else
{
lean_object* v_a_2286_; lean_object* v___x_2288_; uint8_t v_isShared_2289_; uint8_t v_isSharedCheck_2293_; 
lean_dec_ref(v_b_2260_);
lean_dec(v_a_2259_);
lean_dec(v_fvars_2258_);
v_a_2286_ = lean_ctor_get(v___x_2283_, 0);
v_isSharedCheck_2293_ = !lean_is_exclusive(v___x_2283_);
if (v_isSharedCheck_2293_ == 0)
{
v___x_2288_ = v___x_2283_;
v_isShared_2289_ = v_isSharedCheck_2293_;
goto v_resetjp_2287_;
}
else
{
lean_inc(v_a_2286_);
lean_dec(v___x_2283_);
v___x_2288_ = lean_box(0);
v_isShared_2289_ = v_isSharedCheck_2293_;
goto v_resetjp_2287_;
}
v_resetjp_2287_:
{
lean_object* v___x_2291_; 
if (v_isShared_2289_ == 0)
{
v___x_2291_ = v___x_2288_;
goto v_reusejp_2290_;
}
else
{
lean_object* v_reuseFailAlloc_2292_; 
v_reuseFailAlloc_2292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2292_, 0, v_a_2286_);
v___x_2291_ = v_reuseFailAlloc_2292_;
goto v_reusejp_2290_;
}
v_reusejp_2290_:
{
return v___x_2291_;
}
}
}
}
}
v___jp_2269_:
{
lean_object* v___x_2271_; lean_object* v___x_2272_; 
v___x_2271_ = lean_unsigned_to_nat(1u);
v___x_2272_ = lean_nat_add(v_a_2259_, v___x_2271_);
lean_dec(v_a_2259_);
v_a_2259_ = v___x_2272_;
v_b_2260_ = v_a_2270_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(lean_object* v_fvars_2294_, size_t v_sz_2295_, size_t v_i_2296_, lean_object* v_bs_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_){
_start:
{
uint8_t v___x_2306_; 
v___x_2306_ = lean_usize_dec_lt(v_i_2296_, v_sz_2295_);
if (v___x_2306_ == 0)
{
lean_object* v___x_2307_; 
lean_dec(v_fvars_2294_);
v___x_2307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2307_, 0, v_bs_2297_);
return v___x_2307_;
}
else
{
uint8_t v___x_2308_; lean_object* v_v_2309_; lean_object* v___x_2310_; lean_object* v_bs_x27_2311_; lean_object* v___x_2312_; 
v___x_2308_ = 0;
v_v_2309_ = lean_array_uget(v_bs_2297_, v_i_2296_);
v___x_2310_ = lean_unsigned_to_nat(0u);
v_bs_x27_2311_ = lean_array_uset(v_bs_2297_, v_i_2296_, v___x_2310_);
lean_inc(v_fvars_2294_);
v___x_2312_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2294_, v_v_2309_, v___x_2308_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
if (lean_obj_tag(v___x_2312_) == 0)
{
lean_object* v_a_2313_; size_t v___x_2314_; size_t v___x_2315_; lean_object* v___x_2316_; 
v_a_2313_ = lean_ctor_get(v___x_2312_, 0);
lean_inc(v_a_2313_);
lean_dec_ref_known(v___x_2312_, 1);
v___x_2314_ = ((size_t)1ULL);
v___x_2315_ = lean_usize_add(v_i_2296_, v___x_2314_);
v___x_2316_ = lean_array_uset(v_bs_x27_2311_, v_i_2296_, v_a_2313_);
v_i_2296_ = v___x_2315_;
v_bs_2297_ = v___x_2316_;
goto _start;
}
else
{
lean_object* v_a_2318_; lean_object* v___x_2320_; uint8_t v_isShared_2321_; uint8_t v_isSharedCheck_2325_; 
lean_dec_ref(v_bs_x27_2311_);
lean_dec(v_fvars_2294_);
v_a_2318_ = lean_ctor_get(v___x_2312_, 0);
v_isSharedCheck_2325_ = !lean_is_exclusive(v___x_2312_);
if (v_isSharedCheck_2325_ == 0)
{
v___x_2320_ = v___x_2312_;
v_isShared_2321_ = v_isSharedCheck_2325_;
goto v_resetjp_2319_;
}
else
{
lean_inc(v_a_2318_);
lean_dec(v___x_2312_);
v___x_2320_ = lean_box(0);
v_isShared_2321_ = v_isSharedCheck_2325_;
goto v_resetjp_2319_;
}
v_resetjp_2319_:
{
lean_object* v___x_2323_; 
if (v_isShared_2321_ == 0)
{
v___x_2323_ = v___x_2320_;
goto v_reusejp_2322_;
}
else
{
lean_object* v_reuseFailAlloc_2324_; 
v_reuseFailAlloc_2324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2324_, 0, v_a_2318_);
v___x_2323_ = v_reuseFailAlloc_2324_;
goto v_reusejp_2322_;
}
v_reusejp_2322_:
{
return v___x_2323_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp(lean_object* v_fvars_2326_, lean_object* v_f_2327_, lean_object* v_args_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_){
_start:
{
uint8_t v___x_2337_; lean_object* v___x_2338_; 
v___x_2337_ = 0;
lean_inc_ref(v_f_2327_);
lean_inc(v_fvars_2326_);
v___x_2338_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2326_, v_f_2327_, v___x_2337_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_, v_a_2335_);
if (lean_obj_tag(v___x_2338_) == 0)
{
uint8_t v_implicits_2339_; 
v_implicits_2339_ = lean_ctor_get_uint8(v_a_2329_, 2);
if (v_implicits_2339_ == 0)
{
lean_object* v_a_2340_; lean_object* v___x_2341_; 
v_a_2340_ = lean_ctor_get(v___x_2338_, 0);
lean_inc(v_a_2340_);
lean_dec_ref_known(v___x_2338_, 1);
lean_inc(v_a_2335_);
lean_inc_ref(v_a_2334_);
lean_inc(v_a_2333_);
lean_inc_ref(v_a_2332_);
v___x_2341_ = lean_infer_type(v_f_2327_, v_a_2332_, v_a_2333_, v_a_2334_, v_a_2335_);
if (lean_obj_tag(v___x_2341_) == 0)
{
lean_object* v_a_2342_; lean_object* v___x_2343_; 
v_a_2342_ = lean_ctor_get(v___x_2341_, 0);
lean_inc(v_a_2342_);
lean_dec_ref_known(v___x_2341_, 1);
v___x_2343_ = l_Lean_Meta_instantiateForallWithParamInfos(v_a_2342_, v_args_2328_, v___x_2337_, v_a_2332_, v_a_2333_, v_a_2334_, v_a_2335_);
if (lean_obj_tag(v___x_2343_) == 0)
{
lean_object* v_a_2344_; lean_object* v_fst_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; 
v_a_2344_ = lean_ctor_get(v___x_2343_, 0);
lean_inc(v_a_2344_);
lean_dec_ref_known(v___x_2343_, 1);
v_fst_2345_ = lean_ctor_get(v_a_2344_, 0);
lean_inc(v_fst_2345_);
lean_dec(v_a_2344_);
v___x_2346_ = lean_array_get_size(v_args_2328_);
v___x_2347_ = lean_unsigned_to_nat(0u);
v___x_2348_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(v___x_2346_, v_fst_2345_, v_fvars_2326_, v___x_2347_, v_args_2328_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_, v_a_2335_);
lean_dec(v_fst_2345_);
if (lean_obj_tag(v___x_2348_) == 0)
{
lean_object* v_a_2349_; lean_object* v___x_2351_; uint8_t v_isShared_2352_; uint8_t v_isSharedCheck_2357_; 
v_a_2349_ = lean_ctor_get(v___x_2348_, 0);
v_isSharedCheck_2357_ = !lean_is_exclusive(v___x_2348_);
if (v_isSharedCheck_2357_ == 0)
{
v___x_2351_ = v___x_2348_;
v_isShared_2352_ = v_isSharedCheck_2357_;
goto v_resetjp_2350_;
}
else
{
lean_inc(v_a_2349_);
lean_dec(v___x_2348_);
v___x_2351_ = lean_box(0);
v_isShared_2352_ = v_isSharedCheck_2357_;
goto v_resetjp_2350_;
}
v_resetjp_2350_:
{
lean_object* v___x_2353_; lean_object* v___x_2355_; 
v___x_2353_ = l_Lean_mkAppN(v_a_2340_, v_a_2349_);
lean_dec(v_a_2349_);
if (v_isShared_2352_ == 0)
{
lean_ctor_set(v___x_2351_, 0, v___x_2353_);
v___x_2355_ = v___x_2351_;
goto v_reusejp_2354_;
}
else
{
lean_object* v_reuseFailAlloc_2356_; 
v_reuseFailAlloc_2356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2356_, 0, v___x_2353_);
v___x_2355_ = v_reuseFailAlloc_2356_;
goto v_reusejp_2354_;
}
v_reusejp_2354_:
{
return v___x_2355_;
}
}
}
else
{
lean_object* v_a_2358_; lean_object* v___x_2360_; uint8_t v_isShared_2361_; uint8_t v_isSharedCheck_2365_; 
lean_dec(v_a_2340_);
v_a_2358_ = lean_ctor_get(v___x_2348_, 0);
v_isSharedCheck_2365_ = !lean_is_exclusive(v___x_2348_);
if (v_isSharedCheck_2365_ == 0)
{
v___x_2360_ = v___x_2348_;
v_isShared_2361_ = v_isSharedCheck_2365_;
goto v_resetjp_2359_;
}
else
{
lean_inc(v_a_2358_);
lean_dec(v___x_2348_);
v___x_2360_ = lean_box(0);
v_isShared_2361_ = v_isSharedCheck_2365_;
goto v_resetjp_2359_;
}
v_resetjp_2359_:
{
lean_object* v___x_2363_; 
if (v_isShared_2361_ == 0)
{
v___x_2363_ = v___x_2360_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2364_; 
v_reuseFailAlloc_2364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2364_, 0, v_a_2358_);
v___x_2363_ = v_reuseFailAlloc_2364_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
return v___x_2363_;
}
}
}
}
else
{
lean_object* v_a_2366_; lean_object* v___x_2368_; uint8_t v_isShared_2369_; uint8_t v_isSharedCheck_2373_; 
lean_dec(v_a_2340_);
lean_dec_ref(v_args_2328_);
lean_dec(v_fvars_2326_);
v_a_2366_ = lean_ctor_get(v___x_2343_, 0);
v_isSharedCheck_2373_ = !lean_is_exclusive(v___x_2343_);
if (v_isSharedCheck_2373_ == 0)
{
v___x_2368_ = v___x_2343_;
v_isShared_2369_ = v_isSharedCheck_2373_;
goto v_resetjp_2367_;
}
else
{
lean_inc(v_a_2366_);
lean_dec(v___x_2343_);
v___x_2368_ = lean_box(0);
v_isShared_2369_ = v_isSharedCheck_2373_;
goto v_resetjp_2367_;
}
v_resetjp_2367_:
{
lean_object* v___x_2371_; 
if (v_isShared_2369_ == 0)
{
v___x_2371_ = v___x_2368_;
goto v_reusejp_2370_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2372_, 0, v_a_2366_);
v___x_2371_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2370_;
}
v_reusejp_2370_:
{
return v___x_2371_;
}
}
}
}
else
{
lean_dec(v_a_2340_);
lean_dec_ref(v_args_2328_);
lean_dec(v_fvars_2326_);
return v___x_2341_;
}
}
else
{
lean_object* v_a_2374_; size_t v_sz_2375_; size_t v___x_2376_; lean_object* v___x_2377_; 
lean_dec_ref(v_f_2327_);
v_a_2374_ = lean_ctor_get(v___x_2338_, 0);
lean_inc(v_a_2374_);
lean_dec_ref_known(v___x_2338_, 1);
v_sz_2375_ = lean_array_size(v_args_2328_);
v___x_2376_ = ((size_t)0ULL);
v___x_2377_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(v_fvars_2326_, v_sz_2375_, v___x_2376_, v_args_2328_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_, v_a_2335_);
if (lean_obj_tag(v___x_2377_) == 0)
{
lean_object* v_a_2378_; lean_object* v___x_2380_; uint8_t v_isShared_2381_; uint8_t v_isSharedCheck_2386_; 
v_a_2378_ = lean_ctor_get(v___x_2377_, 0);
v_isSharedCheck_2386_ = !lean_is_exclusive(v___x_2377_);
if (v_isSharedCheck_2386_ == 0)
{
v___x_2380_ = v___x_2377_;
v_isShared_2381_ = v_isSharedCheck_2386_;
goto v_resetjp_2379_;
}
else
{
lean_inc(v_a_2378_);
lean_dec(v___x_2377_);
v___x_2380_ = lean_box(0);
v_isShared_2381_ = v_isSharedCheck_2386_;
goto v_resetjp_2379_;
}
v_resetjp_2379_:
{
lean_object* v___x_2382_; lean_object* v___x_2384_; 
v___x_2382_ = l_Lean_mkAppN(v_a_2374_, v_a_2378_);
lean_dec(v_a_2378_);
if (v_isShared_2381_ == 0)
{
lean_ctor_set(v___x_2380_, 0, v___x_2382_);
v___x_2384_ = v___x_2380_;
goto v_reusejp_2383_;
}
else
{
lean_object* v_reuseFailAlloc_2385_; 
v_reuseFailAlloc_2385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2385_, 0, v___x_2382_);
v___x_2384_ = v_reuseFailAlloc_2385_;
goto v_reusejp_2383_;
}
v_reusejp_2383_:
{
return v___x_2384_;
}
}
}
else
{
lean_object* v_a_2387_; lean_object* v___x_2389_; uint8_t v_isShared_2390_; uint8_t v_isSharedCheck_2394_; 
lean_dec(v_a_2374_);
v_a_2387_ = lean_ctor_get(v___x_2377_, 0);
v_isSharedCheck_2394_ = !lean_is_exclusive(v___x_2377_);
if (v_isSharedCheck_2394_ == 0)
{
v___x_2389_ = v___x_2377_;
v_isShared_2390_ = v_isSharedCheck_2394_;
goto v_resetjp_2388_;
}
else
{
lean_inc(v_a_2387_);
lean_dec(v___x_2377_);
v___x_2389_ = lean_box(0);
v_isShared_2390_ = v_isSharedCheck_2394_;
goto v_resetjp_2388_;
}
v_resetjp_2388_:
{
lean_object* v___x_2392_; 
if (v_isShared_2390_ == 0)
{
v___x_2392_ = v___x_2389_;
goto v_reusejp_2391_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v_a_2387_);
v___x_2392_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2391_;
}
v_reusejp_2391_:
{
return v___x_2392_;
}
}
}
}
}
else
{
lean_dec_ref(v_args_2328_);
lean_dec_ref(v_f_2327_);
lean_dec(v_fvars_2326_);
return v___x_2338_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp___boxed(lean_object* v_fvars_2395_, lean_object* v_f_2396_, lean_object* v_args_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_){
_start:
{
lean_object* v_res_2406_; 
v_res_2406_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp(v_fvars_2395_, v_f_2396_, v_args_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_, v_a_2404_);
lean_dec(v_a_2404_);
lean_dec_ref(v_a_2403_);
lean_dec(v_a_2402_);
lean_dec_ref(v_a_2401_);
lean_dec(v_a_2400_);
lean_dec(v_a_2399_);
lean_dec_ref(v_a_2398_);
return v_res_2406_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0(lean_object* v_fvars_2407_, lean_object* v_b_2408_, uint8_t v___x_2409_, lean_object* v_mk_2410_, lean_object* v_a_2411_, lean_object* v_x_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_){
_start:
{
lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; 
lean_inc_ref(v_x_2412_);
v___x_2421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2421_, 0, v_x_2412_);
lean_ctor_set(v___x_2421_, 1, v_fvars_2407_);
v___x_2422_ = lean_expr_instantiate1(v_b_2408_, v_x_2412_);
v___x_2423_ = l_Lean_Meta_ExtractLets_extractCore(v___x_2421_, v___x_2422_, v___x_2409_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_, v___y_2419_);
if (lean_obj_tag(v___x_2423_) == 0)
{
uint8_t v_lift_2424_; 
v_lift_2424_ = lean_ctor_get_uint8(v___y_2413_, 10);
if (v_lift_2424_ == 0)
{
lean_object* v_a_2425_; lean_object* v___x_2427_; uint8_t v_isShared_2428_; uint8_t v_isSharedCheck_2437_; 
v_a_2425_ = lean_ctor_get(v___x_2423_, 0);
v_isSharedCheck_2437_ = !lean_is_exclusive(v___x_2423_);
if (v_isSharedCheck_2437_ == 0)
{
v___x_2427_ = v___x_2423_;
v_isShared_2428_ = v_isSharedCheck_2437_;
goto v_resetjp_2426_;
}
else
{
lean_inc(v_a_2425_);
lean_dec(v___x_2423_);
v___x_2427_ = lean_box(0);
v_isShared_2428_ = v_isSharedCheck_2437_;
goto v_resetjp_2426_;
}
v_resetjp_2426_:
{
lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2435_; 
v___x_2429_ = lean_unsigned_to_nat(1u);
v___x_2430_ = lean_mk_empty_array_with_capacity(v___x_2429_);
v___x_2431_ = lean_array_push(v___x_2430_, v_x_2412_);
v___x_2432_ = lean_expr_abstract(v_a_2425_, v___x_2431_);
lean_dec_ref(v___x_2431_);
lean_dec(v_a_2425_);
v___x_2433_ = lean_apply_2(v_mk_2410_, v_a_2411_, v___x_2432_);
if (v_isShared_2428_ == 0)
{
lean_ctor_set(v___x_2427_, 0, v___x_2433_);
v___x_2435_ = v___x_2427_;
goto v_reusejp_2434_;
}
else
{
lean_object* v_reuseFailAlloc_2436_; 
v_reuseFailAlloc_2436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2436_, 0, v___x_2433_);
v___x_2435_ = v_reuseFailAlloc_2436_;
goto v_reusejp_2434_;
}
v_reusejp_2434_:
{
return v___x_2435_;
}
}
}
else
{
lean_object* v_a_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; 
v_a_2438_ = lean_ctor_get(v___x_2423_, 0);
lean_inc(v_a_2438_);
lean_dec_ref_known(v___x_2423_, 1);
v___x_2439_ = l_Lean_Expr_fvarId_x21(v_x_2412_);
v___x_2440_ = l_Lean_Meta_ExtractLets_flushDecls(v___x_2439_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_, v___y_2419_);
if (lean_obj_tag(v___x_2440_) == 0)
{
lean_object* v_a_2441_; lean_object* v___x_2443_; uint8_t v_isShared_2444_; uint8_t v_isSharedCheck_2454_; 
v_a_2441_ = lean_ctor_get(v___x_2440_, 0);
v_isSharedCheck_2454_ = !lean_is_exclusive(v___x_2440_);
if (v_isSharedCheck_2454_ == 0)
{
v___x_2443_ = v___x_2440_;
v_isShared_2444_ = v_isSharedCheck_2454_;
goto v_resetjp_2442_;
}
else
{
lean_inc(v_a_2441_);
lean_dec(v___x_2440_);
v___x_2443_ = lean_box(0);
v_isShared_2444_ = v_isSharedCheck_2454_;
goto v_resetjp_2442_;
}
v_resetjp_2442_:
{
lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2452_; 
v___x_2445_ = l_Lean_Meta_ExtractLets_mkLetDecls(v_a_2441_, v_a_2438_);
lean_dec(v_a_2441_);
v___x_2446_ = lean_unsigned_to_nat(1u);
v___x_2447_ = lean_mk_empty_array_with_capacity(v___x_2446_);
v___x_2448_ = lean_array_push(v___x_2447_, v_x_2412_);
v___x_2449_ = lean_expr_abstract(v___x_2445_, v___x_2448_);
lean_dec_ref(v___x_2448_);
lean_dec_ref(v___x_2445_);
v___x_2450_ = lean_apply_2(v_mk_2410_, v_a_2411_, v___x_2449_);
if (v_isShared_2444_ == 0)
{
lean_ctor_set(v___x_2443_, 0, v___x_2450_);
v___x_2452_ = v___x_2443_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v___x_2450_);
v___x_2452_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
return v___x_2452_;
}
}
}
else
{
lean_object* v_a_2455_; lean_object* v___x_2457_; uint8_t v_isShared_2458_; uint8_t v_isSharedCheck_2462_; 
lean_dec(v_a_2438_);
lean_dec_ref(v_x_2412_);
lean_dec_ref(v_a_2411_);
lean_dec_ref(v_mk_2410_);
v_a_2455_ = lean_ctor_get(v___x_2440_, 0);
v_isSharedCheck_2462_ = !lean_is_exclusive(v___x_2440_);
if (v_isSharedCheck_2462_ == 0)
{
v___x_2457_ = v___x_2440_;
v_isShared_2458_ = v_isSharedCheck_2462_;
goto v_resetjp_2456_;
}
else
{
lean_inc(v_a_2455_);
lean_dec(v___x_2440_);
v___x_2457_ = lean_box(0);
v_isShared_2458_ = v_isSharedCheck_2462_;
goto v_resetjp_2456_;
}
v_resetjp_2456_:
{
lean_object* v___x_2460_; 
if (v_isShared_2458_ == 0)
{
v___x_2460_ = v___x_2457_;
goto v_reusejp_2459_;
}
else
{
lean_object* v_reuseFailAlloc_2461_; 
v_reuseFailAlloc_2461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2461_, 0, v_a_2455_);
v___x_2460_ = v_reuseFailAlloc_2461_;
goto v_reusejp_2459_;
}
v_reusejp_2459_:
{
return v___x_2460_;
}
}
}
}
}
else
{
lean_dec_ref(v_x_2412_);
lean_dec_ref(v_a_2411_);
lean_dec_ref(v_mk_2410_);
return v___x_2423_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0___boxed(lean_object* v_fvars_2463_, lean_object* v_b_2464_, lean_object* v___x_2465_, lean_object* v_mk_2466_, lean_object* v_a_2467_, lean_object* v_x_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_){
_start:
{
uint8_t v___x_42687__boxed_2477_; lean_object* v_res_2478_; 
v___x_42687__boxed_2477_ = lean_unbox(v___x_2465_);
v_res_2478_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0(v_fvars_2463_, v_b_2464_, v___x_42687__boxed_2477_, v_mk_2466_, v_a_2467_, v_x_2468_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_, v___y_2475_);
lean_dec(v___y_2475_);
lean_dec_ref(v___y_2474_);
lean_dec(v___y_2473_);
lean_dec_ref(v___y_2472_);
lean_dec(v___y_2471_);
lean_dec(v___y_2470_);
lean_dec_ref(v___y_2469_);
lean_dec_ref(v_b_2464_);
return v_res_2478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder(lean_object* v_fvars_2479_, lean_object* v_n_2480_, lean_object* v_t_2481_, lean_object* v_b_2482_, uint8_t v_i_2483_, lean_object* v_mk_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_, lean_object* v_a_2490_, lean_object* v_a_2491_){
_start:
{
uint8_t v___x_2493_; lean_object* v___x_2494_; 
v___x_2493_ = 0;
lean_inc(v_fvars_2479_);
v___x_2494_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2479_, v_t_2481_, v___x_2493_, v_a_2485_, v_a_2486_, v_a_2487_, v_a_2488_, v_a_2489_, v_a_2490_, v_a_2491_);
if (lean_obj_tag(v___x_2494_) == 0)
{
uint8_t v_underBinder_2495_; 
v_underBinder_2495_ = lean_ctor_get_uint8(v_a_2485_, 4);
if (v_underBinder_2495_ == 0)
{
lean_object* v_a_2496_; lean_object* v___x_2498_; uint8_t v_isShared_2499_; uint8_t v_isSharedCheck_2504_; 
lean_dec(v_n_2480_);
lean_dec(v_fvars_2479_);
v_a_2496_ = lean_ctor_get(v___x_2494_, 0);
v_isSharedCheck_2504_ = !lean_is_exclusive(v___x_2494_);
if (v_isSharedCheck_2504_ == 0)
{
v___x_2498_ = v___x_2494_;
v_isShared_2499_ = v_isSharedCheck_2504_;
goto v_resetjp_2497_;
}
else
{
lean_inc(v_a_2496_);
lean_dec(v___x_2494_);
v___x_2498_ = lean_box(0);
v_isShared_2499_ = v_isSharedCheck_2504_;
goto v_resetjp_2497_;
}
v_resetjp_2497_:
{
lean_object* v___x_2500_; lean_object* v___x_2502_; 
v___x_2500_ = lean_apply_2(v_mk_2484_, v_a_2496_, v_b_2482_);
if (v_isShared_2499_ == 0)
{
lean_ctor_set(v___x_2498_, 0, v___x_2500_);
v___x_2502_ = v___x_2498_;
goto v_reusejp_2501_;
}
else
{
lean_object* v_reuseFailAlloc_2503_; 
v_reuseFailAlloc_2503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2503_, 0, v___x_2500_);
v___x_2502_ = v_reuseFailAlloc_2503_;
goto v_reusejp_2501_;
}
v_reusejp_2501_:
{
return v___x_2502_;
}
}
}
else
{
lean_object* v_a_2505_; lean_object* v___x_2506_; lean_object* v___f_2507_; uint8_t v___x_2508_; lean_object* v___x_2509_; 
v_a_2505_ = lean_ctor_get(v___x_2494_, 0);
lean_inc_n(v_a_2505_, 2);
lean_dec_ref_known(v___x_2494_, 1);
v___x_2506_ = lean_box(v___x_2493_);
v___f_2507_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0___boxed), 14, 5);
lean_closure_set(v___f_2507_, 0, v_fvars_2479_);
lean_closure_set(v___f_2507_, 1, v_b_2482_);
lean_closure_set(v___f_2507_, 2, v___x_2506_);
lean_closure_set(v___f_2507_, 3, v_mk_2484_);
lean_closure_set(v___f_2507_, 4, v_a_2505_);
v___x_2508_ = 0;
v___x_2509_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_n_2480_, v_i_2483_, v_a_2505_, v___f_2507_, v___x_2508_, v_a_2485_, v_a_2486_, v_a_2487_, v_a_2488_, v_a_2489_, v_a_2490_, v_a_2491_);
return v___x_2509_;
}
}
else
{
lean_dec_ref(v_mk_2484_);
lean_dec_ref(v_b_2482_);
lean_dec(v_n_2480_);
lean_dec(v_fvars_2479_);
return v___x_2494_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed(lean_object* v_fvars_2510_, lean_object* v_n_2511_, lean_object* v_t_2512_, lean_object* v_b_2513_, lean_object* v_i_2514_, lean_object* v_mk_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_){
_start:
{
uint8_t v_i_boxed_2524_; lean_object* v_res_2525_; 
v_i_boxed_2524_ = lean_unbox(v_i_2514_);
v_res_2525_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder(v_fvars_2510_, v_n_2511_, v_t_2512_, v_b_2513_, v_i_boxed_2524_, v_mk_2515_, v_a_2516_, v_a_2517_, v_a_2518_, v_a_2519_, v_a_2520_, v_a_2521_, v_a_2522_);
lean_dec(v_a_2522_);
lean_dec_ref(v_a_2521_);
lean_dec(v_a_2520_);
lean_dec_ref(v_a_2519_);
lean_dec(v_a_2518_);
lean_dec(v_a_2517_);
lean_dec_ref(v_a_2516_);
return v_res_2525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___boxed(lean_object* v_fvars_2526_, lean_object* v_e_2527_, lean_object* v_topLevel_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_){
_start:
{
uint8_t v_topLevel_boxed_2537_; lean_object* v_res_2538_; 
v_topLevel_boxed_2537_ = lean_unbox(v_topLevel_2528_);
v_res_2538_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2526_, v_e_2527_, v_topLevel_boxed_2537_, v_a_2529_, v_a_2530_, v_a_2531_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_);
lean_dec(v_a_2535_);
lean_dec_ref(v_a_2534_);
lean_dec(v_a_2533_);
lean_dec_ref(v_a_2532_);
lean_dec(v_a_2531_);
lean_dec(v_a_2530_);
lean_dec_ref(v_a_2529_);
return v_res_2538_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; 
v___x_2542_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__2));
v___x_2543_ = lean_unsigned_to_nat(27u);
v___x_2544_ = lean_unsigned_to_nat(2054u);
v___x_2545_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__1));
v___x_2546_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__0));
v___x_2547_ = l_mkPanicMessageWithDecl(v___x_2546_, v___x_2545_, v___x_2544_, v___x_2543_, v___x_2542_);
return v___x_2547_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0(uint8_t v_fst_2548_, lean_object* v_fvars_2549_, lean_object* v_b_2550_, uint8_t v___x_2551_, lean_object* v_e_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, uint8_t v_isLet_2555_, uint8_t v_topLevel_2556_, lean_object* v_x_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_){
_start:
{
if (v_fst_2548_ == 0)
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; 
lean_inc_ref(v_x_2557_);
v___x_2566_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2566_, 0, v_x_2557_);
lean_ctor_set(v___x_2566_, 1, v_fvars_2549_);
v___x_2567_ = lean_expr_instantiate1(v_b_2550_, v_x_2557_);
v___x_2568_ = l_Lean_Meta_ExtractLets_extractCore(v___x_2566_, v___x_2567_, v___x_2551_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_, v___y_2562_, v___y_2563_, v___y_2564_);
if (lean_obj_tag(v___x_2568_) == 0)
{
if (lean_obj_tag(v_e_2552_) == 8)
{
lean_object* v_a_2569_; lean_object* v___x_2571_; uint8_t v_isShared_2572_; uint8_t v_isSharedCheck_2606_; 
v_a_2569_ = lean_ctor_get(v___x_2568_, 0);
v_isSharedCheck_2606_ = !lean_is_exclusive(v___x_2568_);
if (v_isSharedCheck_2606_ == 0)
{
v___x_2571_ = v___x_2568_;
v_isShared_2572_ = v_isSharedCheck_2606_;
goto v_resetjp_2570_;
}
else
{
lean_inc(v_a_2569_);
lean_dec(v___x_2568_);
v___x_2571_ = lean_box(0);
v_isShared_2572_ = v_isSharedCheck_2606_;
goto v_resetjp_2570_;
}
v_resetjp_2570_:
{
lean_object* v_declName_2573_; lean_object* v_type_2574_; lean_object* v_value_2575_; lean_object* v_body_2576_; uint8_t v_nondep_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; size_t v___x_2582_; size_t v___x_2583_; uint8_t v___x_2584_; 
v_declName_2573_ = lean_ctor_get(v_e_2552_, 0);
v_type_2574_ = lean_ctor_get(v_e_2552_, 1);
v_value_2575_ = lean_ctor_get(v_e_2552_, 2);
v_body_2576_ = lean_ctor_get(v_e_2552_, 3);
v_nondep_2577_ = lean_ctor_get_uint8(v_e_2552_, sizeof(void*)*4 + 8);
v___x_2578_ = lean_unsigned_to_nat(1u);
v___x_2579_ = lean_mk_empty_array_with_capacity(v___x_2578_);
v___x_2580_ = lean_array_push(v___x_2579_, v_x_2557_);
v___x_2581_ = lean_expr_abstract(v_a_2569_, v___x_2580_);
lean_dec_ref(v___x_2580_);
lean_dec(v_a_2569_);
v___x_2582_ = lean_ptr_addr(v_type_2574_);
v___x_2583_ = lean_ptr_addr(v_a_2553_);
v___x_2584_ = lean_usize_dec_eq(v___x_2582_, v___x_2583_);
if (v___x_2584_ == 0)
{
lean_object* v___x_2585_; lean_object* v___x_2587_; 
lean_inc(v_declName_2573_);
lean_dec_ref_known(v_e_2552_, 4);
v___x_2585_ = l_Lean_Expr_letE___override(v_declName_2573_, v_a_2553_, v_a_2554_, v___x_2581_, v_nondep_2577_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 0, v___x_2585_);
v___x_2587_ = v___x_2571_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2588_; 
v_reuseFailAlloc_2588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2588_, 0, v___x_2585_);
v___x_2587_ = v_reuseFailAlloc_2588_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
return v___x_2587_;
}
}
else
{
size_t v___x_2589_; size_t v___x_2590_; uint8_t v___x_2591_; 
v___x_2589_ = lean_ptr_addr(v_value_2575_);
v___x_2590_ = lean_ptr_addr(v_a_2554_);
v___x_2591_ = lean_usize_dec_eq(v___x_2589_, v___x_2590_);
if (v___x_2591_ == 0)
{
lean_object* v___x_2592_; lean_object* v___x_2594_; 
lean_inc(v_declName_2573_);
lean_dec_ref_known(v_e_2552_, 4);
v___x_2592_ = l_Lean_Expr_letE___override(v_declName_2573_, v_a_2553_, v_a_2554_, v___x_2581_, v_nondep_2577_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 0, v___x_2592_);
v___x_2594_ = v___x_2571_;
goto v_reusejp_2593_;
}
else
{
lean_object* v_reuseFailAlloc_2595_; 
v_reuseFailAlloc_2595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2595_, 0, v___x_2592_);
v___x_2594_ = v_reuseFailAlloc_2595_;
goto v_reusejp_2593_;
}
v_reusejp_2593_:
{
return v___x_2594_;
}
}
else
{
size_t v___x_2596_; size_t v___x_2597_; uint8_t v___x_2598_; 
v___x_2596_ = lean_ptr_addr(v_body_2576_);
v___x_2597_ = lean_ptr_addr(v___x_2581_);
v___x_2598_ = lean_usize_dec_eq(v___x_2596_, v___x_2597_);
if (v___x_2598_ == 0)
{
lean_object* v___x_2599_; lean_object* v___x_2601_; 
lean_inc(v_declName_2573_);
lean_dec_ref_known(v_e_2552_, 4);
v___x_2599_ = l_Lean_Expr_letE___override(v_declName_2573_, v_a_2553_, v_a_2554_, v___x_2581_, v_nondep_2577_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 0, v___x_2599_);
v___x_2601_ = v___x_2571_;
goto v_reusejp_2600_;
}
else
{
lean_object* v_reuseFailAlloc_2602_; 
v_reuseFailAlloc_2602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2602_, 0, v___x_2599_);
v___x_2601_ = v_reuseFailAlloc_2602_;
goto v_reusejp_2600_;
}
v_reusejp_2600_:
{
return v___x_2601_;
}
}
else
{
lean_object* v___x_2604_; 
lean_dec_ref(v___x_2581_);
lean_dec_ref(v_a_2554_);
lean_dec_ref(v_a_2553_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 0, v_e_2552_);
v___x_2604_ = v___x_2571_;
goto v_reusejp_2603_;
}
else
{
lean_object* v_reuseFailAlloc_2605_; 
v_reuseFailAlloc_2605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2605_, 0, v_e_2552_);
v___x_2604_ = v_reuseFailAlloc_2605_;
goto v_reusejp_2603_;
}
v_reusejp_2603_:
{
return v___x_2604_;
}
}
}
}
}
}
else
{
lean_object* v___x_2608_; uint8_t v_isShared_2609_; uint8_t v_isSharedCheck_2615_; 
lean_dec_ref(v_x_2557_);
lean_dec_ref(v_a_2554_);
lean_dec_ref(v_a_2553_);
lean_dec_ref(v_e_2552_);
v_isSharedCheck_2615_ = !lean_is_exclusive(v___x_2568_);
if (v_isSharedCheck_2615_ == 0)
{
lean_object* v_unused_2616_; 
v_unused_2616_ = lean_ctor_get(v___x_2568_, 0);
lean_dec(v_unused_2616_);
v___x_2608_ = v___x_2568_;
v_isShared_2609_ = v_isSharedCheck_2615_;
goto v_resetjp_2607_;
}
else
{
lean_dec(v___x_2568_);
v___x_2608_ = lean_box(0);
v_isShared_2609_ = v_isSharedCheck_2615_;
goto v_resetjp_2607_;
}
v_resetjp_2607_:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2613_; 
v___x_2610_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3);
v___x_2611_ = l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(v___x_2610_);
if (v_isShared_2609_ == 0)
{
lean_ctor_set(v___x_2608_, 0, v___x_2611_);
v___x_2613_ = v___x_2608_;
goto v_reusejp_2612_;
}
else
{
lean_object* v_reuseFailAlloc_2614_; 
v_reuseFailAlloc_2614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2614_, 0, v___x_2611_);
v___x_2613_ = v_reuseFailAlloc_2614_;
goto v_reusejp_2612_;
}
v_reusejp_2612_:
{
return v___x_2613_;
}
}
}
}
else
{
lean_dec_ref(v_x_2557_);
lean_dec_ref(v_a_2554_);
lean_dec_ref(v_a_2553_);
lean_dec_ref(v_e_2552_);
return v___x_2568_;
}
}
else
{
lean_object* v___x_2617_; lean_object* v___x_2618_; 
lean_dec_ref(v_a_2554_);
lean_dec_ref(v_a_2553_);
lean_dec_ref(v_e_2552_);
v___x_2617_ = l_Lean_Expr_fvarId_x21(v_x_2557_);
v___x_2618_ = l_Lean_FVarId_getDecl___redArg(v___x_2617_, v___y_2561_, v___y_2563_, v___y_2564_);
if (lean_obj_tag(v___x_2618_) == 0)
{
lean_object* v_a_2619_; lean_object* v___x_2620_; 
v_a_2619_ = lean_ctor_get(v___x_2618_, 0);
lean_inc(v_a_2619_);
lean_dec_ref_known(v___x_2618_, 1);
v___x_2620_ = l_Lean_Meta_ExtractLets_addDecl___redArg(v_a_2619_, v_isLet_2555_, v___y_2558_, v___y_2560_);
if (lean_obj_tag(v___x_2620_) == 0)
{
lean_object* v___x_2621_; lean_object* v___x_2622_; 
lean_dec_ref_known(v___x_2620_, 1);
v___x_2621_ = lean_expr_instantiate1(v_b_2550_, v_x_2557_);
lean_dec_ref(v_x_2557_);
v___x_2622_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2549_, v___x_2621_, v_topLevel_2556_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_, v___y_2562_, v___y_2563_, v___y_2564_);
return v___x_2622_;
}
else
{
lean_object* v_a_2623_; lean_object* v___x_2625_; uint8_t v_isShared_2626_; uint8_t v_isSharedCheck_2630_; 
lean_dec_ref(v_x_2557_);
lean_dec(v_fvars_2549_);
v_a_2623_ = lean_ctor_get(v___x_2620_, 0);
v_isSharedCheck_2630_ = !lean_is_exclusive(v___x_2620_);
if (v_isSharedCheck_2630_ == 0)
{
v___x_2625_ = v___x_2620_;
v_isShared_2626_ = v_isSharedCheck_2630_;
goto v_resetjp_2624_;
}
else
{
lean_inc(v_a_2623_);
lean_dec(v___x_2620_);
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
else
{
lean_object* v_a_2631_; lean_object* v___x_2633_; uint8_t v_isShared_2634_; uint8_t v_isSharedCheck_2638_; 
lean_dec_ref(v_x_2557_);
lean_dec(v_fvars_2549_);
v_a_2631_ = lean_ctor_get(v___x_2618_, 0);
v_isSharedCheck_2638_ = !lean_is_exclusive(v___x_2618_);
if (v_isSharedCheck_2638_ == 0)
{
v___x_2633_ = v___x_2618_;
v_isShared_2634_ = v_isSharedCheck_2638_;
goto v_resetjp_2632_;
}
else
{
lean_inc(v_a_2631_);
lean_dec(v___x_2618_);
v___x_2633_ = lean_box(0);
v_isShared_2634_ = v_isSharedCheck_2638_;
goto v_resetjp_2632_;
}
v_resetjp_2632_:
{
lean_object* v___x_2636_; 
if (v_isShared_2634_ == 0)
{
v___x_2636_ = v___x_2633_;
goto v_reusejp_2635_;
}
else
{
lean_object* v_reuseFailAlloc_2637_; 
v_reuseFailAlloc_2637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2637_, 0, v_a_2631_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___boxed(lean_object** _args){
lean_object* v_fst_2639_ = _args[0];
lean_object* v_fvars_2640_ = _args[1];
lean_object* v_b_2641_ = _args[2];
lean_object* v___x_2642_ = _args[3];
lean_object* v_e_2643_ = _args[4];
lean_object* v_a_2644_ = _args[5];
lean_object* v_a_2645_ = _args[6];
lean_object* v_isLet_2646_ = _args[7];
lean_object* v_topLevel_2647_ = _args[8];
lean_object* v_x_2648_ = _args[9];
lean_object* v___y_2649_ = _args[10];
lean_object* v___y_2650_ = _args[11];
lean_object* v___y_2651_ = _args[12];
lean_object* v___y_2652_ = _args[13];
lean_object* v___y_2653_ = _args[14];
lean_object* v___y_2654_ = _args[15];
lean_object* v___y_2655_ = _args[16];
lean_object* v___y_2656_ = _args[17];
_start:
{
uint8_t v_fst_42832__boxed_2657_; uint8_t v___x_42833__boxed_2658_; uint8_t v_isLet_boxed_2659_; uint8_t v_topLevel_boxed_2660_; lean_object* v_res_2661_; 
v_fst_42832__boxed_2657_ = lean_unbox(v_fst_2639_);
v___x_42833__boxed_2658_ = lean_unbox(v___x_2642_);
v_isLet_boxed_2659_ = lean_unbox(v_isLet_2646_);
v_topLevel_boxed_2660_ = lean_unbox(v_topLevel_2647_);
v_res_2661_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0(v_fst_42832__boxed_2657_, v_fvars_2640_, v_b_2641_, v___x_42833__boxed_2658_, v_e_2643_, v_a_2644_, v_a_2645_, v_isLet_boxed_2659_, v_topLevel_boxed_2660_, v_x_2648_, v___y_2649_, v___y_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_, v___y_2655_);
lean_dec(v___y_2655_);
lean_dec_ref(v___y_2654_);
lean_dec(v___y_2653_);
lean_dec_ref(v___y_2652_);
lean_dec(v___y_2651_);
lean_dec(v___y_2650_);
lean_dec_ref(v___y_2649_);
lean_dec_ref(v_b_2641_);
return v_res_2661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(lean_object* v_fvars_2662_, lean_object* v_e_2663_, uint8_t v_isLet_2664_, lean_object* v_n_2665_, lean_object* v_t_2666_, lean_object* v_v_2667_, lean_object* v_b_2668_, uint8_t v_topLevel_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_, lean_object* v_a_2675_, lean_object* v_a_2676_){
_start:
{
lean_object* v___y_2679_; lean_object* v___y_2680_; lean_object* v___y_2681_; lean_object* v___y_2682_; lean_object* v___y_2683_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2686_; uint8_t v___x_2692_; lean_object* v___x_2693_; 
v___x_2692_ = 0;
lean_inc(v_fvars_2662_);
v___x_2693_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2662_, v_t_2666_, v___x_2692_, v_a_2670_, v_a_2671_, v_a_2672_, v_a_2673_, v_a_2674_, v_a_2675_, v_a_2676_);
if (lean_obj_tag(v___x_2693_) == 0)
{
lean_object* v_a_2694_; lean_object* v___x_2695_; 
v_a_2694_ = lean_ctor_get(v___x_2693_, 0);
lean_inc(v_a_2694_);
lean_dec_ref_known(v___x_2693_, 1);
lean_inc(v_fvars_2662_);
v___x_2695_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2662_, v_v_2667_, v___x_2692_, v_a_2670_, v_a_2671_, v_a_2672_, v_a_2673_, v_a_2674_, v_a_2675_, v_a_2676_);
if (lean_obj_tag(v___x_2695_) == 0)
{
lean_object* v_a_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2807_; 
v_a_2696_ = lean_ctor_get(v___x_2695_, 0);
v_isSharedCheck_2807_ = !lean_is_exclusive(v___x_2695_);
if (v_isSharedCheck_2807_ == 0)
{
v___x_2698_ = v___x_2695_;
v_isShared_2699_ = v_isSharedCheck_2807_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_a_2696_);
lean_dec(v___x_2695_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2807_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
lean_object* v___y_2736_; lean_object* v___y_2737_; lean_object* v___y_2738_; lean_object* v___y_2739_; lean_object* v___y_2740_; lean_object* v___y_2741_; lean_object* v___y_2742_; lean_object* v___y_2743_; lean_object* v___y_2744_; uint8_t v_descend_2747_; uint8_t v_underBinder_2748_; uint8_t v_usedOnly_2749_; uint8_t v_merge_2750_; uint8_t v_lift_2751_; lean_object* v___y_2753_; lean_object* v___y_2754_; lean_object* v___y_2755_; lean_object* v___y_2756_; lean_object* v___y_2757_; lean_object* v___y_2758_; lean_object* v___y_2759_; lean_object* v___y_2760_; lean_object* v___y_2761_; uint8_t v___y_2763_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; uint8_t v___y_2789_; 
v_descend_2747_ = lean_ctor_get_uint8(v_a_2670_, 3);
v_underBinder_2748_ = lean_ctor_get_uint8(v_a_2670_, 4);
v_usedOnly_2749_ = lean_ctor_get_uint8(v_a_2670_, 5);
v_merge_2750_ = lean_ctor_get_uint8(v_a_2670_, 6);
v_lift_2751_ = lean_ctor_get_uint8(v_a_2670_, 10);
if (v_usedOnly_2749_ == 0)
{
v___y_2789_ = v___x_2692_;
goto v___jp_2788_;
}
else
{
uint8_t v___x_2805_; 
v___x_2805_ = l_Lean_Expr_hasLooseBVars(v_b_2668_);
if (v___x_2805_ == 0)
{
lean_object* v___x_2806_; 
lean_del_object(v___x_2698_);
lean_dec(v_a_2696_);
lean_dec(v_a_2694_);
lean_dec(v_n_2665_);
lean_dec_ref(v_e_2663_);
v___x_2806_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2662_, v_b_2668_, v_topLevel_2669_, v_a_2670_, v_a_2671_, v_a_2672_, v_a_2673_, v_a_2674_, v_a_2675_, v_a_2676_);
return v___x_2806_;
}
else
{
v___y_2789_ = v___x_2692_;
goto v___jp_2788_;
}
}
v___jp_2700_:
{
if (lean_obj_tag(v_e_2663_) == 8)
{
lean_object* v_declName_2701_; lean_object* v_type_2702_; lean_object* v_value_2703_; lean_object* v_body_2704_; uint8_t v_nondep_2705_; size_t v___x_2706_; size_t v___x_2707_; uint8_t v___x_2708_; 
v_declName_2701_ = lean_ctor_get(v_e_2663_, 0);
v_type_2702_ = lean_ctor_get(v_e_2663_, 1);
v_value_2703_ = lean_ctor_get(v_e_2663_, 2);
v_body_2704_ = lean_ctor_get(v_e_2663_, 3);
v_nondep_2705_ = lean_ctor_get_uint8(v_e_2663_, sizeof(void*)*4 + 8);
v___x_2706_ = lean_ptr_addr(v_type_2702_);
v___x_2707_ = lean_ptr_addr(v_a_2694_);
v___x_2708_ = lean_usize_dec_eq(v___x_2706_, v___x_2707_);
if (v___x_2708_ == 0)
{
lean_object* v___x_2709_; lean_object* v___x_2711_; 
lean_inc(v_declName_2701_);
lean_dec_ref_known(v_e_2663_, 4);
v___x_2709_ = l_Lean_Expr_letE___override(v_declName_2701_, v_a_2694_, v_a_2696_, v_b_2668_, v_nondep_2705_);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 0, v___x_2709_);
v___x_2711_ = v___x_2698_;
goto v_reusejp_2710_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v___x_2709_);
v___x_2711_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2710_;
}
v_reusejp_2710_:
{
return v___x_2711_;
}
}
else
{
size_t v___x_2713_; size_t v___x_2714_; uint8_t v___x_2715_; 
v___x_2713_ = lean_ptr_addr(v_value_2703_);
v___x_2714_ = lean_ptr_addr(v_a_2696_);
v___x_2715_ = lean_usize_dec_eq(v___x_2713_, v___x_2714_);
if (v___x_2715_ == 0)
{
lean_object* v___x_2716_; lean_object* v___x_2718_; 
lean_inc(v_declName_2701_);
lean_dec_ref_known(v_e_2663_, 4);
v___x_2716_ = l_Lean_Expr_letE___override(v_declName_2701_, v_a_2694_, v_a_2696_, v_b_2668_, v_nondep_2705_);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 0, v___x_2716_);
v___x_2718_ = v___x_2698_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v___x_2716_);
v___x_2718_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
return v___x_2718_;
}
}
else
{
size_t v___x_2720_; size_t v___x_2721_; uint8_t v___x_2722_; 
v___x_2720_ = lean_ptr_addr(v_body_2704_);
v___x_2721_ = lean_ptr_addr(v_b_2668_);
v___x_2722_ = lean_usize_dec_eq(v___x_2720_, v___x_2721_);
if (v___x_2722_ == 0)
{
lean_object* v___x_2723_; lean_object* v___x_2725_; 
lean_inc(v_declName_2701_);
lean_dec_ref_known(v_e_2663_, 4);
v___x_2723_ = l_Lean_Expr_letE___override(v_declName_2701_, v_a_2694_, v_a_2696_, v_b_2668_, v_nondep_2705_);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 0, v___x_2723_);
v___x_2725_ = v___x_2698_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2726_; 
v_reuseFailAlloc_2726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2726_, 0, v___x_2723_);
v___x_2725_ = v_reuseFailAlloc_2726_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
return v___x_2725_;
}
}
else
{
lean_object* v___x_2728_; 
lean_dec(v_a_2696_);
lean_dec(v_a_2694_);
lean_dec_ref(v_b_2668_);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 0, v_e_2663_);
v___x_2728_ = v___x_2698_;
goto v_reusejp_2727_;
}
else
{
lean_object* v_reuseFailAlloc_2729_; 
v_reuseFailAlloc_2729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2729_, 0, v_e_2663_);
v___x_2728_ = v_reuseFailAlloc_2729_;
goto v_reusejp_2727_;
}
v_reusejp_2727_:
{
return v___x_2728_;
}
}
}
}
}
else
{
lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2733_; 
lean_dec(v_a_2696_);
lean_dec(v_a_2694_);
lean_dec_ref(v_b_2668_);
lean_dec_ref(v_e_2663_);
v___x_2730_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3);
v___x_2731_ = l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(v___x_2730_);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 0, v___x_2731_);
v___x_2733_ = v___x_2698_;
goto v_reusejp_2732_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v___x_2731_);
v___x_2733_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2732_;
}
v_reusejp_2732_:
{
return v___x_2733_;
}
}
}
v___jp_2735_:
{
uint8_t v___x_2745_; lean_object* v___x_2746_; 
v___x_2745_ = 0;
v___x_2746_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v___y_2741_, v_a_2694_, v_a_2696_, v___y_2738_, v___x_2692_, v___x_2745_, v___y_2743_, v___y_2737_, v___y_2740_, v___y_2742_, v___y_2736_, v___y_2739_, v___y_2744_);
return v___x_2746_;
}
v___jp_2752_:
{
if (v_underBinder_2748_ == 0)
{
lean_dec(v___y_2757_);
lean_dec_ref(v___y_2755_);
goto v___jp_2700_;
}
else
{
if (v_descend_2747_ == 0)
{
lean_dec(v___y_2757_);
lean_dec_ref(v___y_2755_);
goto v___jp_2700_;
}
else
{
lean_del_object(v___x_2698_);
lean_dec_ref(v_b_2668_);
lean_dec_ref(v_e_2663_);
v___y_2736_ = v___y_2754_;
v___y_2737_ = v___y_2753_;
v___y_2738_ = v___y_2755_;
v___y_2739_ = v___y_2756_;
v___y_2740_ = v___y_2758_;
v___y_2741_ = v___y_2757_;
v___y_2742_ = v___y_2759_;
v___y_2743_ = v___y_2760_;
v___y_2744_ = v___y_2761_;
goto v___jp_2735_;
}
}
}
v___jp_2762_:
{
lean_object* v___x_2771_; 
lean_inc(v_a_2696_);
lean_inc(v_a_2694_);
v___x_2771_ = l_Lean_Meta_ExtractLets_isExtractableLet___redArg(v_fvars_2662_, v_n_2665_, v_a_2694_, v_a_2696_, v___y_2764_, v___y_2766_, v___y_2769_, v___y_2770_);
if (lean_obj_tag(v___x_2771_) == 0)
{
lean_object* v_a_2772_; lean_object* v_fst_2773_; lean_object* v_snd_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___f_2778_; uint8_t v___x_2779_; 
v_a_2772_ = lean_ctor_get(v___x_2771_, 0);
lean_inc(v_a_2772_);
lean_dec_ref_known(v___x_2771_, 1);
v_fst_2773_ = lean_ctor_get(v_a_2772_, 0);
lean_inc_n(v_fst_2773_, 2);
v_snd_2774_ = lean_ctor_get(v_a_2772_, 1);
lean_inc(v_snd_2774_);
lean_dec(v_a_2772_);
v___x_2775_ = lean_box(v___x_2692_);
v___x_2776_ = lean_box(v_isLet_2664_);
v___x_2777_ = lean_box(v_topLevel_2669_);
lean_inc(v_a_2696_);
lean_inc(v_a_2694_);
lean_inc_ref(v_e_2663_);
lean_inc_ref(v_b_2668_);
v___f_2778_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___boxed), 18, 9);
lean_closure_set(v___f_2778_, 0, v_fst_2773_);
lean_closure_set(v___f_2778_, 1, v_fvars_2662_);
lean_closure_set(v___f_2778_, 2, v_b_2668_);
lean_closure_set(v___f_2778_, 3, v___x_2775_);
lean_closure_set(v___f_2778_, 4, v_e_2663_);
lean_closure_set(v___f_2778_, 5, v_a_2694_);
lean_closure_set(v___f_2778_, 6, v_a_2696_);
lean_closure_set(v___f_2778_, 7, v___x_2776_);
lean_closure_set(v___f_2778_, 8, v___x_2777_);
v___x_2779_ = lean_unbox(v_fst_2773_);
lean_dec(v_fst_2773_);
if (v___x_2779_ == 0)
{
v___y_2753_ = v___y_2765_;
v___y_2754_ = v___y_2768_;
v___y_2755_ = v___f_2778_;
v___y_2756_ = v___y_2769_;
v___y_2757_ = v_snd_2774_;
v___y_2758_ = v___y_2766_;
v___y_2759_ = v___y_2767_;
v___y_2760_ = v___y_2764_;
v___y_2761_ = v___y_2770_;
goto v___jp_2752_;
}
else
{
if (v___y_2763_ == 0)
{
lean_del_object(v___x_2698_);
lean_dec_ref(v_b_2668_);
lean_dec_ref(v_e_2663_);
v___y_2736_ = v___y_2768_;
v___y_2737_ = v___y_2765_;
v___y_2738_ = v___f_2778_;
v___y_2739_ = v___y_2769_;
v___y_2740_ = v___y_2766_;
v___y_2741_ = v_snd_2774_;
v___y_2742_ = v___y_2767_;
v___y_2743_ = v___y_2764_;
v___y_2744_ = v___y_2770_;
goto v___jp_2735_;
}
else
{
v___y_2753_ = v___y_2765_;
v___y_2754_ = v___y_2768_;
v___y_2755_ = v___f_2778_;
v___y_2756_ = v___y_2769_;
v___y_2757_ = v_snd_2774_;
v___y_2758_ = v___y_2766_;
v___y_2759_ = v___y_2767_;
v___y_2760_ = v___y_2764_;
v___y_2761_ = v___y_2770_;
goto v___jp_2752_;
}
}
}
else
{
lean_object* v_a_2780_; lean_object* v___x_2782_; uint8_t v_isShared_2783_; uint8_t v_isSharedCheck_2787_; 
lean_del_object(v___x_2698_);
lean_dec(v_a_2696_);
lean_dec(v_a_2694_);
lean_dec_ref(v_b_2668_);
lean_dec_ref(v_e_2663_);
lean_dec(v_fvars_2662_);
v_a_2780_ = lean_ctor_get(v___x_2771_, 0);
v_isSharedCheck_2787_ = !lean_is_exclusive(v___x_2771_);
if (v_isSharedCheck_2787_ == 0)
{
v___x_2782_ = v___x_2771_;
v_isShared_2783_ = v_isSharedCheck_2787_;
goto v_resetjp_2781_;
}
else
{
lean_inc(v_a_2780_);
lean_dec(v___x_2771_);
v___x_2782_ = lean_box(0);
v_isShared_2783_ = v_isSharedCheck_2787_;
goto v_resetjp_2781_;
}
v_resetjp_2781_:
{
lean_object* v___x_2785_; 
if (v_isShared_2783_ == 0)
{
v___x_2785_ = v___x_2782_;
goto v_reusejp_2784_;
}
else
{
lean_object* v_reuseFailAlloc_2786_; 
v_reuseFailAlloc_2786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2786_, 0, v_a_2780_);
v___x_2785_ = v_reuseFailAlloc_2786_;
goto v_reusejp_2784_;
}
v_reusejp_2784_:
{
return v___x_2785_;
}
}
}
}
v___jp_2788_:
{
if (v_merge_2750_ == 0)
{
v___y_2763_ = v___y_2789_;
v___y_2764_ = v_a_2670_;
v___y_2765_ = v_a_2671_;
v___y_2766_ = v_a_2672_;
v___y_2767_ = v_a_2673_;
v___y_2768_ = v_a_2674_;
v___y_2769_ = v_a_2675_;
v___y_2770_ = v_a_2676_;
goto v___jp_2762_;
}
else
{
lean_object* v___x_2790_; lean_object* v_valueMap_2791_; lean_object* v___x_2792_; 
v___x_2790_ = lean_st_ref_get(v_a_2672_);
v_valueMap_2791_ = lean_ctor_get(v___x_2790_, 2);
lean_inc_ref(v_valueMap_2791_);
lean_dec(v___x_2790_);
v___x_2792_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_valueMap_2791_, v_a_2696_);
lean_dec_ref(v_valueMap_2791_);
if (lean_obj_tag(v___x_2792_) == 0)
{
v___y_2763_ = v___y_2789_;
v___y_2764_ = v_a_2670_;
v___y_2765_ = v_a_2671_;
v___y_2766_ = v_a_2672_;
v___y_2767_ = v_a_2673_;
v___y_2768_ = v_a_2674_;
v___y_2769_ = v_a_2675_;
v___y_2770_ = v_a_2676_;
goto v___jp_2762_;
}
else
{
lean_del_object(v___x_2698_);
lean_dec(v_a_2696_);
lean_dec(v_a_2694_);
lean_dec(v_n_2665_);
lean_dec_ref(v_e_2663_);
if (v_isLet_2664_ == 0)
{
lean_object* v_val_2793_; 
v_val_2793_ = lean_ctor_get(v___x_2792_, 0);
lean_inc(v_val_2793_);
lean_dec_ref_known(v___x_2792_, 1);
v___y_2679_ = v_val_2793_;
v___y_2680_ = v_a_2670_;
v___y_2681_ = v_a_2671_;
v___y_2682_ = v_a_2672_;
v___y_2683_ = v_a_2673_;
v___y_2684_ = v_a_2674_;
v___y_2685_ = v_a_2675_;
v___y_2686_ = v_a_2676_;
goto v___jp_2678_;
}
else
{
if (v_lift_2751_ == 0)
{
lean_object* v_val_2794_; 
v_val_2794_ = lean_ctor_get(v___x_2792_, 0);
lean_inc(v_val_2794_);
lean_dec_ref_known(v___x_2792_, 1);
v___y_2679_ = v_val_2794_;
v___y_2680_ = v_a_2670_;
v___y_2681_ = v_a_2671_;
v___y_2682_ = v_a_2672_;
v___y_2683_ = v_a_2673_;
v___y_2684_ = v_a_2674_;
v___y_2685_ = v_a_2675_;
v___y_2686_ = v_a_2676_;
goto v___jp_2678_;
}
else
{
lean_object* v_val_2795_; lean_object* v___x_2796_; 
v_val_2795_ = lean_ctor_get(v___x_2792_, 0);
lean_inc(v_val_2795_);
lean_dec_ref_known(v___x_2792_, 1);
v___x_2796_ = l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_val_2795_, v_a_2672_);
if (lean_obj_tag(v___x_2796_) == 0)
{
lean_dec_ref_known(v___x_2796_, 1);
v___y_2679_ = v_val_2795_;
v___y_2680_ = v_a_2670_;
v___y_2681_ = v_a_2671_;
v___y_2682_ = v_a_2672_;
v___y_2683_ = v_a_2673_;
v___y_2684_ = v_a_2674_;
v___y_2685_ = v_a_2675_;
v___y_2686_ = v_a_2676_;
goto v___jp_2678_;
}
else
{
lean_object* v_a_2797_; lean_object* v___x_2799_; uint8_t v_isShared_2800_; uint8_t v_isSharedCheck_2804_; 
lean_dec(v_val_2795_);
lean_dec_ref(v_b_2668_);
lean_dec(v_fvars_2662_);
v_a_2797_ = lean_ctor_get(v___x_2796_, 0);
v_isSharedCheck_2804_ = !lean_is_exclusive(v___x_2796_);
if (v_isSharedCheck_2804_ == 0)
{
v___x_2799_ = v___x_2796_;
v_isShared_2800_ = v_isSharedCheck_2804_;
goto v_resetjp_2798_;
}
else
{
lean_inc(v_a_2797_);
lean_dec(v___x_2796_);
v___x_2799_ = lean_box(0);
v_isShared_2800_ = v_isSharedCheck_2804_;
goto v_resetjp_2798_;
}
v_resetjp_2798_:
{
lean_object* v___x_2802_; 
if (v_isShared_2800_ == 0)
{
v___x_2802_ = v___x_2799_;
goto v_reusejp_2801_;
}
else
{
lean_object* v_reuseFailAlloc_2803_; 
v_reuseFailAlloc_2803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2803_, 0, v_a_2797_);
v___x_2802_ = v_reuseFailAlloc_2803_;
goto v_reusejp_2801_;
}
v_reusejp_2801_:
{
return v___x_2802_;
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
lean_dec(v_a_2694_);
lean_dec_ref(v_b_2668_);
lean_dec(v_n_2665_);
lean_dec_ref(v_e_2663_);
lean_dec(v_fvars_2662_);
return v___x_2695_;
}
}
else
{
lean_dec_ref(v_b_2668_);
lean_dec_ref(v_v_2667_);
lean_dec(v_n_2665_);
lean_dec_ref(v_e_2663_);
lean_dec(v_fvars_2662_);
return v___x_2693_;
}
v___jp_2678_:
{
lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; 
lean_inc(v___y_2679_);
v___x_2687_ = l_Lean_Expr_fvar___override(v___y_2679_);
v___x_2688_ = lean_expr_instantiate1(v_b_2668_, v___x_2687_);
lean_dec_ref(v___x_2687_);
lean_dec_ref(v_b_2668_);
v___x_2689_ = lean_box(v_topLevel_2669_);
v___x_2690_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___boxed), 11, 3);
lean_closure_set(v___x_2690_, 0, v_fvars_2662_);
lean_closure_set(v___x_2690_, 1, v___x_2688_);
lean_closure_set(v___x_2690_, 2, v___x_2689_);
v___x_2691_ = l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v___y_2679_, v___x_2690_, v___y_2680_, v___y_2681_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_, v___y_2686_);
lean_dec(v___y_2679_);
return v___x_2691_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__2___boxed(lean_object* v_fvars_2808_, lean_object* v_struct_2809_, lean_object* v___y_2810_, lean_object* v_typeName_2811_, lean_object* v_idx_2812_, lean_object* v_e_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_){
_start:
{
uint8_t v___y_42608__boxed_2822_; lean_object* v_res_2823_; 
v___y_42608__boxed_2822_ = lean_unbox(v___y_2810_);
v_res_2823_ = l_Lean_Meta_ExtractLets_extractCore___lam__2(v_fvars_2808_, v_struct_2809_, v___y_42608__boxed_2822_, v_typeName_2811_, v_idx_2812_, v_e_2813_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, v___y_2818_, v___y_2819_, v___y_2820_);
lean_dec(v___y_2820_);
lean_dec_ref(v___y_2819_);
lean_dec(v___y_2818_);
lean_dec_ref(v___y_2817_);
lean_dec(v___y_2816_);
lean_dec(v___y_2815_);
lean_dec_ref(v___y_2814_);
return v_res_2823_;
}
}
static lean_object* _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4(void){
_start:
{
lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; 
v___x_2827_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__3));
v___x_2828_ = lean_unsigned_to_nat(75u);
v___x_2829_ = lean_unsigned_to_nat(229u);
v___x_2830_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__2));
v___x_2831_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__1));
v___x_2832_ = l_mkPanicMessageWithDecl(v___x_2831_, v___x_2830_, v___x_2829_, v___x_2828_, v___x_2827_);
return v___x_2832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3(uint8_t v_descend_2833_, lean_object* v_e_2834_, lean_object* v_fvars_2835_, uint8_t v___x_2836_, uint8_t v_topLevel_2837_, uint8_t v___y_2838_, lean_object* v_____r_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_){
_start:
{
lean_object* v_k_2849_; 
switch(lean_obj_tag(v_e_2834_))
{
case 5:
{
lean_object* v___x_2852_; lean_object* v_dummy_2853_; lean_object* v_nargs_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; 
v___x_2852_ = l_Lean_Expr_getAppFn(v_e_2834_);
v_dummy_2853_ = lean_obj_once(&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0, &l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0_once, _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0);
v_nargs_2854_ = l_Lean_Expr_getAppNumArgs(v_e_2834_);
lean_inc(v_nargs_2854_);
v___x_2855_ = lean_mk_array(v_nargs_2854_, v_dummy_2853_);
v___x_2856_ = lean_unsigned_to_nat(1u);
v___x_2857_ = lean_nat_sub(v_nargs_2854_, v___x_2856_);
lean_dec(v_nargs_2854_);
lean_inc_ref(v_e_2834_);
v___x_2858_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_2834_, v___x_2855_, v___x_2857_);
v___x_2859_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp___boxed), 11, 3);
lean_closure_set(v___x_2859_, 0, v_fvars_2835_);
lean_closure_set(v___x_2859_, 1, v___x_2852_);
lean_closure_set(v___x_2859_, 2, v___x_2858_);
v_k_2849_ = v___x_2859_;
goto v___jp_2848_;
}
case 6:
{
lean_object* v_binderName_2860_; lean_object* v_binderType_2861_; lean_object* v_body_2862_; uint8_t v_binderInfo_2863_; lean_object* v___x_2864_; lean_object* v___f_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; 
v_binderName_2860_ = lean_ctor_get(v_e_2834_, 0);
v_binderType_2861_ = lean_ctor_get(v_e_2834_, 1);
v_body_2862_ = lean_ctor_get(v_e_2834_, 2);
v_binderInfo_2863_ = lean_ctor_get_uint8(v_e_2834_, sizeof(void*)*3 + 8);
v___x_2864_ = lean_box(v_binderInfo_2863_);
lean_inc_ref(v_e_2834_);
lean_inc_ref_n(v_body_2862_, 2);
lean_inc_n(v_binderName_2860_, 2);
lean_inc_ref_n(v_binderType_2861_, 2);
v___f_2865_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__0___boxed), 7, 5);
lean_closure_set(v___f_2865_, 0, v_binderType_2861_);
lean_closure_set(v___f_2865_, 1, v_binderName_2860_);
lean_closure_set(v___f_2865_, 2, v___x_2864_);
lean_closure_set(v___f_2865_, 3, v_body_2862_);
lean_closure_set(v___f_2865_, 4, v_e_2834_);
v___x_2866_ = lean_box(v_binderInfo_2863_);
v___x_2867_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed), 14, 6);
lean_closure_set(v___x_2867_, 0, v_fvars_2835_);
lean_closure_set(v___x_2867_, 1, v_binderName_2860_);
lean_closure_set(v___x_2867_, 2, v_binderType_2861_);
lean_closure_set(v___x_2867_, 3, v_body_2862_);
lean_closure_set(v___x_2867_, 4, v___x_2866_);
lean_closure_set(v___x_2867_, 5, v___f_2865_);
v_k_2849_ = v___x_2867_;
goto v___jp_2848_;
}
case 7:
{
lean_object* v_binderName_2868_; lean_object* v_binderType_2869_; lean_object* v_body_2870_; uint8_t v_binderInfo_2871_; lean_object* v___x_2872_; lean_object* v___f_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; 
v_binderName_2868_ = lean_ctor_get(v_e_2834_, 0);
v_binderType_2869_ = lean_ctor_get(v_e_2834_, 1);
v_body_2870_ = lean_ctor_get(v_e_2834_, 2);
v_binderInfo_2871_ = lean_ctor_get_uint8(v_e_2834_, sizeof(void*)*3 + 8);
v___x_2872_ = lean_box(v_binderInfo_2871_);
lean_inc_ref(v_e_2834_);
lean_inc_ref_n(v_body_2870_, 2);
lean_inc_n(v_binderName_2868_, 2);
lean_inc_ref_n(v_binderType_2869_, 2);
v___f_2873_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__1___boxed), 7, 5);
lean_closure_set(v___f_2873_, 0, v_binderType_2869_);
lean_closure_set(v___f_2873_, 1, v_binderName_2868_);
lean_closure_set(v___f_2873_, 2, v___x_2872_);
lean_closure_set(v___f_2873_, 3, v_body_2870_);
lean_closure_set(v___f_2873_, 4, v_e_2834_);
v___x_2874_ = lean_box(v_binderInfo_2871_);
v___x_2875_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed), 14, 6);
lean_closure_set(v___x_2875_, 0, v_fvars_2835_);
lean_closure_set(v___x_2875_, 1, v_binderName_2868_);
lean_closure_set(v___x_2875_, 2, v_binderType_2869_);
lean_closure_set(v___x_2875_, 3, v_body_2870_);
lean_closure_set(v___x_2875_, 4, v___x_2874_);
lean_closure_set(v___x_2875_, 5, v___f_2873_);
v_k_2849_ = v___x_2875_;
goto v___jp_2848_;
}
case 8:
{
uint8_t v_nondep_2876_; 
v_nondep_2876_ = lean_ctor_get_uint8(v_e_2834_, sizeof(void*)*4 + 8);
if (v_nondep_2876_ == 0)
{
lean_object* v_declName_2877_; lean_object* v_type_2878_; lean_object* v_value_2879_; lean_object* v_body_2880_; lean_object* v___x_2881_; 
v_declName_2877_ = lean_ctor_get(v_e_2834_, 0);
lean_inc(v_declName_2877_);
v_type_2878_ = lean_ctor_get(v_e_2834_, 1);
lean_inc_ref(v_type_2878_);
v_value_2879_ = lean_ctor_get(v_e_2834_, 2);
lean_inc_ref(v_value_2879_);
v_body_2880_ = lean_ctor_get(v_e_2834_, 3);
lean_inc_ref(v_body_2880_);
v___x_2881_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_2835_, v_e_2834_, v___x_2836_, v_declName_2877_, v_type_2878_, v_value_2879_, v_body_2880_, v_topLevel_2837_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_, v___y_2846_);
return v___x_2881_;
}
else
{
lean_object* v_declName_2882_; lean_object* v_type_2883_; lean_object* v_value_2884_; lean_object* v_body_2885_; lean_object* v___x_2886_; 
v_declName_2882_ = lean_ctor_get(v_e_2834_, 0);
lean_inc(v_declName_2882_);
v_type_2883_ = lean_ctor_get(v_e_2834_, 1);
lean_inc_ref(v_type_2883_);
v_value_2884_ = lean_ctor_get(v_e_2834_, 2);
lean_inc_ref(v_value_2884_);
v_body_2885_ = lean_ctor_get(v_e_2834_, 3);
lean_inc_ref(v_body_2885_);
v___x_2886_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_2835_, v_e_2834_, v___y_2838_, v_declName_2882_, v_type_2883_, v_value_2884_, v_body_2885_, v_topLevel_2837_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_, v___y_2846_);
return v___x_2886_;
}
}
case 10:
{
lean_object* v_data_2887_; lean_object* v_expr_2888_; lean_object* v___x_2889_; 
v_data_2887_ = lean_ctor_get(v_e_2834_, 0);
v_expr_2888_ = lean_ctor_get(v_e_2834_, 1);
lean_inc_ref(v_expr_2888_);
v___x_2889_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2835_, v_expr_2888_, v_topLevel_2837_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_, v___y_2846_);
if (lean_obj_tag(v___x_2889_) == 0)
{
lean_object* v_a_2890_; lean_object* v___x_2892_; uint8_t v_isShared_2893_; uint8_t v_isSharedCheck_2904_; 
v_a_2890_ = lean_ctor_get(v___x_2889_, 0);
v_isSharedCheck_2904_ = !lean_is_exclusive(v___x_2889_);
if (v_isSharedCheck_2904_ == 0)
{
v___x_2892_ = v___x_2889_;
v_isShared_2893_ = v_isSharedCheck_2904_;
goto v_resetjp_2891_;
}
else
{
lean_inc(v_a_2890_);
lean_dec(v___x_2889_);
v___x_2892_ = lean_box(0);
v_isShared_2893_ = v_isSharedCheck_2904_;
goto v_resetjp_2891_;
}
v_resetjp_2891_:
{
size_t v___x_2894_; size_t v___x_2895_; uint8_t v___x_2896_; 
v___x_2894_ = lean_ptr_addr(v_expr_2888_);
v___x_2895_ = lean_ptr_addr(v_a_2890_);
v___x_2896_ = lean_usize_dec_eq(v___x_2894_, v___x_2895_);
if (v___x_2896_ == 0)
{
lean_object* v___x_2897_; lean_object* v___x_2899_; 
lean_inc(v_data_2887_);
lean_dec_ref_known(v_e_2834_, 2);
v___x_2897_ = l_Lean_Expr_mdata___override(v_data_2887_, v_a_2890_);
if (v_isShared_2893_ == 0)
{
lean_ctor_set(v___x_2892_, 0, v___x_2897_);
v___x_2899_ = v___x_2892_;
goto v_reusejp_2898_;
}
else
{
lean_object* v_reuseFailAlloc_2900_; 
v_reuseFailAlloc_2900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2900_, 0, v___x_2897_);
v___x_2899_ = v_reuseFailAlloc_2900_;
goto v_reusejp_2898_;
}
v_reusejp_2898_:
{
return v___x_2899_;
}
}
else
{
lean_object* v___x_2902_; 
lean_dec(v_a_2890_);
if (v_isShared_2893_ == 0)
{
lean_ctor_set(v___x_2892_, 0, v_e_2834_);
v___x_2902_ = v___x_2892_;
goto v_reusejp_2901_;
}
else
{
lean_object* v_reuseFailAlloc_2903_; 
v_reuseFailAlloc_2903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2903_, 0, v_e_2834_);
v___x_2902_ = v_reuseFailAlloc_2903_;
goto v_reusejp_2901_;
}
v_reusejp_2901_:
{
return v___x_2902_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_2834_, 2);
return v___x_2889_;
}
}
case 11:
{
lean_object* v_typeName_2905_; lean_object* v_idx_2906_; lean_object* v_struct_2907_; lean_object* v___x_2908_; lean_object* v___f_2909_; 
v_typeName_2905_ = lean_ctor_get(v_e_2834_, 0);
v_idx_2906_ = lean_ctor_get(v_e_2834_, 1);
v_struct_2907_ = lean_ctor_get(v_e_2834_, 2);
v___x_2908_ = lean_box(v___y_2838_);
lean_inc_ref(v_e_2834_);
lean_inc(v_idx_2906_);
lean_inc(v_typeName_2905_);
lean_inc_ref(v_struct_2907_);
v___f_2909_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__2___boxed), 14, 6);
lean_closure_set(v___f_2909_, 0, v_fvars_2835_);
lean_closure_set(v___f_2909_, 1, v_struct_2907_);
lean_closure_set(v___f_2909_, 2, v___x_2908_);
lean_closure_set(v___f_2909_, 3, v_typeName_2905_);
lean_closure_set(v___f_2909_, 4, v_idx_2906_);
lean_closure_set(v___f_2909_, 5, v_e_2834_);
v_k_2849_ = v___f_2909_;
goto v___jp_2848_;
}
default: 
{
lean_object* v___x_2910_; lean_object* v___x_2911_; 
lean_dec(v_fvars_2835_);
lean_dec_ref(v_e_2834_);
v___x_2910_ = lean_obj_once(&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4, &l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4_once, _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4);
v___x_2911_ = l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(v___x_2910_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_, v___y_2846_);
return v___x_2911_;
}
}
v___jp_2848_:
{
if (v_descend_2833_ == 0)
{
lean_object* v___x_2850_; 
lean_dec_ref(v_k_2849_);
v___x_2850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2850_, 0, v_e_2834_);
return v___x_2850_;
}
else
{
lean_object* v___x_2851_; 
lean_dec_ref(v_e_2834_);
lean_inc(v___y_2846_);
lean_inc_ref(v___y_2845_);
lean_inc(v___y_2844_);
lean_inc_ref(v___y_2843_);
lean_inc(v___y_2842_);
lean_inc(v___y_2841_);
lean_inc_ref(v___y_2840_);
v___x_2851_ = lean_apply_8(v_k_2849_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_, v___y_2846_, lean_box(0));
return v___x_2851_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___boxed(lean_object* v_descend_2912_, lean_object* v_e_2913_, lean_object* v_fvars_2914_, lean_object* v___x_2915_, lean_object* v_topLevel_2916_, lean_object* v___y_2917_, lean_object* v_____r_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_){
_start:
{
uint8_t v_descend_boxed_2927_; uint8_t v___x_42761__boxed_2928_; uint8_t v_topLevel_boxed_2929_; uint8_t v___y_42762__boxed_2930_; lean_object* v_res_2931_; 
v_descend_boxed_2927_ = lean_unbox(v_descend_2912_);
v___x_42761__boxed_2928_ = lean_unbox(v___x_2915_);
v_topLevel_boxed_2929_ = lean_unbox(v_topLevel_2916_);
v___y_42762__boxed_2930_ = lean_unbox(v___y_2917_);
v_res_2931_ = l_Lean_Meta_ExtractLets_extractCore___lam__3(v_descend_boxed_2927_, v_e_2913_, v_fvars_2914_, v___x_42761__boxed_2928_, v_topLevel_boxed_2929_, v___y_42762__boxed_2930_, v_____r_2918_, v___y_2919_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_);
lean_dec(v___y_2925_);
lean_dec_ref(v___y_2924_);
lean_dec(v___y_2923_);
lean_dec_ref(v___y_2922_);
lean_dec(v___y_2921_);
lean_dec(v___y_2920_);
lean_dec_ref(v___y_2919_);
return v_res_2931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore(lean_object* v_fvars_2932_, lean_object* v_e_2933_, uint8_t v_topLevel_2934_, lean_object* v_a_2935_, lean_object* v_a_2936_, lean_object* v_a_2937_, lean_object* v_a_2938_, lean_object* v_a_2939_, lean_object* v_a_2940_, lean_object* v_a_2941_){
_start:
{
lean_object* v___y_2944_; lean_object* v_a_2945_; lean_object* v___y_2951_; lean_object* v___y_2952_; lean_object* v___y_2955_; lean_object* v___y_2956_; uint8_t v___x_2959_; 
v___x_2959_ = l_Lean_Expr_isAtomic(v_e_2933_);
if (v___x_2959_ == 0)
{
uint8_t v_proofs_2960_; uint8_t v_types_2961_; uint8_t v_descend_2962_; lean_object* v___y_2964_; lean_object* v___y_2965_; uint8_t v___y_2982_; 
v_proofs_2960_ = lean_ctor_get_uint8(v_a_2935_, 0);
v_types_2961_ = lean_ctor_get_uint8(v_a_2935_, 1);
v_descend_2962_ = lean_ctor_get_uint8(v_a_2935_, 3);
if (v_descend_2962_ == 0)
{
if (v_topLevel_2934_ == 0)
{
lean_object* v___x_3005_; 
lean_dec(v_fvars_2932_);
v___x_3005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3005_, 0, v_e_2933_);
return v___x_3005_;
}
else
{
v___y_2982_ = v___x_2959_;
goto v___jp_2981_;
}
}
else
{
v___y_2982_ = v___x_2959_;
goto v___jp_2981_;
}
v___jp_2963_:
{
if (v_proofs_2960_ == 0)
{
lean_object* v___x_2966_; 
lean_inc_ref(v_e_2933_);
v___x_2966_ = l_Lean_Meta_isProof(v_e_2933_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_);
if (lean_obj_tag(v___x_2966_) == 0)
{
lean_object* v_a_2967_; uint8_t v___x_2968_; 
v_a_2967_ = lean_ctor_get(v___x_2966_, 0);
lean_inc(v_a_2967_);
lean_dec_ref_known(v___x_2966_, 1);
v___x_2968_ = lean_unbox(v_a_2967_);
lean_dec(v_a_2967_);
if (v___x_2968_ == 0)
{
lean_object* v___x_2969_; lean_object* v___x_2970_; 
lean_dec_ref(v_e_2933_);
v___x_2969_ = lean_box(0);
lean_inc(v_a_2941_);
lean_inc_ref(v_a_2940_);
lean_inc(v_a_2939_);
lean_inc_ref(v_a_2938_);
lean_inc(v_a_2937_);
lean_inc(v_a_2936_);
lean_inc_ref(v_a_2935_);
v___x_2970_ = lean_apply_9(v___y_2964_, v___x_2969_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_, lean_box(0));
v___y_2951_ = v___y_2965_;
v___y_2952_ = v___x_2970_;
goto v___jp_2950_;
}
else
{
lean_dec_ref(v___y_2964_);
v___y_2944_ = v___y_2965_;
v_a_2945_ = v_e_2933_;
goto v___jp_2943_;
}
}
else
{
lean_object* v_a_2971_; lean_object* v___x_2973_; uint8_t v_isShared_2974_; uint8_t v_isSharedCheck_2978_; 
lean_dec_ref(v___y_2965_);
lean_dec_ref(v___y_2964_);
lean_dec_ref(v_e_2933_);
v_a_2971_ = lean_ctor_get(v___x_2966_, 0);
v_isSharedCheck_2978_ = !lean_is_exclusive(v___x_2966_);
if (v_isSharedCheck_2978_ == 0)
{
v___x_2973_ = v___x_2966_;
v_isShared_2974_ = v_isSharedCheck_2978_;
goto v_resetjp_2972_;
}
else
{
lean_inc(v_a_2971_);
lean_dec(v___x_2966_);
v___x_2973_ = lean_box(0);
v_isShared_2974_ = v_isSharedCheck_2978_;
goto v_resetjp_2972_;
}
v_resetjp_2972_:
{
lean_object* v___x_2976_; 
if (v_isShared_2974_ == 0)
{
v___x_2976_ = v___x_2973_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2977_; 
v_reuseFailAlloc_2977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2977_, 0, v_a_2971_);
v___x_2976_ = v_reuseFailAlloc_2977_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
return v___x_2976_;
}
}
}
}
else
{
lean_object* v___x_2979_; lean_object* v___x_2980_; 
lean_dec_ref(v_e_2933_);
v___x_2979_ = lean_box(0);
lean_inc(v_a_2941_);
lean_inc_ref(v_a_2940_);
lean_inc(v_a_2939_);
lean_inc_ref(v_a_2938_);
lean_inc(v_a_2937_);
lean_inc(v_a_2936_);
lean_inc_ref(v_a_2935_);
v___x_2980_ = lean_apply_9(v___y_2964_, v___x_2979_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_, lean_box(0));
v___y_2951_ = v___y_2965_;
v___y_2952_ = v___x_2980_;
goto v___jp_2950_;
}
}
v___jp_2981_:
{
lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; 
v___x_2983_ = lean_box(v_topLevel_2934_);
lean_inc_ref(v_e_2933_);
v___x_2984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2984_, 0, v___x_2983_);
lean_ctor_set(v___x_2984_, 1, v_e_2933_);
v___x_2985_ = lean_st_ref_get(v_a_2936_);
v___x_2986_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v___x_2985_, v___x_2984_);
lean_dec(v___x_2985_);
if (lean_obj_tag(v___x_2986_) == 0)
{
uint8_t v___x_2987_; 
v___x_2987_ = l_Lean_Meta_ExtractLets_containsLet(v_e_2933_);
if (v___x_2987_ == 0)
{
lean_dec(v_fvars_2932_);
v___y_2944_ = v___x_2984_;
v_a_2945_ = v_e_2933_;
goto v___jp_2943_;
}
else
{
lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___f_2992_; lean_object* v___x_2993_; lean_object* v___f_2994_; 
v___x_2988_ = lean_box(v_descend_2962_);
v___x_2989_ = lean_box(v___x_2987_);
v___x_2990_ = lean_box(v_topLevel_2934_);
v___x_2991_ = lean_box(v___y_2982_);
lean_inc_ref_n(v_e_2933_, 2);
v___f_2992_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___boxed), 15, 6);
lean_closure_set(v___f_2992_, 0, v___x_2988_);
lean_closure_set(v___f_2992_, 1, v_e_2933_);
lean_closure_set(v___f_2992_, 2, v_fvars_2932_);
lean_closure_set(v___f_2992_, 3, v___x_2989_);
lean_closure_set(v___f_2992_, 4, v___x_2990_);
lean_closure_set(v___f_2992_, 5, v___x_2991_);
v___x_2993_ = lean_box(v_types_2961_);
lean_inc_ref(v___f_2992_);
v___f_2994_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__4___boxed), 12, 3);
lean_closure_set(v___f_2994_, 0, v___x_2993_);
lean_closure_set(v___f_2994_, 1, v_e_2933_);
lean_closure_set(v___f_2994_, 2, v___f_2992_);
if (v_topLevel_2934_ == 0)
{
lean_dec_ref(v___f_2992_);
v___y_2964_ = v___f_2994_;
v___y_2965_ = v___x_2984_;
goto v___jp_2963_;
}
else
{
uint8_t v___x_2995_; 
v___x_2995_ = l_Lean_Expr_isLet(v_e_2933_);
if (v___x_2995_ == 0)
{
uint8_t v___x_2996_; 
v___x_2996_ = l_Lean_Expr_isMData(v_e_2933_);
if (v___x_2996_ == 0)
{
lean_dec_ref(v___f_2992_);
v___y_2964_ = v___f_2994_;
v___y_2965_ = v___x_2984_;
goto v___jp_2963_;
}
else
{
lean_dec_ref(v___f_2994_);
lean_dec_ref(v_e_2933_);
v___y_2955_ = v___f_2992_;
v___y_2956_ = v___x_2984_;
goto v___jp_2954_;
}
}
else
{
lean_dec_ref(v___f_2994_);
lean_dec_ref(v_e_2933_);
v___y_2955_ = v___f_2992_;
v___y_2956_ = v___x_2984_;
goto v___jp_2954_;
}
}
}
}
else
{
lean_object* v_val_2997_; lean_object* v___x_2999_; uint8_t v_isShared_3000_; uint8_t v_isSharedCheck_3004_; 
lean_dec_ref_known(v___x_2984_, 2);
lean_dec_ref(v_e_2933_);
lean_dec(v_fvars_2932_);
v_val_2997_ = lean_ctor_get(v___x_2986_, 0);
v_isSharedCheck_3004_ = !lean_is_exclusive(v___x_2986_);
if (v_isSharedCheck_3004_ == 0)
{
v___x_2999_ = v___x_2986_;
v_isShared_3000_ = v_isSharedCheck_3004_;
goto v_resetjp_2998_;
}
else
{
lean_inc(v_val_2997_);
lean_dec(v___x_2986_);
v___x_2999_ = lean_box(0);
v_isShared_3000_ = v_isSharedCheck_3004_;
goto v_resetjp_2998_;
}
v_resetjp_2998_:
{
lean_object* v___x_3002_; 
if (v_isShared_3000_ == 0)
{
lean_ctor_set_tag(v___x_2999_, 0);
v___x_3002_ = v___x_2999_;
goto v_reusejp_3001_;
}
else
{
lean_object* v_reuseFailAlloc_3003_; 
v_reuseFailAlloc_3003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3003_, 0, v_val_2997_);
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
lean_object* v___x_3006_; 
lean_dec(v_fvars_2932_);
v___x_3006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3006_, 0, v_e_2933_);
return v___x_3006_;
}
v___jp_2943_:
{
lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; 
v___x_2946_ = lean_st_ref_take(v_a_2936_);
lean_inc_ref(v_a_2945_);
v___x_2947_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(v___x_2946_, v___y_2944_, v_a_2945_);
v___x_2948_ = lean_st_ref_put(v_a_2936_, v___x_2947_);
v___x_2949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2949_, 0, v_a_2945_);
return v___x_2949_;
}
v___jp_2950_:
{
if (lean_obj_tag(v___y_2952_) == 0)
{
lean_object* v_a_2953_; 
v_a_2953_ = lean_ctor_get(v___y_2952_, 0);
lean_inc(v_a_2953_);
lean_dec_ref_known(v___y_2952_, 1);
v___y_2944_ = v___y_2951_;
v_a_2945_ = v_a_2953_;
goto v___jp_2943_;
}
else
{
lean_dec_ref(v___y_2951_);
return v___y_2952_;
}
}
v___jp_2954_:
{
lean_object* v___x_2957_; lean_object* v___x_2958_; 
v___x_2957_ = lean_box(0);
lean_inc(v_a_2941_);
lean_inc_ref(v_a_2940_);
lean_inc(v_a_2939_);
lean_inc_ref(v_a_2938_);
lean_inc(v_a_2937_);
lean_inc(v_a_2936_);
lean_inc_ref(v_a_2935_);
v___x_2958_ = lean_apply_9(v___y_2955_, v___x_2957_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_, lean_box(0));
v___y_2951_ = v___y_2956_;
v___y_2952_ = v___x_2958_;
goto v___jp_2950_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__2(lean_object* v_fvars_3007_, lean_object* v_struct_3008_, uint8_t v___y_3009_, lean_object* v_typeName_3010_, lean_object* v_idx_3011_, lean_object* v_e_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_){
_start:
{
lean_object* v___x_3021_; 
lean_inc_ref(v_struct_3008_);
v___x_3021_ = l_Lean_Meta_ExtractLets_extractCore(v_fvars_3007_, v_struct_3008_, v___y_3009_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_, v___y_3017_, v___y_3018_, v___y_3019_);
if (lean_obj_tag(v___x_3021_) == 0)
{
lean_object* v_a_3022_; lean_object* v___x_3024_; uint8_t v_isShared_3025_; uint8_t v_isSharedCheck_3036_; 
v_a_3022_ = lean_ctor_get(v___x_3021_, 0);
v_isSharedCheck_3036_ = !lean_is_exclusive(v___x_3021_);
if (v_isSharedCheck_3036_ == 0)
{
v___x_3024_ = v___x_3021_;
v_isShared_3025_ = v_isSharedCheck_3036_;
goto v_resetjp_3023_;
}
else
{
lean_inc(v_a_3022_);
lean_dec(v___x_3021_);
v___x_3024_ = lean_box(0);
v_isShared_3025_ = v_isSharedCheck_3036_;
goto v_resetjp_3023_;
}
v_resetjp_3023_:
{
size_t v___x_3026_; size_t v___x_3027_; uint8_t v___x_3028_; 
v___x_3026_ = lean_ptr_addr(v_struct_3008_);
lean_dec_ref(v_struct_3008_);
v___x_3027_ = lean_ptr_addr(v_a_3022_);
v___x_3028_ = lean_usize_dec_eq(v___x_3026_, v___x_3027_);
if (v___x_3028_ == 0)
{
lean_object* v___x_3029_; lean_object* v___x_3031_; 
lean_dec_ref(v_e_3012_);
v___x_3029_ = l_Lean_Expr_proj___override(v_typeName_3010_, v_idx_3011_, v_a_3022_);
if (v_isShared_3025_ == 0)
{
lean_ctor_set(v___x_3024_, 0, v___x_3029_);
v___x_3031_ = v___x_3024_;
goto v_reusejp_3030_;
}
else
{
lean_object* v_reuseFailAlloc_3032_; 
v_reuseFailAlloc_3032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3032_, 0, v___x_3029_);
v___x_3031_ = v_reuseFailAlloc_3032_;
goto v_reusejp_3030_;
}
v_reusejp_3030_:
{
return v___x_3031_;
}
}
else
{
lean_object* v___x_3034_; 
lean_dec(v_a_3022_);
lean_dec(v_idx_3011_);
lean_dec(v_typeName_3010_);
if (v_isShared_3025_ == 0)
{
lean_ctor_set(v___x_3024_, 0, v_e_3012_);
v___x_3034_ = v___x_3024_;
goto v_reusejp_3033_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v_e_3012_);
v___x_3034_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3033_;
}
v_reusejp_3033_:
{
return v___x_3034_;
}
}
}
}
else
{
lean_dec_ref(v_e_3012_);
lean_dec(v_idx_3011_);
lean_dec(v_typeName_3010_);
lean_dec_ref(v_struct_3008_);
return v___x_3021_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7___boxed(lean_object* v_fvars_3037_, lean_object* v_sz_3038_, lean_object* v_i_3039_, lean_object* v_bs_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_, lean_object* v___y_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_){
_start:
{
size_t v_sz_boxed_3049_; size_t v_i_boxed_3050_; lean_object* v_res_3051_; 
v_sz_boxed_3049_ = lean_unbox_usize(v_sz_3038_);
lean_dec(v_sz_3038_);
v_i_boxed_3050_ = lean_unbox_usize(v_i_3039_);
lean_dec(v_i_3039_);
v_res_3051_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(v_fvars_3037_, v_sz_boxed_3049_, v_i_boxed_3050_, v_bs_3040_, v___y_3041_, v___y_3042_, v___y_3043_, v___y_3044_, v___y_3045_, v___y_3046_, v___y_3047_);
lean_dec(v___y_3047_);
lean_dec_ref(v___y_3046_);
lean_dec(v___y_3045_);
lean_dec_ref(v___y_3044_);
lean_dec(v___y_3043_);
lean_dec(v___y_3042_);
lean_dec_ref(v___y_3041_);
return v_res_3051_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg___boxed(lean_object* v_upperBound_3052_, lean_object* v_fst_3053_, lean_object* v_fvars_3054_, lean_object* v_a_3055_, lean_object* v_b_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_){
_start:
{
lean_object* v_res_3065_; 
v_res_3065_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(v_upperBound_3052_, v_fst_3053_, v_fvars_3054_, v_a_3055_, v_b_3056_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_, v___y_3061_, v___y_3062_, v___y_3063_);
lean_dec(v___y_3063_);
lean_dec_ref(v___y_3062_);
lean_dec(v___y_3061_);
lean_dec_ref(v___y_3060_);
lean_dec(v___y_3059_);
lean_dec(v___y_3058_);
lean_dec_ref(v___y_3057_);
lean_dec_ref(v_fst_3053_);
lean_dec(v_upperBound_3052_);
return v_res_3065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___boxed(lean_object* v_fvars_3066_, lean_object* v_e_3067_, lean_object* v_isLet_3068_, lean_object* v_n_3069_, lean_object* v_t_3070_, lean_object* v_v_3071_, lean_object* v_b_3072_, lean_object* v_topLevel_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_, lean_object* v_a_3081_){
_start:
{
uint8_t v_isLet_boxed_3082_; uint8_t v_topLevel_boxed_3083_; lean_object* v_res_3084_; 
v_isLet_boxed_3082_ = lean_unbox(v_isLet_3068_);
v_topLevel_boxed_3083_ = lean_unbox(v_topLevel_3073_);
v_res_3084_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_3066_, v_e_3067_, v_isLet_boxed_3082_, v_n_3069_, v_t_3070_, v_v_3071_, v_b_3072_, v_topLevel_boxed_3083_, v_a_3074_, v_a_3075_, v_a_3076_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_);
lean_dec(v_a_3080_);
lean_dec_ref(v_a_3079_);
lean_dec(v_a_3078_);
lean_dec_ref(v_a_3077_);
lean_dec(v_a_3076_);
lean_dec(v_a_3075_);
lean_dec_ref(v_a_3074_);
return v_res_3084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10(lean_object* v_00_u03b1_3085_, lean_object* v_name_3086_, lean_object* v_type_3087_, lean_object* v_val_3088_, lean_object* v_k_3089_, uint8_t v_nondep_3090_, uint8_t v_kind_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_){
_start:
{
lean_object* v___x_3100_; 
v___x_3100_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v_name_3086_, v_type_3087_, v_val_3088_, v_k_3089_, v_nondep_3090_, v_kind_3091_, v___y_3092_, v___y_3093_, v___y_3094_, v___y_3095_, v___y_3096_, v___y_3097_, v___y_3098_);
return v___x_3100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___boxed(lean_object* v_00_u03b1_3101_, lean_object* v_name_3102_, lean_object* v_type_3103_, lean_object* v_val_3104_, lean_object* v_k_3105_, lean_object* v_nondep_3106_, lean_object* v_kind_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_){
_start:
{
uint8_t v_nondep_boxed_3116_; uint8_t v_kind_boxed_3117_; lean_object* v_res_3118_; 
v_nondep_boxed_3116_ = lean_unbox(v_nondep_3106_);
v_kind_boxed_3117_ = lean_unbox(v_kind_3107_);
v_res_3118_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10(v_00_u03b1_3101_, v_name_3102_, v_type_3103_, v_val_3104_, v_k_3105_, v_nondep_boxed_3116_, v_kind_boxed_3117_, v___y_3108_, v___y_3109_, v___y_3110_, v___y_3111_, v___y_3112_, v___y_3113_, v___y_3114_);
lean_dec(v___y_3114_);
lean_dec_ref(v___y_3113_);
lean_dec(v___y_3112_);
lean_dec_ref(v___y_3111_);
lean_dec(v___y_3110_);
lean_dec(v___y_3109_);
lean_dec_ref(v___y_3108_);
return v_res_3118_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2(lean_object* v_00_u03b2_3119_, lean_object* v_m_3120_, lean_object* v_a_3121_, lean_object* v_b_3122_){
_start:
{
lean_object* v___x_3123_; 
v___x_3123_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(v_m_3120_, v_a_3121_, v_b_3122_);
return v___x_3123_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3(lean_object* v_00_u03b2_3124_, lean_object* v_m_3125_, lean_object* v_a_3126_){
_start:
{
lean_object* v___x_3127_; 
v___x_3127_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v_m_3125_, v_a_3126_);
return v___x_3127_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___boxed(lean_object* v_00_u03b2_3128_, lean_object* v_m_3129_, lean_object* v_a_3130_){
_start:
{
lean_object* v_res_3131_; 
v_res_3131_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3(v_00_u03b2_3128_, v_m_3129_, v_a_3130_);
lean_dec_ref(v_a_3130_);
lean_dec_ref(v_m_3129_);
return v_res_3131_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6(lean_object* v_upperBound_3132_, lean_object* v_fst_3133_, lean_object* v_fvars_3134_, lean_object* v_inst_3135_, lean_object* v_R_3136_, lean_object* v_a_3137_, lean_object* v_b_3138_, lean_object* v_c_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_){
_start:
{
lean_object* v___x_3148_; 
v___x_3148_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(v_upperBound_3132_, v_fst_3133_, v_fvars_3134_, v_a_3137_, v_b_3138_, v___y_3140_, v___y_3141_, v___y_3142_, v___y_3143_, v___y_3144_, v___y_3145_, v___y_3146_);
return v___x_3148_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___boxed(lean_object* v_upperBound_3149_, lean_object* v_fst_3150_, lean_object* v_fvars_3151_, lean_object* v_inst_3152_, lean_object* v_R_3153_, lean_object* v_a_3154_, lean_object* v_b_3155_, lean_object* v_c_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_){
_start:
{
lean_object* v_res_3165_; 
v_res_3165_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6(v_upperBound_3149_, v_fst_3150_, v_fvars_3151_, v_inst_3152_, v_R_3153_, v_a_3154_, v_b_3155_, v_c_3156_, v___y_3157_, v___y_3158_, v___y_3159_, v___y_3160_, v___y_3161_, v___y_3162_, v___y_3163_);
lean_dec(v___y_3163_);
lean_dec_ref(v___y_3162_);
lean_dec(v___y_3161_);
lean_dec_ref(v___y_3160_);
lean_dec(v___y_3159_);
lean_dec(v___y_3158_);
lean_dec_ref(v___y_3157_);
lean_dec_ref(v_fst_3150_);
lean_dec(v_upperBound_3149_);
return v_res_3165_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11(lean_object* v_00_u03b2_3166_, lean_object* v_m_3167_, lean_object* v_a_3168_){
_start:
{
lean_object* v___x_3169_; 
v___x_3169_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_m_3167_, v_a_3168_);
return v___x_3169_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___boxed(lean_object* v_00_u03b2_3170_, lean_object* v_m_3171_, lean_object* v_a_3172_){
_start:
{
lean_object* v_res_3173_; 
v_res_3173_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11(v_00_u03b2_3170_, v_m_3171_, v_a_3172_);
lean_dec_ref(v_a_3172_);
lean_dec_ref(v_m_3171_);
return v_res_3173_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2(lean_object* v_00_u03b2_3174_, lean_object* v_a_3175_, lean_object* v_x_3176_){
_start:
{
uint8_t v___x_3177_; 
v___x_3177_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_3175_, v_x_3176_);
return v___x_3177_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___boxed(lean_object* v_00_u03b2_3178_, lean_object* v_a_3179_, lean_object* v_x_3180_){
_start:
{
uint8_t v_res_3181_; lean_object* v_r_3182_; 
v_res_3181_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2(v_00_u03b2_3178_, v_a_3179_, v_x_3180_);
lean_dec(v_x_3180_);
lean_dec_ref(v_a_3179_);
v_r_3182_ = lean_box(v_res_3181_);
return v_r_3182_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3(lean_object* v_00_u03b2_3183_, lean_object* v_data_3184_){
_start:
{
lean_object* v___x_3185_; 
v___x_3185_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(v_data_3184_);
return v___x_3185_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4(lean_object* v_00_u03b2_3186_, lean_object* v_a_3187_, lean_object* v_b_3188_, lean_object* v_x_3189_){
_start:
{
lean_object* v___x_3190_; 
v___x_3190_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_3187_, v_b_3188_, v_x_3189_);
return v___x_3190_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6(lean_object* v_00_u03b2_3191_, lean_object* v_a_3192_, lean_object* v_x_3193_){
_start:
{
lean_object* v___x_3194_; 
v___x_3194_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_3192_, v_x_3193_);
return v___x_3194_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___boxed(lean_object* v_00_u03b2_3195_, lean_object* v_a_3196_, lean_object* v_x_3197_){
_start:
{
lean_object* v_res_3198_; 
v_res_3198_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6(v_00_u03b2_3195_, v_a_3196_, v_x_3197_);
lean_dec(v_x_3197_);
lean_dec_ref(v_a_3196_);
return v_res_3198_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15(lean_object* v_00_u03b2_3199_, lean_object* v_a_3200_, lean_object* v_x_3201_){
_start:
{
lean_object* v___x_3202_; 
v___x_3202_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_3200_, v_x_3201_);
return v___x_3202_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___boxed(lean_object* v_00_u03b2_3203_, lean_object* v_a_3204_, lean_object* v_x_3205_){
_start:
{
lean_object* v_res_3206_; 
v_res_3206_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15(v_00_u03b2_3203_, v_a_3204_, v_x_3205_);
lean_dec(v_x_3205_);
lean_dec_ref(v_a_3204_);
return v_res_3206_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9(lean_object* v_00_u03b2_3207_, lean_object* v_i_3208_, lean_object* v_source_3209_, lean_object* v_target_3210_){
_start:
{
lean_object* v___x_3211_; 
v___x_3211_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(v_i_3208_, v_source_3209_, v_target_3210_);
return v___x_3211_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14(lean_object* v_00_u03b2_3212_, lean_object* v_x_3213_, lean_object* v_x_3214_){
_start:
{
lean_object* v___x_3215_; 
v___x_3215_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(v_x_3213_, v_x_3214_);
return v___x_3215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractTopLevel(lean_object* v_e_3216_, lean_object* v_a_3217_, lean_object* v_a_3218_, lean_object* v_a_3219_, lean_object* v_a_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_){
_start:
{
lean_object* v___x_3225_; lean_object* v_a_3226_; lean_object* v___x_3227_; uint8_t v___x_3228_; lean_object* v___x_3229_; 
v___x_3225_ = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_3216_, v_a_3221_);
v_a_3226_ = lean_ctor_get(v___x_3225_, 0);
lean_inc(v_a_3226_);
lean_dec_ref(v___x_3225_);
v___x_3227_ = lean_box(0);
v___x_3228_ = 1;
v___x_3229_ = l_Lean_Meta_ExtractLets_extractCore(v___x_3227_, v_a_3226_, v___x_3228_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_, v_a_3222_, v_a_3223_);
return v___x_3229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractTopLevel___boxed(lean_object* v_e_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_, lean_object* v_a_3237_, lean_object* v_a_3238_){
_start:
{
lean_object* v_res_3239_; 
v_res_3239_ = l_Lean_Meta_ExtractLets_extractTopLevel(v_e_3230_, v_a_3231_, v_a_3232_, v_a_3233_, v_a_3234_, v_a_3235_, v_a_3236_, v_a_3237_);
lean_dec(v_a_3237_);
lean_dec_ref(v_a_3236_);
lean_dec(v_a_3235_);
lean_dec_ref(v_a_3234_);
lean_dec(v_a_3233_);
lean_dec(v_a_3232_);
lean_dec_ref(v_a_3231_);
return v_res_3239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(size_t v_sz_3240_, size_t v_i_3241_, lean_object* v_bs_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_){
_start:
{
uint8_t v___x_3251_; 
v___x_3251_ = lean_usize_dec_lt(v_i_3241_, v_sz_3240_);
if (v___x_3251_ == 0)
{
lean_object* v___x_3252_; 
v___x_3252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3252_, 0, v_bs_3242_);
return v___x_3252_;
}
else
{
lean_object* v_v_3253_; lean_object* v___x_3254_; lean_object* v_bs_x27_3255_; lean_object* v___x_3256_; 
v_v_3253_ = lean_array_uget(v_bs_3242_, v_i_3241_);
v___x_3254_ = lean_unsigned_to_nat(0u);
v_bs_x27_3255_ = lean_array_uset(v_bs_3242_, v_i_3241_, v___x_3254_);
v___x_3256_ = l_Lean_Meta_ExtractLets_extractTopLevel(v_v_3253_, v___y_3243_, v___y_3244_, v___y_3245_, v___y_3246_, v___y_3247_, v___y_3248_, v___y_3249_);
if (lean_obj_tag(v___x_3256_) == 0)
{
lean_object* v_a_3257_; size_t v___x_3258_; size_t v___x_3259_; lean_object* v___x_3260_; 
v_a_3257_ = lean_ctor_get(v___x_3256_, 0);
lean_inc(v_a_3257_);
lean_dec_ref_known(v___x_3256_, 1);
v___x_3258_ = ((size_t)1ULL);
v___x_3259_ = lean_usize_add(v_i_3241_, v___x_3258_);
v___x_3260_ = lean_array_uset(v_bs_x27_3255_, v_i_3241_, v_a_3257_);
v_i_3241_ = v___x_3259_;
v_bs_3242_ = v___x_3260_;
goto _start;
}
else
{
lean_object* v_a_3262_; lean_object* v___x_3264_; uint8_t v_isShared_3265_; uint8_t v_isSharedCheck_3269_; 
lean_dec_ref(v_bs_x27_3255_);
v_a_3262_ = lean_ctor_get(v___x_3256_, 0);
v_isSharedCheck_3269_ = !lean_is_exclusive(v___x_3256_);
if (v_isSharedCheck_3269_ == 0)
{
v___x_3264_ = v___x_3256_;
v_isShared_3265_ = v_isSharedCheck_3269_;
goto v_resetjp_3263_;
}
else
{
lean_inc(v_a_3262_);
lean_dec(v___x_3256_);
v___x_3264_ = lean_box(0);
v_isShared_3265_ = v_isSharedCheck_3269_;
goto v_resetjp_3263_;
}
v_resetjp_3263_:
{
lean_object* v___x_3267_; 
if (v_isShared_3265_ == 0)
{
v___x_3267_ = v___x_3264_;
goto v_reusejp_3266_;
}
else
{
lean_object* v_reuseFailAlloc_3268_; 
v_reuseFailAlloc_3268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3268_, 0, v_a_3262_);
v___x_3267_ = v_reuseFailAlloc_3268_;
goto v_reusejp_3266_;
}
v_reusejp_3266_:
{
return v___x_3267_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0___boxed(lean_object* v_sz_3270_, lean_object* v_i_3271_, lean_object* v_bs_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_){
_start:
{
size_t v_sz_boxed_3281_; size_t v_i_boxed_3282_; lean_object* v_res_3283_; 
v_sz_boxed_3281_ = lean_unbox_usize(v_sz_3270_);
lean_dec(v_sz_3270_);
v_i_boxed_3282_ = lean_unbox_usize(v_i_3271_);
lean_dec(v_i_3271_);
v_res_3283_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(v_sz_boxed_3281_, v_i_boxed_3282_, v_bs_3272_, v___y_3273_, v___y_3274_, v___y_3275_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_);
lean_dec(v___y_3279_);
lean_dec_ref(v___y_3278_);
lean_dec(v___y_3277_);
lean_dec_ref(v___y_3276_);
lean_dec(v___y_3275_);
lean_dec(v___y_3274_);
lean_dec_ref(v___y_3273_);
return v_res_3283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extract(lean_object* v_es_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_, lean_object* v_a_3287_, lean_object* v_a_3288_, lean_object* v_a_3289_, lean_object* v_a_3290_, lean_object* v_a_3291_){
_start:
{
lean_object* v___y_3294_; lean_object* v___y_3295_; lean_object* v___y_3296_; lean_object* v___y_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3300_; uint8_t v_merge_3304_; 
v_merge_3304_ = lean_ctor_get_uint8(v_a_3285_, 6);
if (v_merge_3304_ == 0)
{
v___y_3294_ = v_a_3285_;
v___y_3295_ = v_a_3286_;
v___y_3296_ = v_a_3287_;
v___y_3297_ = v_a_3288_;
v___y_3298_ = v_a_3289_;
v___y_3299_ = v_a_3290_;
v___y_3300_ = v_a_3291_;
goto v___jp_3293_;
}
else
{
uint8_t v_useContext_3305_; 
v_useContext_3305_ = lean_ctor_get_uint8(v_a_3285_, 7);
if (v_useContext_3305_ == 0)
{
v___y_3294_ = v_a_3285_;
v___y_3295_ = v_a_3286_;
v___y_3296_ = v_a_3287_;
v___y_3297_ = v_a_3288_;
v___y_3298_ = v_a_3289_;
v___y_3299_ = v_a_3290_;
v___y_3300_ = v_a_3291_;
goto v___jp_3293_;
}
else
{
lean_object* v___x_3306_; 
v___x_3306_ = l_Lean_Meta_ExtractLets_initializeValueMap(v_a_3285_, v_a_3286_, v_a_3287_, v_a_3288_, v_a_3289_, v_a_3290_, v_a_3291_);
if (lean_obj_tag(v___x_3306_) == 0)
{
lean_dec_ref_known(v___x_3306_, 1);
v___y_3294_ = v_a_3285_;
v___y_3295_ = v_a_3286_;
v___y_3296_ = v_a_3287_;
v___y_3297_ = v_a_3288_;
v___y_3298_ = v_a_3289_;
v___y_3299_ = v_a_3290_;
v___y_3300_ = v_a_3291_;
goto v___jp_3293_;
}
else
{
lean_object* v_a_3307_; lean_object* v___x_3309_; uint8_t v_isShared_3310_; uint8_t v_isSharedCheck_3314_; 
lean_dec_ref(v_es_3284_);
v_a_3307_ = lean_ctor_get(v___x_3306_, 0);
v_isSharedCheck_3314_ = !lean_is_exclusive(v___x_3306_);
if (v_isSharedCheck_3314_ == 0)
{
v___x_3309_ = v___x_3306_;
v_isShared_3310_ = v_isSharedCheck_3314_;
goto v_resetjp_3308_;
}
else
{
lean_inc(v_a_3307_);
lean_dec(v___x_3306_);
v___x_3309_ = lean_box(0);
v_isShared_3310_ = v_isSharedCheck_3314_;
goto v_resetjp_3308_;
}
v_resetjp_3308_:
{
lean_object* v___x_3312_; 
if (v_isShared_3310_ == 0)
{
v___x_3312_ = v___x_3309_;
goto v_reusejp_3311_;
}
else
{
lean_object* v_reuseFailAlloc_3313_; 
v_reuseFailAlloc_3313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3313_, 0, v_a_3307_);
v___x_3312_ = v_reuseFailAlloc_3313_;
goto v_reusejp_3311_;
}
v_reusejp_3311_:
{
return v___x_3312_;
}
}
}
}
}
v___jp_3293_:
{
size_t v_sz_3301_; size_t v___x_3302_; lean_object* v___x_3303_; 
v_sz_3301_ = lean_array_size(v_es_3284_);
v___x_3302_ = ((size_t)0ULL);
v___x_3303_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(v_sz_3301_, v___x_3302_, v_es_3284_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_);
return v___x_3303_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extract___boxed(lean_object* v_es_3315_, lean_object* v_a_3316_, lean_object* v_a_3317_, lean_object* v_a_3318_, lean_object* v_a_3319_, lean_object* v_a_3320_, lean_object* v_a_3321_, lean_object* v_a_3322_, lean_object* v_a_3323_){
_start:
{
lean_object* v_res_3324_; 
v_res_3324_ = l_Lean_Meta_ExtractLets_extract(v_es_3315_, v_a_3316_, v_a_3317_, v_a_3318_, v_a_3319_, v_a_3320_, v_a_3321_, v_a_3322_);
lean_dec(v_a_3322_);
lean_dec_ref(v_a_3321_);
lean_dec(v_a_3320_);
lean_dec_ref(v_a_3319_);
lean_dec(v_a_3318_);
lean_dec(v_a_3317_);
lean_dec_ref(v_a_3316_);
return v_res_3324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(lean_object* v_decls_3325_, lean_object* v_x_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_){
_start:
{
lean_object* v___x_3332_; 
v___x_3332_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_3325_, v_x_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_);
if (lean_obj_tag(v___x_3332_) == 0)
{
lean_object* v_a_3333_; lean_object* v___x_3335_; uint8_t v_isShared_3336_; uint8_t v_isSharedCheck_3340_; 
v_a_3333_ = lean_ctor_get(v___x_3332_, 0);
v_isSharedCheck_3340_ = !lean_is_exclusive(v___x_3332_);
if (v_isSharedCheck_3340_ == 0)
{
v___x_3335_ = v___x_3332_;
v_isShared_3336_ = v_isSharedCheck_3340_;
goto v_resetjp_3334_;
}
else
{
lean_inc(v_a_3333_);
lean_dec(v___x_3332_);
v___x_3335_ = lean_box(0);
v_isShared_3336_ = v_isSharedCheck_3340_;
goto v_resetjp_3334_;
}
v_resetjp_3334_:
{
lean_object* v___x_3338_; 
if (v_isShared_3336_ == 0)
{
v___x_3338_ = v___x_3335_;
goto v_reusejp_3337_;
}
else
{
lean_object* v_reuseFailAlloc_3339_; 
v_reuseFailAlloc_3339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3339_, 0, v_a_3333_);
v___x_3338_ = v_reuseFailAlloc_3339_;
goto v_reusejp_3337_;
}
v_reusejp_3337_:
{
return v___x_3338_;
}
}
}
else
{
lean_object* v_a_3341_; lean_object* v___x_3343_; uint8_t v_isShared_3344_; uint8_t v_isSharedCheck_3348_; 
v_a_3341_ = lean_ctor_get(v___x_3332_, 0);
v_isSharedCheck_3348_ = !lean_is_exclusive(v___x_3332_);
if (v_isSharedCheck_3348_ == 0)
{
v___x_3343_ = v___x_3332_;
v_isShared_3344_ = v_isSharedCheck_3348_;
goto v_resetjp_3342_;
}
else
{
lean_inc(v_a_3341_);
lean_dec(v___x_3332_);
v___x_3343_ = lean_box(0);
v_isShared_3344_ = v_isSharedCheck_3348_;
goto v_resetjp_3342_;
}
v_resetjp_3342_:
{
lean_object* v___x_3346_; 
if (v_isShared_3344_ == 0)
{
v___x_3346_ = v___x_3343_;
goto v_reusejp_3345_;
}
else
{
lean_object* v_reuseFailAlloc_3347_; 
v_reuseFailAlloc_3347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3347_, 0, v_a_3341_);
v___x_3346_ = v_reuseFailAlloc_3347_;
goto v_reusejp_3345_;
}
v_reusejp_3345_:
{
return v___x_3346_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg___boxed(lean_object* v_decls_3349_, lean_object* v_x_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_){
_start:
{
lean_object* v_res_3356_; 
v_res_3356_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v_decls_3349_, v_x_3350_, v___y_3351_, v___y_3352_, v___y_3353_, v___y_3354_);
lean_dec(v___y_3354_);
lean_dec_ref(v___y_3353_);
lean_dec(v___y_3352_);
lean_dec_ref(v___y_3351_);
return v_res_3356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1(lean_object* v_00_u03b1_3357_, lean_object* v_decls_3358_, lean_object* v_x_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_){
_start:
{
lean_object* v___x_3365_; 
v___x_3365_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v_decls_3358_, v_x_3359_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
return v___x_3365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___boxed(lean_object* v_00_u03b1_3366_, lean_object* v_decls_3367_, lean_object* v_x_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_){
_start:
{
lean_object* v_res_3374_; 
v_res_3374_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1(v_00_u03b1_3366_, v_decls_3367_, v_x_3368_, v___y_3369_, v___y_3370_, v___y_3371_, v___y_3372_);
lean_dec(v___y_3372_);
lean_dec_ref(v___y_3371_);
lean_dec(v___y_3370_);
lean_dec_ref(v___y_3369_);
return v_res_3374_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(size_t v_sz_3375_, size_t v_i_3376_, lean_object* v_bs_3377_){
_start:
{
uint8_t v___x_3378_; 
v___x_3378_ = lean_usize_dec_lt(v_i_3376_, v_sz_3375_);
if (v___x_3378_ == 0)
{
return v_bs_3377_;
}
else
{
lean_object* v_v_3379_; lean_object* v___x_3380_; lean_object* v_bs_x27_3381_; lean_object* v___x_3382_; size_t v___x_3383_; size_t v___x_3384_; lean_object* v___x_3385_; 
v_v_3379_ = lean_array_uget(v_bs_3377_, v_i_3376_);
v___x_3380_ = lean_unsigned_to_nat(0u);
v_bs_x27_3381_ = lean_array_uset(v_bs_3377_, v_i_3376_, v___x_3380_);
v___x_3382_ = l_Lean_LocalDecl_fvarId(v_v_3379_);
lean_dec(v_v_3379_);
v___x_3383_ = ((size_t)1ULL);
v___x_3384_ = lean_usize_add(v_i_3376_, v___x_3383_);
v___x_3385_ = lean_array_uset(v_bs_x27_3381_, v_i_3376_, v___x_3382_);
v_i_3376_ = v___x_3384_;
v_bs_3377_ = v___x_3385_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0___boxed(lean_object* v_sz_3387_, lean_object* v_i_3388_, lean_object* v_bs_3389_){
_start:
{
size_t v_sz_boxed_3390_; size_t v_i_boxed_3391_; lean_object* v_res_3392_; 
v_sz_boxed_3390_ = lean_unbox_usize(v_sz_3387_);
lean_dec(v_sz_3387_);
v_i_boxed_3391_ = lean_unbox_usize(v_i_3388_);
lean_dec(v_i_3388_);
v_res_3392_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(v_sz_boxed_3390_, v_i_boxed_3391_, v_bs_3389_);
return v_res_3392_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0(void){
_start:
{
lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; 
v___x_3393_ = lean_box(0);
v___x_3394_ = lean_unsigned_to_nat(16u);
v___x_3395_ = lean_mk_array(v___x_3394_, v___x_3393_);
return v___x_3395_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1(void){
_start:
{
lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; 
v___x_3396_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0);
v___x_3397_ = lean_unsigned_to_nat(0u);
v___x_3398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3398_, 0, v___x_3397_);
lean_ctor_set(v___x_3398_, 1, v___x_3396_);
return v___x_3398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(lean_object* v_es_3399_, lean_object* v_givenNames_3400_, lean_object* v_k_3401_, lean_object* v_config_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_){
_start:
{
lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; 
v___x_3408_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3409_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_3410_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3410_, 0, v_givenNames_3400_);
lean_ctor_set(v___x_3410_, 1, v___x_3409_);
lean_ctor_set(v___x_3410_, 2, v___x_3408_);
v___x_3411_ = lean_st_mk_ref(v___x_3410_);
v___x_3412_ = lean_st_mk_ref(v___x_3408_);
v___x_3413_ = l_Lean_Meta_ExtractLets_extract(v_es_3399_, v_config_3402_, v___x_3412_, v___x_3411_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_);
if (lean_obj_tag(v___x_3413_) == 0)
{
lean_object* v_a_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v_givenNames_3417_; lean_object* v_decls_3418_; size_t v_sz_3419_; size_t v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; size_t v_sz_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; 
v_a_3414_ = lean_ctor_get(v___x_3413_, 0);
lean_inc(v_a_3414_);
lean_dec_ref_known(v___x_3413_, 1);
v___x_3415_ = lean_st_ref_get(v___x_3412_);
lean_dec(v___x_3412_);
lean_dec(v___x_3415_);
v___x_3416_ = lean_st_ref_get(v___x_3411_);
lean_dec(v___x_3411_);
v_givenNames_3417_ = lean_ctor_get(v___x_3416_, 0);
lean_inc(v_givenNames_3417_);
v_decls_3418_ = lean_ctor_get(v___x_3416_, 1);
lean_inc_ref(v_decls_3418_);
lean_dec(v___x_3416_);
v_sz_3419_ = lean_array_size(v_decls_3418_);
v___x_3420_ = ((size_t)0ULL);
v___x_3421_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_3419_, v___x_3420_, v_decls_3418_);
lean_inc_ref(v___x_3421_);
v___x_3422_ = lean_array_to_list(v___x_3421_);
v_sz_3423_ = lean_array_size(v___x_3421_);
v___x_3424_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(v_sz_3423_, v___x_3420_, v___x_3421_);
v___x_3425_ = lean_apply_3(v_k_3401_, v___x_3424_, v_a_3414_, v_givenNames_3417_);
v___x_3426_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v___x_3422_, v___x_3425_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_);
return v___x_3426_;
}
else
{
lean_object* v_a_3427_; lean_object* v___x_3429_; uint8_t v_isShared_3430_; uint8_t v_isSharedCheck_3434_; 
lean_dec(v___x_3412_);
lean_dec(v___x_3411_);
lean_dec_ref(v_k_3401_);
v_a_3427_ = lean_ctor_get(v___x_3413_, 0);
v_isSharedCheck_3434_ = !lean_is_exclusive(v___x_3413_);
if (v_isSharedCheck_3434_ == 0)
{
v___x_3429_ = v___x_3413_;
v_isShared_3430_ = v_isSharedCheck_3434_;
goto v_resetjp_3428_;
}
else
{
lean_inc(v_a_3427_);
lean_dec(v___x_3413_);
v___x_3429_ = lean_box(0);
v_isShared_3430_ = v_isSharedCheck_3434_;
goto v_resetjp_3428_;
}
v_resetjp_3428_:
{
lean_object* v___x_3432_; 
if (v_isShared_3430_ == 0)
{
v___x_3432_ = v___x_3429_;
goto v_reusejp_3431_;
}
else
{
lean_object* v_reuseFailAlloc_3433_; 
v_reuseFailAlloc_3433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3433_, 0, v_a_3427_);
v___x_3432_ = v_reuseFailAlloc_3433_;
goto v_reusejp_3431_;
}
v_reusejp_3431_:
{
return v___x_3432_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___boxed(lean_object* v_es_3435_, lean_object* v_givenNames_3436_, lean_object* v_k_3437_, lean_object* v_config_3438_, lean_object* v_a_3439_, lean_object* v_a_3440_, lean_object* v_a_3441_, lean_object* v_a_3442_, lean_object* v_a_3443_){
_start:
{
lean_object* v_res_3444_; 
v_res_3444_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3435_, v_givenNames_3436_, v_k_3437_, v_config_3438_, v_a_3439_, v_a_3440_, v_a_3441_, v_a_3442_);
lean_dec(v_a_3442_);
lean_dec_ref(v_a_3441_);
lean_dec(v_a_3440_);
lean_dec_ref(v_a_3439_);
lean_dec_ref(v_config_3438_);
return v_res_3444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp(lean_object* v_00_u03b1_3445_, lean_object* v_es_3446_, lean_object* v_givenNames_3447_, lean_object* v_k_3448_, lean_object* v_config_3449_, lean_object* v_a_3450_, lean_object* v_a_3451_, lean_object* v_a_3452_, lean_object* v_a_3453_){
_start:
{
lean_object* v___x_3455_; 
v___x_3455_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3446_, v_givenNames_3447_, v_k_3448_, v_config_3449_, v_a_3450_, v_a_3451_, v_a_3452_, v_a_3453_);
return v___x_3455_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___boxed(lean_object* v_00_u03b1_3456_, lean_object* v_es_3457_, lean_object* v_givenNames_3458_, lean_object* v_k_3459_, lean_object* v_config_3460_, lean_object* v_a_3461_, lean_object* v_a_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_){
_start:
{
lean_object* v_res_3466_; 
v_res_3466_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp(v_00_u03b1_3456_, v_es_3457_, v_givenNames_3458_, v_k_3459_, v_config_3460_, v_a_3461_, v_a_3462_, v_a_3463_, v_a_3464_);
lean_dec(v_a_3464_);
lean_dec_ref(v_a_3463_);
lean_dec(v_a_3462_);
lean_dec_ref(v_a_3461_);
lean_dec_ref(v_config_3460_);
return v_res_3466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__0(lean_object* v_k_3467_, lean_object* v_runInBase_3468_, lean_object* v_b_3469_, lean_object* v_c_3470_, lean_object* v_d_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_){
_start:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; 
v___x_3477_ = lean_apply_3(v_k_3467_, v_b_3469_, v_c_3470_, v_d_3471_);
lean_inc(v___y_3475_);
lean_inc_ref(v___y_3474_);
lean_inc(v___y_3473_);
lean_inc_ref(v___y_3472_);
v___x_3478_ = lean_apply_7(v_runInBase_3468_, lean_box(0), v___x_3477_, v___y_3472_, v___y_3473_, v___y_3474_, v___y_3475_, lean_box(0));
return v___x_3478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__0___boxed(lean_object* v_k_3479_, lean_object* v_runInBase_3480_, lean_object* v_b_3481_, lean_object* v_c_3482_, lean_object* v_d_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_){
_start:
{
lean_object* v_res_3489_; 
v_res_3489_ = l_Lean_Meta_extractLets___redArg___lam__0(v_k_3479_, v_runInBase_3480_, v_b_3481_, v_c_3482_, v_d_3483_, v___y_3484_, v___y_3485_, v___y_3486_, v___y_3487_);
lean_dec(v___y_3487_);
lean_dec_ref(v___y_3486_);
lean_dec(v___y_3485_);
lean_dec_ref(v___y_3484_);
return v_res_3489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__1(lean_object* v_k_3490_, lean_object* v_es_3491_, lean_object* v_givenNames_3492_, lean_object* v_config_3493_, lean_object* v_runInBase_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_){
_start:
{
lean_object* v___f_3500_; lean_object* v___x_3501_; 
v___f_3500_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___redArg___lam__0___boxed), 10, 2);
lean_closure_set(v___f_3500_, 0, v_k_3490_);
lean_closure_set(v___f_3500_, 1, v_runInBase_3494_);
v___x_3501_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3491_, v_givenNames_3492_, v___f_3500_, v_config_3493_, v___y_3495_, v___y_3496_, v___y_3497_, v___y_3498_);
return v___x_3501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__1___boxed(lean_object* v_k_3502_, lean_object* v_es_3503_, lean_object* v_givenNames_3504_, lean_object* v_config_3505_, lean_object* v_runInBase_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_){
_start:
{
lean_object* v_res_3512_; 
v_res_3512_ = l_Lean_Meta_extractLets___redArg___lam__1(v_k_3502_, v_es_3503_, v_givenNames_3504_, v_config_3505_, v_runInBase_3506_, v___y_3507_, v___y_3508_, v___y_3509_, v___y_3510_);
lean_dec(v___y_3510_);
lean_dec_ref(v___y_3509_);
lean_dec(v___y_3508_);
lean_dec_ref(v___y_3507_);
lean_dec_ref(v_config_3505_);
return v_res_3512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg(lean_object* v_inst_3513_, lean_object* v_inst_3514_, lean_object* v_es_3515_, lean_object* v_givenNames_3516_, lean_object* v_k_3517_, lean_object* v_config_3518_){
_start:
{
lean_object* v_toBind_3519_; lean_object* v_liftWith_3520_; lean_object* v_restoreM_3521_; lean_object* v___f_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; lean_object* v___x_3525_; 
v_toBind_3519_ = lean_ctor_get(v_inst_3513_, 1);
lean_inc(v_toBind_3519_);
lean_dec_ref(v_inst_3513_);
v_liftWith_3520_ = lean_ctor_get(v_inst_3514_, 0);
lean_inc(v_liftWith_3520_);
v_restoreM_3521_ = lean_ctor_get(v_inst_3514_, 1);
lean_inc(v_restoreM_3521_);
lean_dec_ref(v_inst_3514_);
v___f_3522_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___redArg___lam__1___boxed), 10, 4);
lean_closure_set(v___f_3522_, 0, v_k_3517_);
lean_closure_set(v___f_3522_, 1, v_es_3515_);
lean_closure_set(v___f_3522_, 2, v_givenNames_3516_);
lean_closure_set(v___f_3522_, 3, v_config_3518_);
v___x_3523_ = lean_apply_2(v_liftWith_3520_, lean_box(0), v___f_3522_);
v___x_3524_ = lean_apply_1(v_restoreM_3521_, lean_box(0));
v___x_3525_ = lean_apply_4(v_toBind_3519_, lean_box(0), lean_box(0), v___x_3523_, v___x_3524_);
return v___x_3525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets(lean_object* v_m_3526_, lean_object* v_00_u03b1_3527_, lean_object* v_inst_3528_, lean_object* v_inst_3529_, lean_object* v_es_3530_, lean_object* v_givenNames_3531_, lean_object* v_k_3532_, lean_object* v_config_3533_){
_start:
{
lean_object* v___x_3534_; 
v___x_3534_ = l_Lean_Meta_extractLets___redArg(v_inst_3528_, v_inst_3529_, v_es_3530_, v_givenNames_3531_, v_k_3532_, v_config_3533_);
return v___x_3534_;
}
}
static lean_object* _init_l_Lean_Meta_liftLets___closed__0(void){
_start:
{
lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; 
v___x_3535_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3536_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_3537_ = lean_box(0);
v___x_3538_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3538_, 0, v___x_3537_);
lean_ctor_set(v___x_3538_, 1, v___x_3536_);
lean_ctor_set(v___x_3538_, 2, v___x_3535_);
return v___x_3538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_liftLets(lean_object* v_e_3539_, lean_object* v_config_3540_, lean_object* v_a_3541_, lean_object* v_a_3542_, lean_object* v_a_3543_, lean_object* v_a_3544_){
_start:
{
uint8_t v_proofs_3546_; uint8_t v_types_3547_; uint8_t v_implicits_3548_; uint8_t v_descend_3549_; uint8_t v_underBinder_3550_; uint8_t v_usedOnly_3551_; uint8_t v_merge_3552_; uint8_t v_useContext_3553_; uint8_t v_preserveBinderNames_3554_; uint8_t v_lift_3555_; lean_object* v___x_3557_; uint8_t v_isShared_3558_; uint8_t v_isSharedCheck_3594_; 
v_proofs_3546_ = lean_ctor_get_uint8(v_config_3540_, 0);
v_types_3547_ = lean_ctor_get_uint8(v_config_3540_, 1);
v_implicits_3548_ = lean_ctor_get_uint8(v_config_3540_, 2);
v_descend_3549_ = lean_ctor_get_uint8(v_config_3540_, 3);
v_underBinder_3550_ = lean_ctor_get_uint8(v_config_3540_, 4);
v_usedOnly_3551_ = lean_ctor_get_uint8(v_config_3540_, 5);
v_merge_3552_ = lean_ctor_get_uint8(v_config_3540_, 6);
v_useContext_3553_ = lean_ctor_get_uint8(v_config_3540_, 7);
v_preserveBinderNames_3554_ = lean_ctor_get_uint8(v_config_3540_, 9);
v_lift_3555_ = lean_ctor_get_uint8(v_config_3540_, 10);
v_isSharedCheck_3594_ = !lean_is_exclusive(v_config_3540_);
if (v_isSharedCheck_3594_ == 0)
{
v___x_3557_ = v_config_3540_;
v_isShared_3558_ = v_isSharedCheck_3594_;
goto v_resetjp_3556_;
}
else
{
lean_dec(v_config_3540_);
v___x_3557_ = lean_box(0);
v_isShared_3558_ = v_isSharedCheck_3594_;
goto v_resetjp_3556_;
}
v_resetjp_3556_:
{
lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; uint8_t v___x_3563_; lean_object* v___x_3565_; 
v___x_3559_ = l_Lean_instInhabitedExpr;
v___x_3560_ = lean_unsigned_to_nat(1u);
v___x_3561_ = lean_mk_empty_array_with_capacity(v___x_3560_);
v___x_3562_ = lean_array_push(v___x_3561_, v_e_3539_);
v___x_3563_ = 1;
if (v_isShared_3558_ == 0)
{
v___x_3565_ = v___x_3557_;
goto v_reusejp_3564_;
}
else
{
lean_object* v_reuseFailAlloc_3593_; 
v_reuseFailAlloc_3593_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_3593_, 0, v_proofs_3546_);
lean_ctor_set_uint8(v_reuseFailAlloc_3593_, 1, v_types_3547_);
lean_ctor_set_uint8(v_reuseFailAlloc_3593_, 2, v_implicits_3548_);
lean_ctor_set_uint8(v_reuseFailAlloc_3593_, 3, v_descend_3549_);
lean_ctor_set_uint8(v_reuseFailAlloc_3593_, 4, v_underBinder_3550_);
lean_ctor_set_uint8(v_reuseFailAlloc_3593_, 5, v_usedOnly_3551_);
lean_ctor_set_uint8(v_reuseFailAlloc_3593_, 6, v_merge_3552_);
lean_ctor_set_uint8(v_reuseFailAlloc_3593_, 7, v_useContext_3553_);
lean_ctor_set_uint8(v_reuseFailAlloc_3593_, 9, v_preserveBinderNames_3554_);
lean_ctor_set_uint8(v_reuseFailAlloc_3593_, 10, v_lift_3555_);
v___x_3565_ = v_reuseFailAlloc_3593_;
goto v_reusejp_3564_;
}
v_reusejp_3564_:
{
lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; 
lean_ctor_set_uint8(v___x_3565_, 8, v___x_3563_);
v___x_3566_ = lean_unsigned_to_nat(0u);
v___x_3567_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3568_ = lean_obj_once(&l_Lean_Meta_liftLets___closed__0, &l_Lean_Meta_liftLets___closed__0_once, _init_l_Lean_Meta_liftLets___closed__0);
v___x_3569_ = lean_st_mk_ref(v___x_3568_);
v___x_3570_ = lean_st_mk_ref(v___x_3567_);
v___x_3571_ = l_Lean_Meta_ExtractLets_extract(v___x_3562_, v___x_3565_, v___x_3570_, v___x_3569_, v_a_3541_, v_a_3542_, v_a_3543_, v_a_3544_);
lean_dec_ref(v___x_3565_);
if (lean_obj_tag(v___x_3571_) == 0)
{
lean_object* v_a_3572_; lean_object* v___x_3574_; uint8_t v_isShared_3575_; uint8_t v_isSharedCheck_3584_; 
v_a_3572_ = lean_ctor_get(v___x_3571_, 0);
v_isSharedCheck_3584_ = !lean_is_exclusive(v___x_3571_);
if (v_isSharedCheck_3584_ == 0)
{
v___x_3574_ = v___x_3571_;
v_isShared_3575_ = v_isSharedCheck_3584_;
goto v_resetjp_3573_;
}
else
{
lean_inc(v_a_3572_);
lean_dec(v___x_3571_);
v___x_3574_ = lean_box(0);
v_isShared_3575_ = v_isSharedCheck_3584_;
goto v_resetjp_3573_;
}
v_resetjp_3573_:
{
lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v_decls_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3582_; 
v___x_3576_ = lean_st_ref_get(v___x_3570_);
lean_dec(v___x_3570_);
lean_dec(v___x_3576_);
v___x_3577_ = lean_st_ref_get(v___x_3569_);
lean_dec(v___x_3569_);
v_decls_3578_ = lean_ctor_get(v___x_3577_, 1);
lean_inc_ref(v_decls_3578_);
lean_dec(v___x_3577_);
v___x_3579_ = lean_array_get(v___x_3559_, v_a_3572_, v___x_3566_);
lean_dec(v_a_3572_);
v___x_3580_ = l_Lean_Meta_ExtractLets_mkLetDecls(v_decls_3578_, v___x_3579_);
lean_dec_ref(v_decls_3578_);
if (v_isShared_3575_ == 0)
{
lean_ctor_set(v___x_3574_, 0, v___x_3580_);
v___x_3582_ = v___x_3574_;
goto v_reusejp_3581_;
}
else
{
lean_object* v_reuseFailAlloc_3583_; 
v_reuseFailAlloc_3583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3583_, 0, v___x_3580_);
v___x_3582_ = v_reuseFailAlloc_3583_;
goto v_reusejp_3581_;
}
v_reusejp_3581_:
{
return v___x_3582_;
}
}
}
else
{
lean_object* v_a_3585_; lean_object* v___x_3587_; uint8_t v_isShared_3588_; uint8_t v_isSharedCheck_3592_; 
lean_dec(v___x_3570_);
lean_dec(v___x_3569_);
v_a_3585_ = lean_ctor_get(v___x_3571_, 0);
v_isSharedCheck_3592_ = !lean_is_exclusive(v___x_3571_);
if (v_isSharedCheck_3592_ == 0)
{
v___x_3587_ = v___x_3571_;
v_isShared_3588_ = v_isSharedCheck_3592_;
goto v_resetjp_3586_;
}
else
{
lean_inc(v_a_3585_);
lean_dec(v___x_3571_);
v___x_3587_ = lean_box(0);
v_isShared_3588_ = v_isSharedCheck_3592_;
goto v_resetjp_3586_;
}
v_resetjp_3586_:
{
lean_object* v___x_3590_; 
if (v_isShared_3588_ == 0)
{
v___x_3590_ = v___x_3587_;
goto v_reusejp_3589_;
}
else
{
lean_object* v_reuseFailAlloc_3591_; 
v_reuseFailAlloc_3591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3591_, 0, v_a_3585_);
v___x_3590_ = v_reuseFailAlloc_3591_;
goto v_reusejp_3589_;
}
v_reusejp_3589_:
{
return v___x_3590_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_liftLets___boxed(lean_object* v_e_3595_, lean_object* v_config_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_, lean_object* v_a_3601_){
_start:
{
lean_object* v_res_3602_; 
v_res_3602_ = l_Lean_Meta_liftLets(v_e_3595_, v_config_3596_, v_a_3597_, v_a_3598_, v_a_3599_, v_a_3600_);
lean_dec(v_a_3600_);
lean_dec_ref(v_a_3599_);
lean_dec(v_a_3598_);
lean_dec_ref(v_a_3597_);
return v_res_3602_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1(void){
_start:
{
lean_object* v___x_3604_; lean_object* v___x_3605_; 
v___x_3604_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__0));
v___x_3605_ = l_Lean_stringToMessageData(v___x_3604_);
return v___x_3605_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2(void){
_start:
{
lean_object* v___x_3606_; lean_object* v___x_3607_; 
v___x_3606_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1);
v___x_3607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3607_, 0, v___x_3606_);
return v___x_3607_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(lean_object* v_tactic_3608_, lean_object* v_mvarId_3609_, lean_object* v_a_3610_, lean_object* v_a_3611_, lean_object* v_a_3612_, lean_object* v_a_3613_){
_start:
{
lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; 
v___x_3615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3615_, 0, v_mvarId_3609_);
v___x_3616_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2, &l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2);
v___x_3617_ = l_Lean_Meta_throwTacticEx___redArg(v_tactic_3608_, v___x_3615_, v___x_3616_, v_a_3610_, v_a_3611_, v_a_3612_, v_a_3613_);
return v___x_3617_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___boxed(lean_object* v_tactic_3618_, lean_object* v_mvarId_3619_, lean_object* v_a_3620_, lean_object* v_a_3621_, lean_object* v_a_3622_, lean_object* v_a_3623_, lean_object* v_a_3624_){
_start:
{
lean_object* v_res_3625_; 
v_res_3625_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v_tactic_3618_, v_mvarId_3619_, v_a_3620_, v_a_3621_, v_a_3622_, v_a_3623_);
lean_dec(v_a_3623_);
lean_dec_ref(v_a_3622_);
lean_dec(v_a_3621_);
lean_dec_ref(v_a_3620_);
return v_res_3625_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress(lean_object* v_00_u03b1_3626_, lean_object* v_tactic_3627_, lean_object* v_mvarId_3628_, lean_object* v_a_3629_, lean_object* v_a_3630_, lean_object* v_a_3631_, lean_object* v_a_3632_){
_start:
{
lean_object* v___x_3634_; 
v___x_3634_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v_tactic_3627_, v_mvarId_3628_, v_a_3629_, v_a_3630_, v_a_3631_, v_a_3632_);
return v___x_3634_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___boxed(lean_object* v_00_u03b1_3635_, lean_object* v_tactic_3636_, lean_object* v_mvarId_3637_, lean_object* v_a_3638_, lean_object* v_a_3639_, lean_object* v_a_3640_, lean_object* v_a_3641_, lean_object* v_a_3642_){
_start:
{
lean_object* v_res_3643_; 
v_res_3643_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress(v_00_u03b1_3635_, v_tactic_3636_, v_mvarId_3637_, v_a_3638_, v_a_3639_, v_a_3640_, v_a_3641_);
lean_dec(v_a_3641_);
lean_dec_ref(v_a_3640_);
lean_dec(v_a_3639_);
lean_dec_ref(v_a_3638_);
return v_res_3643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0(lean_object* v_k_3644_, lean_object* v_b_3645_, lean_object* v_c_3646_, lean_object* v_d_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_){
_start:
{
lean_object* v___x_3653_; 
lean_inc(v___y_3651_);
lean_inc_ref(v___y_3650_);
lean_inc(v___y_3649_);
lean_inc_ref(v___y_3648_);
v___x_3653_ = lean_apply_8(v_k_3644_, v_b_3645_, v_c_3646_, v_d_3647_, v___y_3648_, v___y_3649_, v___y_3650_, v___y_3651_, lean_box(0));
return v___x_3653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0___boxed(lean_object* v_k_3654_, lean_object* v_b_3655_, lean_object* v_c_3656_, lean_object* v_d_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_){
_start:
{
lean_object* v_res_3663_; 
v_res_3663_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0(v_k_3654_, v_b_3655_, v_c_3656_, v_d_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
lean_dec(v___y_3661_);
lean_dec_ref(v___y_3660_);
lean_dec(v___y_3659_);
lean_dec_ref(v___y_3658_);
return v_res_3663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(lean_object* v_es_3664_, lean_object* v_givenNames_3665_, lean_object* v_k_3666_, lean_object* v_config_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_){
_start:
{
lean_object* v___f_3673_; lean_object* v___x_3674_; 
v___f_3673_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_3673_, 0, v_k_3666_);
v___x_3674_ = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3664_, v_givenNames_3665_, v___f_3673_, v_config_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_);
if (lean_obj_tag(v___x_3674_) == 0)
{
lean_object* v_a_3675_; lean_object* v___x_3677_; uint8_t v_isShared_3678_; uint8_t v_isSharedCheck_3682_; 
v_a_3675_ = lean_ctor_get(v___x_3674_, 0);
v_isSharedCheck_3682_ = !lean_is_exclusive(v___x_3674_);
if (v_isSharedCheck_3682_ == 0)
{
v___x_3677_ = v___x_3674_;
v_isShared_3678_ = v_isSharedCheck_3682_;
goto v_resetjp_3676_;
}
else
{
lean_inc(v_a_3675_);
lean_dec(v___x_3674_);
v___x_3677_ = lean_box(0);
v_isShared_3678_ = v_isSharedCheck_3682_;
goto v_resetjp_3676_;
}
v_resetjp_3676_:
{
lean_object* v___x_3680_; 
if (v_isShared_3678_ == 0)
{
v___x_3680_ = v___x_3677_;
goto v_reusejp_3679_;
}
else
{
lean_object* v_reuseFailAlloc_3681_; 
v_reuseFailAlloc_3681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3681_, 0, v_a_3675_);
v___x_3680_ = v_reuseFailAlloc_3681_;
goto v_reusejp_3679_;
}
v_reusejp_3679_:
{
return v___x_3680_;
}
}
}
else
{
lean_object* v_a_3683_; lean_object* v___x_3685_; uint8_t v_isShared_3686_; uint8_t v_isSharedCheck_3690_; 
v_a_3683_ = lean_ctor_get(v___x_3674_, 0);
v_isSharedCheck_3690_ = !lean_is_exclusive(v___x_3674_);
if (v_isSharedCheck_3690_ == 0)
{
v___x_3685_ = v___x_3674_;
v_isShared_3686_ = v_isSharedCheck_3690_;
goto v_resetjp_3684_;
}
else
{
lean_inc(v_a_3683_);
lean_dec(v___x_3674_);
v___x_3685_ = lean_box(0);
v_isShared_3686_ = v_isSharedCheck_3690_;
goto v_resetjp_3684_;
}
v_resetjp_3684_:
{
lean_object* v___x_3688_; 
if (v_isShared_3686_ == 0)
{
v___x_3688_ = v___x_3685_;
goto v_reusejp_3687_;
}
else
{
lean_object* v_reuseFailAlloc_3689_; 
v_reuseFailAlloc_3689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3689_, 0, v_a_3683_);
v___x_3688_ = v_reuseFailAlloc_3689_;
goto v_reusejp_3687_;
}
v_reusejp_3687_:
{
return v___x_3688_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___boxed(lean_object* v_es_3691_, lean_object* v_givenNames_3692_, lean_object* v_k_3693_, lean_object* v_config_3694_, lean_object* v___y_3695_, lean_object* v___y_3696_, lean_object* v___y_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_){
_start:
{
lean_object* v_res_3700_; 
v_res_3700_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v_es_3691_, v_givenNames_3692_, v_k_3693_, v_config_3694_, v___y_3695_, v___y_3696_, v___y_3697_, v___y_3698_);
lean_dec(v___y_3698_);
lean_dec_ref(v___y_3697_);
lean_dec(v___y_3696_);
lean_dec_ref(v___y_3695_);
lean_dec_ref(v_config_3694_);
return v_res_3700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2(lean_object* v_00_u03b1_3701_, lean_object* v_es_3702_, lean_object* v_givenNames_3703_, lean_object* v_k_3704_, lean_object* v_config_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_){
_start:
{
lean_object* v___x_3711_; 
v___x_3711_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v_es_3702_, v_givenNames_3703_, v_k_3704_, v_config_3705_, v___y_3706_, v___y_3707_, v___y_3708_, v___y_3709_);
return v___x_3711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___boxed(lean_object* v_00_u03b1_3712_, lean_object* v_es_3713_, lean_object* v_givenNames_3714_, lean_object* v_k_3715_, lean_object* v_config_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_){
_start:
{
lean_object* v_res_3722_; 
v_res_3722_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2(v_00_u03b1_3712_, v_es_3713_, v_givenNames_3714_, v_k_3715_, v_config_3716_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_);
lean_dec(v___y_3720_);
lean_dec_ref(v___y_3719_);
lean_dec(v___y_3718_);
lean_dec_ref(v___y_3717_);
lean_dec_ref(v_config_3716_);
return v_res_3722_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(lean_object* v_mvarId_3723_, lean_object* v_x_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_){
_start:
{
lean_object* v___x_3730_; 
v___x_3730_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3723_, v_x_3724_, v___y_3725_, v___y_3726_, v___y_3727_, v___y_3728_);
if (lean_obj_tag(v___x_3730_) == 0)
{
lean_object* v_a_3731_; lean_object* v___x_3733_; uint8_t v_isShared_3734_; uint8_t v_isSharedCheck_3738_; 
v_a_3731_ = lean_ctor_get(v___x_3730_, 0);
v_isSharedCheck_3738_ = !lean_is_exclusive(v___x_3730_);
if (v_isSharedCheck_3738_ == 0)
{
v___x_3733_ = v___x_3730_;
v_isShared_3734_ = v_isSharedCheck_3738_;
goto v_resetjp_3732_;
}
else
{
lean_inc(v_a_3731_);
lean_dec(v___x_3730_);
v___x_3733_ = lean_box(0);
v_isShared_3734_ = v_isSharedCheck_3738_;
goto v_resetjp_3732_;
}
v_resetjp_3732_:
{
lean_object* v___x_3736_; 
if (v_isShared_3734_ == 0)
{
v___x_3736_ = v___x_3733_;
goto v_reusejp_3735_;
}
else
{
lean_object* v_reuseFailAlloc_3737_; 
v_reuseFailAlloc_3737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3737_, 0, v_a_3731_);
v___x_3736_ = v_reuseFailAlloc_3737_;
goto v_reusejp_3735_;
}
v_reusejp_3735_:
{
return v___x_3736_;
}
}
}
else
{
lean_object* v_a_3739_; lean_object* v___x_3741_; uint8_t v_isShared_3742_; uint8_t v_isSharedCheck_3746_; 
v_a_3739_ = lean_ctor_get(v___x_3730_, 0);
v_isSharedCheck_3746_ = !lean_is_exclusive(v___x_3730_);
if (v_isSharedCheck_3746_ == 0)
{
v___x_3741_ = v___x_3730_;
v_isShared_3742_ = v_isSharedCheck_3746_;
goto v_resetjp_3740_;
}
else
{
lean_inc(v_a_3739_);
lean_dec(v___x_3730_);
v___x_3741_ = lean_box(0);
v_isShared_3742_ = v_isSharedCheck_3746_;
goto v_resetjp_3740_;
}
v_resetjp_3740_:
{
lean_object* v___x_3744_; 
if (v_isShared_3742_ == 0)
{
v___x_3744_ = v___x_3741_;
goto v_reusejp_3743_;
}
else
{
lean_object* v_reuseFailAlloc_3745_; 
v_reuseFailAlloc_3745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3745_, 0, v_a_3739_);
v___x_3744_ = v_reuseFailAlloc_3745_;
goto v_reusejp_3743_;
}
v_reusejp_3743_:
{
return v___x_3744_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg___boxed(lean_object* v_mvarId_3747_, lean_object* v_x_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_){
_start:
{
lean_object* v_res_3754_; 
v_res_3754_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_3747_, v_x_3748_, v___y_3749_, v___y_3750_, v___y_3751_, v___y_3752_);
lean_dec(v___y_3752_);
lean_dec_ref(v___y_3751_);
lean_dec(v___y_3750_);
lean_dec_ref(v___y_3749_);
return v_res_3754_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3(lean_object* v_00_u03b1_3755_, lean_object* v_mvarId_3756_, lean_object* v_x_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_){
_start:
{
lean_object* v___x_3763_; 
v___x_3763_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_3756_, v_x_3757_, v___y_3758_, v___y_3759_, v___y_3760_, v___y_3761_);
return v___x_3763_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___boxed(lean_object* v_00_u03b1_3764_, lean_object* v_mvarId_3765_, lean_object* v_x_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_){
_start:
{
lean_object* v_res_3772_; 
v_res_3772_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3(v_00_u03b1_3764_, v_mvarId_3765_, v_x_3766_, v___y_3767_, v___y_3768_, v___y_3769_, v___y_3770_);
lean_dec(v___y_3770_);
lean_dec_ref(v___y_3769_);
lean_dec(v___y_3768_);
lean_dec_ref(v___y_3767_);
return v_res_3772_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_x_3773_, lean_object* v_x_3774_, lean_object* v_x_3775_, lean_object* v_x_3776_){
_start:
{
lean_object* v_ks_3777_; lean_object* v_vs_3778_; lean_object* v___x_3780_; uint8_t v_isShared_3781_; uint8_t v_isSharedCheck_3802_; 
v_ks_3777_ = lean_ctor_get(v_x_3773_, 0);
v_vs_3778_ = lean_ctor_get(v_x_3773_, 1);
v_isSharedCheck_3802_ = !lean_is_exclusive(v_x_3773_);
if (v_isSharedCheck_3802_ == 0)
{
v___x_3780_ = v_x_3773_;
v_isShared_3781_ = v_isSharedCheck_3802_;
goto v_resetjp_3779_;
}
else
{
lean_inc(v_vs_3778_);
lean_inc(v_ks_3777_);
lean_dec(v_x_3773_);
v___x_3780_ = lean_box(0);
v_isShared_3781_ = v_isSharedCheck_3802_;
goto v_resetjp_3779_;
}
v_resetjp_3779_:
{
lean_object* v___x_3782_; uint8_t v___x_3783_; 
v___x_3782_ = lean_array_get_size(v_ks_3777_);
v___x_3783_ = lean_nat_dec_lt(v_x_3774_, v___x_3782_);
if (v___x_3783_ == 0)
{
lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3787_; 
lean_dec(v_x_3774_);
v___x_3784_ = lean_array_push(v_ks_3777_, v_x_3775_);
v___x_3785_ = lean_array_push(v_vs_3778_, v_x_3776_);
if (v_isShared_3781_ == 0)
{
lean_ctor_set(v___x_3780_, 1, v___x_3785_);
lean_ctor_set(v___x_3780_, 0, v___x_3784_);
v___x_3787_ = v___x_3780_;
goto v_reusejp_3786_;
}
else
{
lean_object* v_reuseFailAlloc_3788_; 
v_reuseFailAlloc_3788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3788_, 0, v___x_3784_);
lean_ctor_set(v_reuseFailAlloc_3788_, 1, v___x_3785_);
v___x_3787_ = v_reuseFailAlloc_3788_;
goto v_reusejp_3786_;
}
v_reusejp_3786_:
{
return v___x_3787_;
}
}
else
{
lean_object* v_k_x27_3789_; uint8_t v___x_3790_; 
v_k_x27_3789_ = lean_array_fget_borrowed(v_ks_3777_, v_x_3774_);
v___x_3790_ = l_Lean_instBEqMVarId_beq(v_x_3775_, v_k_x27_3789_);
if (v___x_3790_ == 0)
{
lean_object* v___x_3792_; 
if (v_isShared_3781_ == 0)
{
v___x_3792_ = v___x_3780_;
goto v_reusejp_3791_;
}
else
{
lean_object* v_reuseFailAlloc_3796_; 
v_reuseFailAlloc_3796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3796_, 0, v_ks_3777_);
lean_ctor_set(v_reuseFailAlloc_3796_, 1, v_vs_3778_);
v___x_3792_ = v_reuseFailAlloc_3796_;
goto v_reusejp_3791_;
}
v_reusejp_3791_:
{
lean_object* v___x_3793_; lean_object* v___x_3794_; 
v___x_3793_ = lean_unsigned_to_nat(1u);
v___x_3794_ = lean_nat_add(v_x_3774_, v___x_3793_);
lean_dec(v_x_3774_);
v_x_3773_ = v___x_3792_;
v_x_3774_ = v___x_3794_;
goto _start;
}
}
else
{
lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3800_; 
v___x_3797_ = lean_array_fset(v_ks_3777_, v_x_3774_, v_x_3775_);
v___x_3798_ = lean_array_fset(v_vs_3778_, v_x_3774_, v_x_3776_);
lean_dec(v_x_3774_);
if (v_isShared_3781_ == 0)
{
lean_ctor_set(v___x_3780_, 1, v___x_3798_);
lean_ctor_set(v___x_3780_, 0, v___x_3797_);
v___x_3800_ = v___x_3780_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v___x_3797_);
lean_ctor_set(v_reuseFailAlloc_3801_, 1, v___x_3798_);
v___x_3800_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
return v___x_3800_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(lean_object* v_n_3803_, lean_object* v_k_3804_, lean_object* v_v_3805_){
_start:
{
lean_object* v___x_3806_; lean_object* v___x_3807_; 
v___x_3806_ = lean_unsigned_to_nat(0u);
v___x_3807_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(v_n_3803_, v___x_3806_, v_k_3804_, v_v_3805_);
return v___x_3807_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_3808_; 
v___x_3808_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_3808_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(lean_object* v_x_3809_, size_t v_x_3810_, size_t v_x_3811_, lean_object* v_x_3812_, lean_object* v_x_3813_){
_start:
{
if (lean_obj_tag(v_x_3809_) == 0)
{
lean_object* v_es_3814_; size_t v___x_3815_; size_t v___x_3816_; lean_object* v_j_3817_; lean_object* v___x_3818_; uint8_t v___x_3819_; 
v_es_3814_ = lean_ctor_get(v_x_3809_, 0);
v___x_3815_ = ((size_t)31ULL);
v___x_3816_ = lean_usize_land(v_x_3810_, v___x_3815_);
v_j_3817_ = lean_usize_to_nat(v___x_3816_);
v___x_3818_ = lean_array_get_size(v_es_3814_);
v___x_3819_ = lean_nat_dec_lt(v_j_3817_, v___x_3818_);
if (v___x_3819_ == 0)
{
lean_dec(v_j_3817_);
lean_dec(v_x_3813_);
lean_dec(v_x_3812_);
return v_x_3809_;
}
else
{
lean_object* v___x_3821_; uint8_t v_isShared_3822_; uint8_t v_isSharedCheck_3858_; 
lean_inc_ref(v_es_3814_);
v_isSharedCheck_3858_ = !lean_is_exclusive(v_x_3809_);
if (v_isSharedCheck_3858_ == 0)
{
lean_object* v_unused_3859_; 
v_unused_3859_ = lean_ctor_get(v_x_3809_, 0);
lean_dec(v_unused_3859_);
v___x_3821_ = v_x_3809_;
v_isShared_3822_ = v_isSharedCheck_3858_;
goto v_resetjp_3820_;
}
else
{
lean_dec(v_x_3809_);
v___x_3821_ = lean_box(0);
v_isShared_3822_ = v_isSharedCheck_3858_;
goto v_resetjp_3820_;
}
v_resetjp_3820_:
{
lean_object* v_v_3823_; lean_object* v___x_3824_; lean_object* v_xs_x27_3825_; lean_object* v___y_3827_; 
v_v_3823_ = lean_array_fget(v_es_3814_, v_j_3817_);
v___x_3824_ = lean_box(0);
v_xs_x27_3825_ = lean_array_fset(v_es_3814_, v_j_3817_, v___x_3824_);
switch(lean_obj_tag(v_v_3823_))
{
case 0:
{
lean_object* v_key_3832_; lean_object* v_val_3833_; lean_object* v___x_3835_; uint8_t v_isShared_3836_; uint8_t v_isSharedCheck_3843_; 
v_key_3832_ = lean_ctor_get(v_v_3823_, 0);
v_val_3833_ = lean_ctor_get(v_v_3823_, 1);
v_isSharedCheck_3843_ = !lean_is_exclusive(v_v_3823_);
if (v_isSharedCheck_3843_ == 0)
{
v___x_3835_ = v_v_3823_;
v_isShared_3836_ = v_isSharedCheck_3843_;
goto v_resetjp_3834_;
}
else
{
lean_inc(v_val_3833_);
lean_inc(v_key_3832_);
lean_dec(v_v_3823_);
v___x_3835_ = lean_box(0);
v_isShared_3836_ = v_isSharedCheck_3843_;
goto v_resetjp_3834_;
}
v_resetjp_3834_:
{
uint8_t v___x_3837_; 
v___x_3837_ = l_Lean_instBEqMVarId_beq(v_x_3812_, v_key_3832_);
if (v___x_3837_ == 0)
{
lean_object* v___x_3838_; lean_object* v___x_3839_; 
lean_del_object(v___x_3835_);
v___x_3838_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3832_, v_val_3833_, v_x_3812_, v_x_3813_);
v___x_3839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3839_, 0, v___x_3838_);
v___y_3827_ = v___x_3839_;
goto v___jp_3826_;
}
else
{
lean_object* v___x_3841_; 
lean_dec(v_val_3833_);
lean_dec(v_key_3832_);
if (v_isShared_3836_ == 0)
{
lean_ctor_set(v___x_3835_, 1, v_x_3813_);
lean_ctor_set(v___x_3835_, 0, v_x_3812_);
v___x_3841_ = v___x_3835_;
goto v_reusejp_3840_;
}
else
{
lean_object* v_reuseFailAlloc_3842_; 
v_reuseFailAlloc_3842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3842_, 0, v_x_3812_);
lean_ctor_set(v_reuseFailAlloc_3842_, 1, v_x_3813_);
v___x_3841_ = v_reuseFailAlloc_3842_;
goto v_reusejp_3840_;
}
v_reusejp_3840_:
{
v___y_3827_ = v___x_3841_;
goto v___jp_3826_;
}
}
}
}
case 1:
{
lean_object* v_node_3844_; lean_object* v___x_3846_; uint8_t v_isShared_3847_; uint8_t v_isSharedCheck_3856_; 
v_node_3844_ = lean_ctor_get(v_v_3823_, 0);
v_isSharedCheck_3856_ = !lean_is_exclusive(v_v_3823_);
if (v_isSharedCheck_3856_ == 0)
{
v___x_3846_ = v_v_3823_;
v_isShared_3847_ = v_isSharedCheck_3856_;
goto v_resetjp_3845_;
}
else
{
lean_inc(v_node_3844_);
lean_dec(v_v_3823_);
v___x_3846_ = lean_box(0);
v_isShared_3847_ = v_isSharedCheck_3856_;
goto v_resetjp_3845_;
}
v_resetjp_3845_:
{
size_t v___x_3848_; size_t v___x_3849_; size_t v___x_3850_; size_t v___x_3851_; lean_object* v___x_3852_; lean_object* v___x_3854_; 
v___x_3848_ = ((size_t)5ULL);
v___x_3849_ = lean_usize_shift_right(v_x_3810_, v___x_3848_);
v___x_3850_ = ((size_t)1ULL);
v___x_3851_ = lean_usize_add(v_x_3811_, v___x_3850_);
v___x_3852_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_node_3844_, v___x_3849_, v___x_3851_, v_x_3812_, v_x_3813_);
if (v_isShared_3847_ == 0)
{
lean_ctor_set(v___x_3846_, 0, v___x_3852_);
v___x_3854_ = v___x_3846_;
goto v_reusejp_3853_;
}
else
{
lean_object* v_reuseFailAlloc_3855_; 
v_reuseFailAlloc_3855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3855_, 0, v___x_3852_);
v___x_3854_ = v_reuseFailAlloc_3855_;
goto v_reusejp_3853_;
}
v_reusejp_3853_:
{
v___y_3827_ = v___x_3854_;
goto v___jp_3826_;
}
}
}
default: 
{
lean_object* v___x_3857_; 
v___x_3857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3857_, 0, v_x_3812_);
lean_ctor_set(v___x_3857_, 1, v_x_3813_);
v___y_3827_ = v___x_3857_;
goto v___jp_3826_;
}
}
v___jp_3826_:
{
lean_object* v___x_3828_; lean_object* v___x_3830_; 
v___x_3828_ = lean_array_fset(v_xs_x27_3825_, v_j_3817_, v___y_3827_);
lean_dec(v_j_3817_);
if (v_isShared_3822_ == 0)
{
lean_ctor_set(v___x_3821_, 0, v___x_3828_);
v___x_3830_ = v___x_3821_;
goto v_reusejp_3829_;
}
else
{
lean_object* v_reuseFailAlloc_3831_; 
v_reuseFailAlloc_3831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3831_, 0, v___x_3828_);
v___x_3830_ = v_reuseFailAlloc_3831_;
goto v_reusejp_3829_;
}
v_reusejp_3829_:
{
return v___x_3830_;
}
}
}
}
}
else
{
lean_object* v_ks_3860_; lean_object* v_vs_3861_; lean_object* v___x_3863_; uint8_t v_isShared_3864_; uint8_t v_isSharedCheck_3879_; 
v_ks_3860_ = lean_ctor_get(v_x_3809_, 0);
v_vs_3861_ = lean_ctor_get(v_x_3809_, 1);
v_isSharedCheck_3879_ = !lean_is_exclusive(v_x_3809_);
if (v_isSharedCheck_3879_ == 0)
{
v___x_3863_ = v_x_3809_;
v_isShared_3864_ = v_isSharedCheck_3879_;
goto v_resetjp_3862_;
}
else
{
lean_inc(v_vs_3861_);
lean_inc(v_ks_3860_);
lean_dec(v_x_3809_);
v___x_3863_ = lean_box(0);
v_isShared_3864_ = v_isSharedCheck_3879_;
goto v_resetjp_3862_;
}
v_resetjp_3862_:
{
lean_object* v___x_3866_; 
if (v_isShared_3864_ == 0)
{
v___x_3866_ = v___x_3863_;
goto v_reusejp_3865_;
}
else
{
lean_object* v_reuseFailAlloc_3878_; 
v_reuseFailAlloc_3878_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3878_, 0, v_ks_3860_);
lean_ctor_set(v_reuseFailAlloc_3878_, 1, v_vs_3861_);
v___x_3866_ = v_reuseFailAlloc_3878_;
goto v_reusejp_3865_;
}
v_reusejp_3865_:
{
lean_object* v_newNode_3867_; size_t v___x_3868_; uint8_t v___x_3869_; 
v_newNode_3867_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(v___x_3866_, v_x_3812_, v_x_3813_);
v___x_3868_ = ((size_t)7ULL);
v___x_3869_ = lean_usize_dec_le(v___x_3868_, v_x_3811_);
if (v___x_3869_ == 0)
{
lean_object* v___x_3870_; lean_object* v___x_3871_; uint8_t v___x_3872_; 
v___x_3870_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3867_);
v___x_3871_ = lean_unsigned_to_nat(4u);
v___x_3872_ = lean_nat_dec_lt(v___x_3870_, v___x_3871_);
lean_dec(v___x_3870_);
if (v___x_3872_ == 0)
{
lean_object* v_ks_3873_; lean_object* v_vs_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; 
v_ks_3873_ = lean_ctor_get(v_newNode_3867_, 0);
lean_inc_ref(v_ks_3873_);
v_vs_3874_ = lean_ctor_get(v_newNode_3867_, 1);
lean_inc_ref(v_vs_3874_);
lean_dec_ref(v_newNode_3867_);
v___x_3875_ = lean_unsigned_to_nat(0u);
v___x_3876_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0);
v___x_3877_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_x_3811_, v_ks_3873_, v_vs_3874_, v___x_3875_, v___x_3876_);
lean_dec_ref(v_vs_3874_);
lean_dec_ref(v_ks_3873_);
return v___x_3877_;
}
else
{
return v_newNode_3867_;
}
}
else
{
return v_newNode_3867_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(size_t v_depth_3880_, lean_object* v_keys_3881_, lean_object* v_vals_3882_, lean_object* v_i_3883_, lean_object* v_entries_3884_){
_start:
{
lean_object* v___x_3885_; uint8_t v___x_3886_; 
v___x_3885_ = lean_array_get_size(v_keys_3881_);
v___x_3886_ = lean_nat_dec_lt(v_i_3883_, v___x_3885_);
if (v___x_3886_ == 0)
{
lean_dec(v_i_3883_);
return v_entries_3884_;
}
else
{
lean_object* v_k_3887_; lean_object* v_v_3888_; uint64_t v___x_3889_; size_t v_h_3890_; size_t v___x_3891_; lean_object* v___x_3892_; size_t v___x_3893_; size_t v___x_3894_; size_t v___x_3895_; size_t v_h_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; 
v_k_3887_ = lean_array_fget_borrowed(v_keys_3881_, v_i_3883_);
v_v_3888_ = lean_array_fget_borrowed(v_vals_3882_, v_i_3883_);
v___x_3889_ = l_Lean_instHashableMVarId_hash(v_k_3887_);
v_h_3890_ = lean_uint64_to_usize(v___x_3889_);
v___x_3891_ = ((size_t)5ULL);
v___x_3892_ = lean_unsigned_to_nat(1u);
v___x_3893_ = ((size_t)1ULL);
v___x_3894_ = lean_usize_sub(v_depth_3880_, v___x_3893_);
v___x_3895_ = lean_usize_mul(v___x_3891_, v___x_3894_);
v_h_3896_ = lean_usize_shift_right(v_h_3890_, v___x_3895_);
v___x_3897_ = lean_nat_add(v_i_3883_, v___x_3892_);
lean_dec(v_i_3883_);
lean_inc(v_v_3888_);
lean_inc(v_k_3887_);
v___x_3898_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_entries_3884_, v_h_3896_, v_depth_3880_, v_k_3887_, v_v_3888_);
v_i_3883_ = v___x_3897_;
v_entries_3884_ = v___x_3898_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg___boxed(lean_object* v_depth_3900_, lean_object* v_keys_3901_, lean_object* v_vals_3902_, lean_object* v_i_3903_, lean_object* v_entries_3904_){
_start:
{
size_t v_depth_boxed_3905_; lean_object* v_res_3906_; 
v_depth_boxed_3905_ = lean_unbox_usize(v_depth_3900_);
lean_dec(v_depth_3900_);
v_res_3906_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_depth_boxed_3905_, v_keys_3901_, v_vals_3902_, v_i_3903_, v_entries_3904_);
lean_dec_ref(v_vals_3902_);
lean_dec_ref(v_keys_3901_);
return v_res_3906_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_x_3907_, lean_object* v_x_3908_, lean_object* v_x_3909_, lean_object* v_x_3910_, lean_object* v_x_3911_){
_start:
{
size_t v_x_2298__boxed_3912_; size_t v_x_2299__boxed_3913_; lean_object* v_res_3914_; 
v_x_2298__boxed_3912_ = lean_unbox_usize(v_x_3908_);
lean_dec(v_x_3908_);
v_x_2299__boxed_3913_ = lean_unbox_usize(v_x_3909_);
lean_dec(v_x_3909_);
v_res_3914_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_3907_, v_x_2298__boxed_3912_, v_x_2299__boxed_3913_, v_x_3910_, v_x_3911_);
return v_res_3914_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(lean_object* v_x_3915_, lean_object* v_x_3916_, lean_object* v_x_3917_){
_start:
{
uint64_t v___x_3918_; size_t v___x_3919_; size_t v___x_3920_; lean_object* v___x_3921_; 
v___x_3918_ = l_Lean_instHashableMVarId_hash(v_x_3916_);
v___x_3919_ = lean_uint64_to_usize(v___x_3918_);
v___x_3920_ = ((size_t)1ULL);
v___x_3921_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_3915_, v___x_3919_, v___x_3920_, v_x_3916_, v_x_3917_);
return v___x_3921_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(lean_object* v_mvarId_3922_, lean_object* v_val_3923_, lean_object* v___y_3924_){
_start:
{
lean_object* v___x_3926_; lean_object* v_mctx_3927_; lean_object* v_cache_3928_; lean_object* v_zetaDeltaFVarIds_3929_; lean_object* v_postponed_3930_; lean_object* v_diag_3931_; lean_object* v___x_3933_; uint8_t v_isShared_3934_; uint8_t v_isSharedCheck_3960_; 
v___x_3926_ = lean_st_ref_take(v___y_3924_);
v_mctx_3927_ = lean_ctor_get(v___x_3926_, 0);
v_cache_3928_ = lean_ctor_get(v___x_3926_, 1);
v_zetaDeltaFVarIds_3929_ = lean_ctor_get(v___x_3926_, 2);
v_postponed_3930_ = lean_ctor_get(v___x_3926_, 3);
v_diag_3931_ = lean_ctor_get(v___x_3926_, 4);
v_isSharedCheck_3960_ = !lean_is_exclusive(v___x_3926_);
if (v_isSharedCheck_3960_ == 0)
{
v___x_3933_ = v___x_3926_;
v_isShared_3934_ = v_isSharedCheck_3960_;
goto v_resetjp_3932_;
}
else
{
lean_inc(v_diag_3931_);
lean_inc(v_postponed_3930_);
lean_inc(v_zetaDeltaFVarIds_3929_);
lean_inc(v_cache_3928_);
lean_inc(v_mctx_3927_);
lean_dec(v___x_3926_);
v___x_3933_ = lean_box(0);
v_isShared_3934_ = v_isSharedCheck_3960_;
goto v_resetjp_3932_;
}
v_resetjp_3932_:
{
lean_object* v_depth_3935_; lean_object* v_levelAssignDepth_3936_; lean_object* v_lmvarCounter_3937_; lean_object* v_mvarCounter_3938_; lean_object* v_lDecls_3939_; lean_object* v_decls_3940_; lean_object* v_userNames_3941_; lean_object* v_lAssignment_3942_; lean_object* v_eAssignment_3943_; lean_object* v_dAssignment_3944_; lean_object* v_instanceTypedMVars_3945_; lean_object* v___x_3947_; uint8_t v_isShared_3948_; uint8_t v_isSharedCheck_3959_; 
v_depth_3935_ = lean_ctor_get(v_mctx_3927_, 0);
v_levelAssignDepth_3936_ = lean_ctor_get(v_mctx_3927_, 1);
v_lmvarCounter_3937_ = lean_ctor_get(v_mctx_3927_, 2);
v_mvarCounter_3938_ = lean_ctor_get(v_mctx_3927_, 3);
v_lDecls_3939_ = lean_ctor_get(v_mctx_3927_, 4);
v_decls_3940_ = lean_ctor_get(v_mctx_3927_, 5);
v_userNames_3941_ = lean_ctor_get(v_mctx_3927_, 6);
v_lAssignment_3942_ = lean_ctor_get(v_mctx_3927_, 7);
v_eAssignment_3943_ = lean_ctor_get(v_mctx_3927_, 8);
v_dAssignment_3944_ = lean_ctor_get(v_mctx_3927_, 9);
v_instanceTypedMVars_3945_ = lean_ctor_get(v_mctx_3927_, 10);
v_isSharedCheck_3959_ = !lean_is_exclusive(v_mctx_3927_);
if (v_isSharedCheck_3959_ == 0)
{
v___x_3947_ = v_mctx_3927_;
v_isShared_3948_ = v_isSharedCheck_3959_;
goto v_resetjp_3946_;
}
else
{
lean_inc(v_instanceTypedMVars_3945_);
lean_inc(v_dAssignment_3944_);
lean_inc(v_eAssignment_3943_);
lean_inc(v_lAssignment_3942_);
lean_inc(v_userNames_3941_);
lean_inc(v_decls_3940_);
lean_inc(v_lDecls_3939_);
lean_inc(v_mvarCounter_3938_);
lean_inc(v_lmvarCounter_3937_);
lean_inc(v_levelAssignDepth_3936_);
lean_inc(v_depth_3935_);
lean_dec(v_mctx_3927_);
v___x_3947_ = lean_box(0);
v_isShared_3948_ = v_isSharedCheck_3959_;
goto v_resetjp_3946_;
}
v_resetjp_3946_:
{
lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3952_; 
v___x_3949_ = lean_box(0);
v___x_3950_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(v_eAssignment_3943_, v_mvarId_3922_, v_val_3923_);
if (v_isShared_3948_ == 0)
{
lean_ctor_set(v___x_3947_, 8, v___x_3950_);
v___x_3952_ = v___x_3947_;
goto v_reusejp_3951_;
}
else
{
lean_object* v_reuseFailAlloc_3958_; 
v_reuseFailAlloc_3958_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_3958_, 0, v_depth_3935_);
lean_ctor_set(v_reuseFailAlloc_3958_, 1, v_levelAssignDepth_3936_);
lean_ctor_set(v_reuseFailAlloc_3958_, 2, v_lmvarCounter_3937_);
lean_ctor_set(v_reuseFailAlloc_3958_, 3, v_mvarCounter_3938_);
lean_ctor_set(v_reuseFailAlloc_3958_, 4, v_lDecls_3939_);
lean_ctor_set(v_reuseFailAlloc_3958_, 5, v_decls_3940_);
lean_ctor_set(v_reuseFailAlloc_3958_, 6, v_userNames_3941_);
lean_ctor_set(v_reuseFailAlloc_3958_, 7, v_lAssignment_3942_);
lean_ctor_set(v_reuseFailAlloc_3958_, 8, v___x_3950_);
lean_ctor_set(v_reuseFailAlloc_3958_, 9, v_dAssignment_3944_);
lean_ctor_set(v_reuseFailAlloc_3958_, 10, v_instanceTypedMVars_3945_);
v___x_3952_ = v_reuseFailAlloc_3958_;
goto v_reusejp_3951_;
}
v_reusejp_3951_:
{
lean_object* v___x_3954_; 
if (v_isShared_3934_ == 0)
{
lean_ctor_set(v___x_3933_, 0, v___x_3952_);
v___x_3954_ = v___x_3933_;
goto v_reusejp_3953_;
}
else
{
lean_object* v_reuseFailAlloc_3957_; 
v_reuseFailAlloc_3957_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3957_, 0, v___x_3952_);
lean_ctor_set(v_reuseFailAlloc_3957_, 1, v_cache_3928_);
lean_ctor_set(v_reuseFailAlloc_3957_, 2, v_zetaDeltaFVarIds_3929_);
lean_ctor_set(v_reuseFailAlloc_3957_, 3, v_postponed_3930_);
lean_ctor_set(v_reuseFailAlloc_3957_, 4, v_diag_3931_);
v___x_3954_ = v_reuseFailAlloc_3957_;
goto v_reusejp_3953_;
}
v_reusejp_3953_:
{
lean_object* v___x_3955_; lean_object* v___x_3956_; 
v___x_3955_ = lean_st_ref_put(v___y_3924_, v___x_3954_);
v___x_3956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3956_, 0, v___x_3949_);
return v___x_3956_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg___boxed(lean_object* v_mvarId_3961_, lean_object* v_val_3962_, lean_object* v___y_3963_, lean_object* v___y_3964_){
_start:
{
lean_object* v_res_3965_; 
v_res_3965_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_3961_, v_val_3962_, v___y_3963_);
lean_dec(v___y_3963_);
return v_res_3965_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(size_t v_sz_3966_, size_t v_i_3967_, lean_object* v_bs_3968_){
_start:
{
uint8_t v___x_3969_; 
v___x_3969_ = lean_usize_dec_lt(v_i_3967_, v_sz_3966_);
if (v___x_3969_ == 0)
{
return v_bs_3968_;
}
else
{
lean_object* v_v_3970_; lean_object* v___x_3971_; lean_object* v_bs_x27_3972_; lean_object* v___x_3973_; size_t v___x_3974_; size_t v___x_3975_; lean_object* v___x_3976_; 
v_v_3970_ = lean_array_uget(v_bs_3968_, v_i_3967_);
v___x_3971_ = lean_unsigned_to_nat(0u);
v_bs_x27_3972_ = lean_array_uset(v_bs_3968_, v_i_3967_, v___x_3971_);
v___x_3973_ = l_Lean_Expr_fvar___override(v_v_3970_);
v___x_3974_ = ((size_t)1ULL);
v___x_3975_ = lean_usize_add(v_i_3967_, v___x_3974_);
v___x_3976_ = lean_array_uset(v_bs_x27_3972_, v_i_3967_, v___x_3973_);
v_i_3967_ = v___x_3975_;
v_bs_3968_ = v___x_3976_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0___boxed(lean_object* v_sz_3978_, lean_object* v_i_3979_, lean_object* v_bs_3980_){
_start:
{
size_t v_sz_boxed_3981_; size_t v_i_boxed_3982_; lean_object* v_res_3983_; 
v_sz_boxed_3981_ = lean_unbox_usize(v_sz_3978_);
lean_dec(v_sz_3978_);
v_i_boxed_3982_ = lean_unbox_usize(v_i_3979_);
lean_dec(v_i_3979_);
v_res_3983_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_boxed_3981_, v_i_boxed_3982_, v_bs_3980_);
return v_res_3983_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__0(lean_object* v___x_3984_, lean_object* v_mvarId_3985_, lean_object* v_a_3986_, lean_object* v___x_3987_, lean_object* v_fvarIds_3988_, lean_object* v_es_3989_, lean_object* v_givenNames_x27_3990_, lean_object* v___y_3991_, lean_object* v___y_3992_, lean_object* v___y_3993_, lean_object* v___y_3994_){
_start:
{
lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_4047_; uint8_t v___x_4048_; 
v___x_3996_ = lean_unsigned_to_nat(0u);
v___x_3997_ = lean_array_get_borrowed(v___x_3984_, v_es_3989_, v___x_3996_);
v___x_4047_ = lean_array_get_size(v_fvarIds_3988_);
v___x_4048_ = lean_nat_dec_eq(v___x_4047_, v___x_3996_);
if (v___x_4048_ == 0)
{
lean_dec(v___x_3987_);
goto v___jp_3998_;
}
else
{
uint8_t v___x_4049_; 
v___x_4049_ = lean_expr_eqv(v_a_3986_, v___x_3997_);
if (v___x_4049_ == 0)
{
lean_dec(v___x_3987_);
goto v___jp_3998_;
}
else
{
lean_object* v___x_4050_; 
lean_inc(v_mvarId_3985_);
v___x_4050_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_3987_, v_mvarId_3985_, v___y_3991_, v___y_3992_, v___y_3993_, v___y_3994_);
if (lean_obj_tag(v___x_4050_) == 0)
{
lean_dec_ref_known(v___x_4050_, 1);
goto v___jp_3998_;
}
else
{
lean_object* v_a_4051_; lean_object* v___x_4053_; uint8_t v_isShared_4054_; uint8_t v_isSharedCheck_4058_; 
lean_dec(v_givenNames_x27_3990_);
lean_dec_ref(v_fvarIds_3988_);
lean_dec(v_mvarId_3985_);
v_a_4051_ = lean_ctor_get(v___x_4050_, 0);
v_isSharedCheck_4058_ = !lean_is_exclusive(v___x_4050_);
if (v_isSharedCheck_4058_ == 0)
{
v___x_4053_ = v___x_4050_;
v_isShared_4054_ = v_isSharedCheck_4058_;
goto v_resetjp_4052_;
}
else
{
lean_inc(v_a_4051_);
lean_dec(v___x_4050_);
v___x_4053_ = lean_box(0);
v_isShared_4054_ = v_isSharedCheck_4058_;
goto v_resetjp_4052_;
}
v_resetjp_4052_:
{
lean_object* v___x_4056_; 
if (v_isShared_4054_ == 0)
{
v___x_4056_ = v___x_4053_;
goto v_reusejp_4055_;
}
else
{
lean_object* v_reuseFailAlloc_4057_; 
v_reuseFailAlloc_4057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4057_, 0, v_a_4051_);
v___x_4056_ = v_reuseFailAlloc_4057_;
goto v_reusejp_4055_;
}
v_reusejp_4055_:
{
return v___x_4056_;
}
}
}
}
}
v___jp_3998_:
{
lean_object* v___x_3999_; 
lean_inc(v_mvarId_3985_);
v___x_3999_ = l_Lean_MVarId_getTag(v_mvarId_3985_, v___y_3991_, v___y_3992_, v___y_3993_, v___y_3994_);
if (lean_obj_tag(v___x_3999_) == 0)
{
lean_object* v_a_4000_; lean_object* v___x_4001_; 
v_a_4000_ = lean_ctor_get(v___x_3999_, 0);
lean_inc(v_a_4000_);
lean_dec_ref_known(v___x_3999_, 1);
lean_inc(v___x_3997_);
v___x_4001_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_3997_, v_a_4000_, v___y_3991_, v___y_3992_, v___y_3993_, v___y_3994_);
if (lean_obj_tag(v___x_4001_) == 0)
{
lean_object* v_a_4002_; size_t v_sz_4003_; size_t v___x_4004_; lean_object* v___x_4005_; uint8_t v___x_4006_; uint8_t v___x_4007_; uint8_t v___x_4008_; lean_object* v___x_4009_; 
v_a_4002_ = lean_ctor_get(v___x_4001_, 0);
lean_inc_n(v_a_4002_, 2);
lean_dec_ref_known(v___x_4001_, 1);
v_sz_4003_ = lean_array_size(v_fvarIds_3988_);
v___x_4004_ = ((size_t)0ULL);
lean_inc_ref(v_fvarIds_3988_);
v___x_4005_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_4003_, v___x_4004_, v_fvarIds_3988_);
v___x_4006_ = 0;
v___x_4007_ = 1;
v___x_4008_ = 1;
v___x_4009_ = l_Lean_Meta_mkLetFVars(v___x_4005_, v_a_4002_, v___x_4006_, v___x_4007_, v___x_4008_, v___y_3991_, v___y_3992_, v___y_3993_, v___y_3994_);
lean_dec_ref(v___x_4005_);
if (lean_obj_tag(v___x_4009_) == 0)
{
lean_object* v_a_4010_; lean_object* v___x_4011_; lean_object* v___x_4013_; uint8_t v_isShared_4014_; uint8_t v_isSharedCheck_4021_; 
v_a_4010_ = lean_ctor_get(v___x_4009_, 0);
lean_inc(v_a_4010_);
lean_dec_ref_known(v___x_4009_, 1);
v___x_4011_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_3985_, v_a_4010_, v___y_3992_);
v_isSharedCheck_4021_ = !lean_is_exclusive(v___x_4011_);
if (v_isSharedCheck_4021_ == 0)
{
lean_object* v_unused_4022_; 
v_unused_4022_ = lean_ctor_get(v___x_4011_, 0);
lean_dec(v_unused_4022_);
v___x_4013_ = v___x_4011_;
v_isShared_4014_ = v_isSharedCheck_4021_;
goto v_resetjp_4012_;
}
else
{
lean_dec(v___x_4011_);
v___x_4013_ = lean_box(0);
v_isShared_4014_ = v_isSharedCheck_4021_;
goto v_resetjp_4012_;
}
v_resetjp_4012_:
{
lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4019_; 
v___x_4015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4015_, 0, v_fvarIds_3988_);
lean_ctor_set(v___x_4015_, 1, v_givenNames_x27_3990_);
v___x_4016_ = l_Lean_Expr_mvarId_x21(v_a_4002_);
lean_dec(v_a_4002_);
v___x_4017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4017_, 0, v___x_4015_);
lean_ctor_set(v___x_4017_, 1, v___x_4016_);
if (v_isShared_4014_ == 0)
{
lean_ctor_set(v___x_4013_, 0, v___x_4017_);
v___x_4019_ = v___x_4013_;
goto v_reusejp_4018_;
}
else
{
lean_object* v_reuseFailAlloc_4020_; 
v_reuseFailAlloc_4020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4020_, 0, v___x_4017_);
v___x_4019_ = v_reuseFailAlloc_4020_;
goto v_reusejp_4018_;
}
v_reusejp_4018_:
{
return v___x_4019_;
}
}
}
else
{
lean_object* v_a_4023_; lean_object* v___x_4025_; uint8_t v_isShared_4026_; uint8_t v_isSharedCheck_4030_; 
lean_dec(v_a_4002_);
lean_dec(v_givenNames_x27_3990_);
lean_dec_ref(v_fvarIds_3988_);
lean_dec(v_mvarId_3985_);
v_a_4023_ = lean_ctor_get(v___x_4009_, 0);
v_isSharedCheck_4030_ = !lean_is_exclusive(v___x_4009_);
if (v_isSharedCheck_4030_ == 0)
{
v___x_4025_ = v___x_4009_;
v_isShared_4026_ = v_isSharedCheck_4030_;
goto v_resetjp_4024_;
}
else
{
lean_inc(v_a_4023_);
lean_dec(v___x_4009_);
v___x_4025_ = lean_box(0);
v_isShared_4026_ = v_isSharedCheck_4030_;
goto v_resetjp_4024_;
}
v_resetjp_4024_:
{
lean_object* v___x_4028_; 
if (v_isShared_4026_ == 0)
{
v___x_4028_ = v___x_4025_;
goto v_reusejp_4027_;
}
else
{
lean_object* v_reuseFailAlloc_4029_; 
v_reuseFailAlloc_4029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4029_, 0, v_a_4023_);
v___x_4028_ = v_reuseFailAlloc_4029_;
goto v_reusejp_4027_;
}
v_reusejp_4027_:
{
return v___x_4028_;
}
}
}
}
else
{
lean_object* v_a_4031_; lean_object* v___x_4033_; uint8_t v_isShared_4034_; uint8_t v_isSharedCheck_4038_; 
lean_dec(v_givenNames_x27_3990_);
lean_dec_ref(v_fvarIds_3988_);
lean_dec(v_mvarId_3985_);
v_a_4031_ = lean_ctor_get(v___x_4001_, 0);
v_isSharedCheck_4038_ = !lean_is_exclusive(v___x_4001_);
if (v_isSharedCheck_4038_ == 0)
{
v___x_4033_ = v___x_4001_;
v_isShared_4034_ = v_isSharedCheck_4038_;
goto v_resetjp_4032_;
}
else
{
lean_inc(v_a_4031_);
lean_dec(v___x_4001_);
v___x_4033_ = lean_box(0);
v_isShared_4034_ = v_isSharedCheck_4038_;
goto v_resetjp_4032_;
}
v_resetjp_4032_:
{
lean_object* v___x_4036_; 
if (v_isShared_4034_ == 0)
{
v___x_4036_ = v___x_4033_;
goto v_reusejp_4035_;
}
else
{
lean_object* v_reuseFailAlloc_4037_; 
v_reuseFailAlloc_4037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4037_, 0, v_a_4031_);
v___x_4036_ = v_reuseFailAlloc_4037_;
goto v_reusejp_4035_;
}
v_reusejp_4035_:
{
return v___x_4036_;
}
}
}
}
else
{
lean_object* v_a_4039_; lean_object* v___x_4041_; uint8_t v_isShared_4042_; uint8_t v_isSharedCheck_4046_; 
lean_dec(v_givenNames_x27_3990_);
lean_dec_ref(v_fvarIds_3988_);
lean_dec(v_mvarId_3985_);
v_a_4039_ = lean_ctor_get(v___x_3999_, 0);
v_isSharedCheck_4046_ = !lean_is_exclusive(v___x_3999_);
if (v_isSharedCheck_4046_ == 0)
{
v___x_4041_ = v___x_3999_;
v_isShared_4042_ = v_isSharedCheck_4046_;
goto v_resetjp_4040_;
}
else
{
lean_inc(v_a_4039_);
lean_dec(v___x_3999_);
v___x_4041_ = lean_box(0);
v_isShared_4042_ = v_isSharedCheck_4046_;
goto v_resetjp_4040_;
}
v_resetjp_4040_:
{
lean_object* v___x_4044_; 
if (v_isShared_4042_ == 0)
{
v___x_4044_ = v___x_4041_;
goto v_reusejp_4043_;
}
else
{
lean_object* v_reuseFailAlloc_4045_; 
v_reuseFailAlloc_4045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4045_, 0, v_a_4039_);
v___x_4044_ = v_reuseFailAlloc_4045_;
goto v_reusejp_4043_;
}
v_reusejp_4043_:
{
return v___x_4044_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__0___boxed(lean_object* v___x_4059_, lean_object* v_mvarId_4060_, lean_object* v_a_4061_, lean_object* v___x_4062_, lean_object* v_fvarIds_4063_, lean_object* v_es_4064_, lean_object* v_givenNames_x27_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_, lean_object* v___y_4069_, lean_object* v___y_4070_){
_start:
{
lean_object* v_res_4071_; 
v_res_4071_ = l_Lean_MVarId_extractLets___lam__0(v___x_4059_, v_mvarId_4060_, v_a_4061_, v___x_4062_, v_fvarIds_4063_, v_es_4064_, v_givenNames_x27_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
lean_dec(v___y_4069_);
lean_dec_ref(v___y_4068_);
lean_dec(v___y_4067_);
lean_dec_ref(v___y_4066_);
lean_dec_ref(v_es_4064_);
lean_dec_ref(v_a_4061_);
lean_dec_ref(v___x_4059_);
return v_res_4071_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__1(lean_object* v_mvarId_4072_, lean_object* v___x_4073_, lean_object* v___x_4074_, lean_object* v_givenNames_4075_, lean_object* v_config_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_){
_start:
{
lean_object* v___x_4082_; 
lean_inc(v___x_4073_);
lean_inc(v_mvarId_4072_);
v___x_4082_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4072_, v___x_4073_, v___y_4077_, v___y_4078_, v___y_4079_, v___y_4080_);
if (lean_obj_tag(v___x_4082_) == 0)
{
lean_object* v___x_4083_; 
lean_dec_ref_known(v___x_4082_, 1);
lean_inc(v_mvarId_4072_);
v___x_4083_ = l_Lean_MVarId_getType(v_mvarId_4072_, v___y_4077_, v___y_4078_, v___y_4079_, v___y_4080_);
if (lean_obj_tag(v___x_4083_) == 0)
{
lean_object* v_a_4084_; lean_object* v___f_4085_; lean_object* v___x_4086_; lean_object* v___x_4087_; lean_object* v___x_4088_; lean_object* v___x_4089_; 
v_a_4084_ = lean_ctor_get(v___x_4083_, 0);
lean_inc_n(v_a_4084_, 2);
lean_dec_ref_known(v___x_4083_, 1);
v___f_4085_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLets___lam__0___boxed), 12, 4);
lean_closure_set(v___f_4085_, 0, v___x_4074_);
lean_closure_set(v___f_4085_, 1, v_mvarId_4072_);
lean_closure_set(v___f_4085_, 2, v_a_4084_);
lean_closure_set(v___f_4085_, 3, v___x_4073_);
v___x_4086_ = lean_unsigned_to_nat(1u);
v___x_4087_ = lean_mk_empty_array_with_capacity(v___x_4086_);
v___x_4088_ = lean_array_push(v___x_4087_, v_a_4084_);
v___x_4089_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_4088_, v_givenNames_4075_, v___f_4085_, v_config_4076_, v___y_4077_, v___y_4078_, v___y_4079_, v___y_4080_);
return v___x_4089_;
}
else
{
lean_object* v_a_4090_; lean_object* v___x_4092_; uint8_t v_isShared_4093_; uint8_t v_isSharedCheck_4097_; 
lean_dec(v_givenNames_4075_);
lean_dec_ref(v___x_4074_);
lean_dec(v___x_4073_);
lean_dec(v_mvarId_4072_);
v_a_4090_ = lean_ctor_get(v___x_4083_, 0);
v_isSharedCheck_4097_ = !lean_is_exclusive(v___x_4083_);
if (v_isSharedCheck_4097_ == 0)
{
v___x_4092_ = v___x_4083_;
v_isShared_4093_ = v_isSharedCheck_4097_;
goto v_resetjp_4091_;
}
else
{
lean_inc(v_a_4090_);
lean_dec(v___x_4083_);
v___x_4092_ = lean_box(0);
v_isShared_4093_ = v_isSharedCheck_4097_;
goto v_resetjp_4091_;
}
v_resetjp_4091_:
{
lean_object* v___x_4095_; 
if (v_isShared_4093_ == 0)
{
v___x_4095_ = v___x_4092_;
goto v_reusejp_4094_;
}
else
{
lean_object* v_reuseFailAlloc_4096_; 
v_reuseFailAlloc_4096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4096_, 0, v_a_4090_);
v___x_4095_ = v_reuseFailAlloc_4096_;
goto v_reusejp_4094_;
}
v_reusejp_4094_:
{
return v___x_4095_;
}
}
}
}
else
{
lean_object* v_a_4098_; lean_object* v___x_4100_; uint8_t v_isShared_4101_; uint8_t v_isSharedCheck_4105_; 
lean_dec(v_givenNames_4075_);
lean_dec_ref(v___x_4074_);
lean_dec(v___x_4073_);
lean_dec(v_mvarId_4072_);
v_a_4098_ = lean_ctor_get(v___x_4082_, 0);
v_isSharedCheck_4105_ = !lean_is_exclusive(v___x_4082_);
if (v_isSharedCheck_4105_ == 0)
{
v___x_4100_ = v___x_4082_;
v_isShared_4101_ = v_isSharedCheck_4105_;
goto v_resetjp_4099_;
}
else
{
lean_inc(v_a_4098_);
lean_dec(v___x_4082_);
v___x_4100_ = lean_box(0);
v_isShared_4101_ = v_isSharedCheck_4105_;
goto v_resetjp_4099_;
}
v_resetjp_4099_:
{
lean_object* v___x_4103_; 
if (v_isShared_4101_ == 0)
{
v___x_4103_ = v___x_4100_;
goto v_reusejp_4102_;
}
else
{
lean_object* v_reuseFailAlloc_4104_; 
v_reuseFailAlloc_4104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4104_, 0, v_a_4098_);
v___x_4103_ = v_reuseFailAlloc_4104_;
goto v_reusejp_4102_;
}
v_reusejp_4102_:
{
return v___x_4103_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__1___boxed(lean_object* v_mvarId_4106_, lean_object* v___x_4107_, lean_object* v___x_4108_, lean_object* v_givenNames_4109_, lean_object* v_config_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_){
_start:
{
lean_object* v_res_4116_; 
v_res_4116_ = l_Lean_MVarId_extractLets___lam__1(v_mvarId_4106_, v___x_4107_, v___x_4108_, v_givenNames_4109_, v_config_4110_, v___y_4111_, v___y_4112_, v___y_4113_, v___y_4114_);
lean_dec(v___y_4114_);
lean_dec_ref(v___y_4113_);
lean_dec(v___y_4112_);
lean_dec_ref(v___y_4111_);
lean_dec_ref(v_config_4110_);
return v_res_4116_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets(lean_object* v_mvarId_4120_, lean_object* v_givenNames_4121_, lean_object* v_config_4122_, lean_object* v_a_4123_, lean_object* v_a_4124_, lean_object* v_a_4125_, lean_object* v_a_4126_){
_start:
{
lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___f_4130_; lean_object* v___x_4131_; 
v___x_4128_ = l_Lean_instInhabitedExpr;
v___x_4129_ = ((lean_object*)(l_Lean_MVarId_extractLets___closed__1));
lean_inc(v_mvarId_4120_);
v___f_4130_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLets___lam__1___boxed), 10, 5);
lean_closure_set(v___f_4130_, 0, v_mvarId_4120_);
lean_closure_set(v___f_4130_, 1, v___x_4129_);
lean_closure_set(v___f_4130_, 2, v___x_4128_);
lean_closure_set(v___f_4130_, 3, v_givenNames_4121_);
lean_closure_set(v___f_4130_, 4, v_config_4122_);
v___x_4131_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4120_, v___f_4130_, v_a_4123_, v_a_4124_, v_a_4125_, v_a_4126_);
return v___x_4131_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___boxed(lean_object* v_mvarId_4132_, lean_object* v_givenNames_4133_, lean_object* v_config_4134_, lean_object* v_a_4135_, lean_object* v_a_4136_, lean_object* v_a_4137_, lean_object* v_a_4138_, lean_object* v_a_4139_){
_start:
{
lean_object* v_res_4140_; 
v_res_4140_ = l_Lean_MVarId_extractLets(v_mvarId_4132_, v_givenNames_4133_, v_config_4134_, v_a_4135_, v_a_4136_, v_a_4137_, v_a_4138_);
lean_dec(v_a_4138_);
lean_dec_ref(v_a_4137_);
lean_dec(v_a_4136_);
lean_dec_ref(v_a_4135_);
return v_res_4140_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1(lean_object* v_mvarId_4141_, lean_object* v_val_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_){
_start:
{
lean_object* v___x_4148_; 
v___x_4148_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_4141_, v_val_4142_, v___y_4144_);
return v___x_4148_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___boxed(lean_object* v_mvarId_4149_, lean_object* v_val_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_, lean_object* v___y_4155_){
_start:
{
lean_object* v_res_4156_; 
v_res_4156_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1(v_mvarId_4149_, v_val_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_);
lean_dec(v___y_4154_);
lean_dec_ref(v___y_4153_);
lean_dec(v___y_4152_);
lean_dec_ref(v___y_4151_);
return v_res_4156_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1(lean_object* v_00_u03b2_4157_, lean_object* v_x_4158_, lean_object* v_x_4159_, lean_object* v_x_4160_){
_start:
{
lean_object* v___x_4161_; 
v___x_4161_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(v_x_4158_, v_x_4159_, v_x_4160_);
return v___x_4161_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4(lean_object* v_00_u03b2_4162_, lean_object* v_x_4163_, size_t v_x_4164_, size_t v_x_4165_, lean_object* v_x_4166_, lean_object* v_x_4167_){
_start:
{
lean_object* v___x_4168_; 
v___x_4168_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_4163_, v_x_4164_, v_x_4165_, v_x_4166_, v_x_4167_);
return v___x_4168_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___boxed(lean_object* v_00_u03b2_4169_, lean_object* v_x_4170_, lean_object* v_x_4171_, lean_object* v_x_4172_, lean_object* v_x_4173_, lean_object* v_x_4174_){
_start:
{
size_t v_x_2788__boxed_4175_; size_t v_x_2789__boxed_4176_; lean_object* v_res_4177_; 
v_x_2788__boxed_4175_ = lean_unbox_usize(v_x_4171_);
lean_dec(v_x_4171_);
v_x_2789__boxed_4176_ = lean_unbox_usize(v_x_4172_);
lean_dec(v_x_4172_);
v_res_4177_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4(v_00_u03b2_4169_, v_x_4170_, v_x_2788__boxed_4175_, v_x_2789__boxed_4176_, v_x_4173_, v_x_4174_);
return v_res_4177_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5(lean_object* v_00_u03b2_4178_, lean_object* v_n_4179_, lean_object* v_k_4180_, lean_object* v_v_4181_){
_start:
{
lean_object* v___x_4182_; 
v___x_4182_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(v_n_4179_, v_k_4180_, v_v_4181_);
return v___x_4182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6(lean_object* v_00_u03b2_4183_, size_t v_depth_4184_, lean_object* v_keys_4185_, lean_object* v_vals_4186_, lean_object* v_heq_4187_, lean_object* v_i_4188_, lean_object* v_entries_4189_){
_start:
{
lean_object* v___x_4190_; 
v___x_4190_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_depth_4184_, v_keys_4185_, v_vals_4186_, v_i_4188_, v_entries_4189_);
return v___x_4190_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___boxed(lean_object* v_00_u03b2_4191_, lean_object* v_depth_4192_, lean_object* v_keys_4193_, lean_object* v_vals_4194_, lean_object* v_heq_4195_, lean_object* v_i_4196_, lean_object* v_entries_4197_){
_start:
{
size_t v_depth_boxed_4198_; lean_object* v_res_4199_; 
v_depth_boxed_4198_ = lean_unbox_usize(v_depth_4192_);
lean_dec(v_depth_4192_);
v_res_4199_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6(v_00_u03b2_4191_, v_depth_boxed_4198_, v_keys_4193_, v_vals_4194_, v_heq_4195_, v_i_4196_, v_entries_4197_);
lean_dec_ref(v_vals_4194_);
lean_dec_ref(v_keys_4193_);
return v_res_4199_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_4200_, lean_object* v_x_4201_, lean_object* v_x_4202_, lean_object* v_x_4203_, lean_object* v_x_4204_){
_start:
{
lean_object* v___x_4205_; 
v___x_4205_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(v_x_4201_, v_x_4202_, v_x_4203_, v_x_4204_);
return v___x_4205_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(size_t v_sz_4206_, size_t v_i_4207_, lean_object* v_bs_4208_){
_start:
{
uint8_t v___x_4209_; 
v___x_4209_ = lean_usize_dec_lt(v_i_4207_, v_sz_4206_);
if (v___x_4209_ == 0)
{
return v_bs_4208_;
}
else
{
lean_object* v_v_4210_; lean_object* v___x_4211_; lean_object* v_bs_x27_4212_; lean_object* v___x_4213_; size_t v___x_4214_; size_t v___x_4215_; lean_object* v___x_4216_; 
v_v_4210_ = lean_array_uget(v_bs_4208_, v_i_4207_);
v___x_4211_ = lean_unsigned_to_nat(0u);
v_bs_x27_4212_ = lean_array_uset(v_bs_4208_, v_i_4207_, v___x_4211_);
v___x_4213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4213_, 0, v_v_4210_);
v___x_4214_ = ((size_t)1ULL);
v___x_4215_ = lean_usize_add(v_i_4207_, v___x_4214_);
v___x_4216_ = lean_array_uset(v_bs_x27_4212_, v_i_4207_, v___x_4213_);
v_i_4207_ = v___x_4215_;
v_bs_4208_ = v___x_4216_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0___boxed(lean_object* v_sz_4218_, lean_object* v_i_4219_, lean_object* v_bs_4220_){
_start:
{
size_t v_sz_boxed_4221_; size_t v_i_boxed_4222_; lean_object* v_res_4223_; 
v_sz_boxed_4221_ = lean_unbox_usize(v_sz_4218_);
lean_dec(v_sz_4218_);
v_i_boxed_4222_ = lean_unbox_usize(v_i_4219_);
lean_dec(v_i_4219_);
v_res_4223_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_boxed_4221_, v_i_boxed_4222_, v_bs_4220_);
return v_res_4223_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__0(lean_object* v_mvarId_4224_, lean_object* v_fvars_4225_, lean_object* v_fvarIds_4226_, lean_object* v_givenNames_x27_4227_, lean_object* v_targetNew_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_){
_start:
{
lean_object* v___x_4234_; 
lean_inc(v_mvarId_4224_);
v___x_4234_ = l_Lean_MVarId_getTag(v_mvarId_4224_, v___y_4229_, v___y_4230_, v___y_4231_, v___y_4232_);
if (lean_obj_tag(v___x_4234_) == 0)
{
lean_object* v_a_4235_; lean_object* v___x_4236_; 
v_a_4235_ = lean_ctor_get(v___x_4234_, 0);
lean_inc(v_a_4235_);
lean_dec_ref_known(v___x_4234_, 1);
v___x_4236_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_targetNew_4228_, v_a_4235_, v___y_4229_, v___y_4230_, v___y_4231_, v___y_4232_);
if (lean_obj_tag(v___x_4236_) == 0)
{
lean_object* v_a_4237_; size_t v_sz_4238_; size_t v___x_4239_; lean_object* v___x_4240_; uint8_t v___x_4241_; uint8_t v___x_4242_; uint8_t v___x_4243_; lean_object* v___x_4244_; 
v_a_4237_ = lean_ctor_get(v___x_4236_, 0);
lean_inc_n(v_a_4237_, 2);
lean_dec_ref_known(v___x_4236_, 1);
v_sz_4238_ = lean_array_size(v_fvarIds_4226_);
v___x_4239_ = ((size_t)0ULL);
lean_inc_ref(v_fvarIds_4226_);
v___x_4240_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_4238_, v___x_4239_, v_fvarIds_4226_);
v___x_4241_ = 0;
v___x_4242_ = 1;
v___x_4243_ = 1;
v___x_4244_ = l_Lean_Meta_mkLetFVars(v___x_4240_, v_a_4237_, v___x_4241_, v___x_4242_, v___x_4243_, v___y_4229_, v___y_4230_, v___y_4231_, v___y_4232_);
lean_dec_ref(v___x_4240_);
if (lean_obj_tag(v___x_4244_) == 0)
{
lean_object* v_a_4245_; lean_object* v___x_4246_; lean_object* v___x_4248_; uint8_t v_isShared_4249_; uint8_t v_isSharedCheck_4259_; 
v_a_4245_ = lean_ctor_get(v___x_4244_, 0);
lean_inc(v_a_4245_);
lean_dec_ref_known(v___x_4244_, 1);
v___x_4246_ = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_4224_, v_a_4245_, v___y_4230_);
v_isSharedCheck_4259_ = !lean_is_exclusive(v___x_4246_);
if (v_isSharedCheck_4259_ == 0)
{
lean_object* v_unused_4260_; 
v_unused_4260_ = lean_ctor_get(v___x_4246_, 0);
lean_dec(v_unused_4260_);
v___x_4248_ = v___x_4246_;
v_isShared_4249_ = v_isSharedCheck_4259_;
goto v_resetjp_4247_;
}
else
{
lean_dec(v___x_4246_);
v___x_4248_ = lean_box(0);
v_isShared_4249_ = v_isSharedCheck_4259_;
goto v_resetjp_4247_;
}
v_resetjp_4247_:
{
lean_object* v___x_4250_; size_t v_sz_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; lean_object* v___x_4257_; 
v___x_4250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4250_, 0, v_fvarIds_4226_);
lean_ctor_set(v___x_4250_, 1, v_givenNames_x27_4227_);
v_sz_4251_ = lean_array_size(v_fvars_4225_);
v___x_4252_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_4251_, v___x_4239_, v_fvars_4225_);
v___x_4253_ = l_Lean_Expr_mvarId_x21(v_a_4237_);
lean_dec(v_a_4237_);
v___x_4254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4254_, 0, v___x_4252_);
lean_ctor_set(v___x_4254_, 1, v___x_4253_);
v___x_4255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4255_, 0, v___x_4250_);
lean_ctor_set(v___x_4255_, 1, v___x_4254_);
if (v_isShared_4249_ == 0)
{
lean_ctor_set(v___x_4248_, 0, v___x_4255_);
v___x_4257_ = v___x_4248_;
goto v_reusejp_4256_;
}
else
{
lean_object* v_reuseFailAlloc_4258_; 
v_reuseFailAlloc_4258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4258_, 0, v___x_4255_);
v___x_4257_ = v_reuseFailAlloc_4258_;
goto v_reusejp_4256_;
}
v_reusejp_4256_:
{
return v___x_4257_;
}
}
}
else
{
lean_object* v_a_4261_; lean_object* v___x_4263_; uint8_t v_isShared_4264_; uint8_t v_isSharedCheck_4268_; 
lean_dec(v_a_4237_);
lean_dec(v_givenNames_x27_4227_);
lean_dec_ref(v_fvarIds_4226_);
lean_dec_ref(v_fvars_4225_);
lean_dec(v_mvarId_4224_);
v_a_4261_ = lean_ctor_get(v___x_4244_, 0);
v_isSharedCheck_4268_ = !lean_is_exclusive(v___x_4244_);
if (v_isSharedCheck_4268_ == 0)
{
v___x_4263_ = v___x_4244_;
v_isShared_4264_ = v_isSharedCheck_4268_;
goto v_resetjp_4262_;
}
else
{
lean_inc(v_a_4261_);
lean_dec(v___x_4244_);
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
lean_dec(v_givenNames_x27_4227_);
lean_dec_ref(v_fvarIds_4226_);
lean_dec_ref(v_fvars_4225_);
lean_dec(v_mvarId_4224_);
v_a_4269_ = lean_ctor_get(v___x_4236_, 0);
v_isSharedCheck_4276_ = !lean_is_exclusive(v___x_4236_);
if (v_isSharedCheck_4276_ == 0)
{
v___x_4271_ = v___x_4236_;
v_isShared_4272_ = v_isSharedCheck_4276_;
goto v_resetjp_4270_;
}
else
{
lean_inc(v_a_4269_);
lean_dec(v___x_4236_);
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
else
{
lean_object* v_a_4277_; lean_object* v___x_4279_; uint8_t v_isShared_4280_; uint8_t v_isSharedCheck_4284_; 
lean_dec_ref(v_targetNew_4228_);
lean_dec(v_givenNames_x27_4227_);
lean_dec_ref(v_fvarIds_4226_);
lean_dec_ref(v_fvars_4225_);
lean_dec(v_mvarId_4224_);
v_a_4277_ = lean_ctor_get(v___x_4234_, 0);
v_isSharedCheck_4284_ = !lean_is_exclusive(v___x_4234_);
if (v_isSharedCheck_4284_ == 0)
{
v___x_4279_ = v___x_4234_;
v_isShared_4280_ = v_isSharedCheck_4284_;
goto v_resetjp_4278_;
}
else
{
lean_inc(v_a_4277_);
lean_dec(v___x_4234_);
v___x_4279_ = lean_box(0);
v_isShared_4280_ = v_isSharedCheck_4284_;
goto v_resetjp_4278_;
}
v_resetjp_4278_:
{
lean_object* v___x_4282_; 
if (v_isShared_4280_ == 0)
{
v___x_4282_ = v___x_4279_;
goto v_reusejp_4281_;
}
else
{
lean_object* v_reuseFailAlloc_4283_; 
v_reuseFailAlloc_4283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4283_, 0, v_a_4277_);
v___x_4282_ = v_reuseFailAlloc_4283_;
goto v_reusejp_4281_;
}
v_reusejp_4281_:
{
return v___x_4282_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__0___boxed(lean_object* v_mvarId_4285_, lean_object* v_fvars_4286_, lean_object* v_fvarIds_4287_, lean_object* v_givenNames_x27_4288_, lean_object* v_targetNew_4289_, lean_object* v___y_4290_, lean_object* v___y_4291_, lean_object* v___y_4292_, lean_object* v___y_4293_, lean_object* v___y_4294_){
_start:
{
lean_object* v_res_4295_; 
v_res_4295_ = l_Lean_MVarId_extractLetsLocalDecl___lam__0(v_mvarId_4285_, v_fvars_4286_, v_fvarIds_4287_, v_givenNames_x27_4288_, v_targetNew_4289_, v___y_4290_, v___y_4291_, v___y_4292_, v___y_4293_);
lean_dec(v___y_4293_);
lean_dec_ref(v___y_4292_);
lean_dec(v___y_4291_);
lean_dec_ref(v___y_4290_);
return v_res_4295_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__1(lean_object* v___x_4296_, lean_object* v_binderName_4297_, lean_object* v_body_4298_, uint8_t v_binderInfo_4299_, lean_object* v___f_4300_, lean_object* v_binderType_4301_, lean_object* v___x_4302_, lean_object* v_mvarId_4303_, lean_object* v_fvarIds_4304_, lean_object* v_es_4305_, lean_object* v_givenNames_x27_4306_, lean_object* v___y_4307_, lean_object* v___y_4308_, lean_object* v___y_4309_, lean_object* v___y_4310_){
_start:
{
lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4317_; uint8_t v___x_4318_; 
v___x_4312_ = lean_unsigned_to_nat(0u);
v___x_4313_ = lean_array_get_borrowed(v___x_4296_, v_es_4305_, v___x_4312_);
v___x_4317_ = lean_array_get_size(v_fvarIds_4304_);
v___x_4318_ = lean_nat_dec_eq(v___x_4317_, v___x_4312_);
if (v___x_4318_ == 0)
{
lean_dec(v_mvarId_4303_);
lean_dec(v___x_4302_);
goto v___jp_4314_;
}
else
{
uint8_t v___x_4319_; 
v___x_4319_ = lean_expr_eqv(v_binderType_4301_, v___x_4313_);
if (v___x_4319_ == 0)
{
lean_dec(v_mvarId_4303_);
lean_dec(v___x_4302_);
goto v___jp_4314_;
}
else
{
lean_object* v___x_4320_; 
v___x_4320_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4302_, v_mvarId_4303_, v___y_4307_, v___y_4308_, v___y_4309_, v___y_4310_);
if (lean_obj_tag(v___x_4320_) == 0)
{
lean_dec_ref_known(v___x_4320_, 1);
goto v___jp_4314_;
}
else
{
lean_object* v_a_4321_; lean_object* v___x_4323_; uint8_t v_isShared_4324_; uint8_t v_isSharedCheck_4328_; 
lean_dec(v_givenNames_x27_4306_);
lean_dec_ref(v_fvarIds_4304_);
lean_dec_ref(v___f_4300_);
lean_dec_ref(v_body_4298_);
lean_dec(v_binderName_4297_);
v_a_4321_ = lean_ctor_get(v___x_4320_, 0);
v_isSharedCheck_4328_ = !lean_is_exclusive(v___x_4320_);
if (v_isSharedCheck_4328_ == 0)
{
v___x_4323_ = v___x_4320_;
v_isShared_4324_ = v_isSharedCheck_4328_;
goto v_resetjp_4322_;
}
else
{
lean_inc(v_a_4321_);
lean_dec(v___x_4320_);
v___x_4323_ = lean_box(0);
v_isShared_4324_ = v_isSharedCheck_4328_;
goto v_resetjp_4322_;
}
v_resetjp_4322_:
{
lean_object* v___x_4326_; 
if (v_isShared_4324_ == 0)
{
v___x_4326_ = v___x_4323_;
goto v_reusejp_4325_;
}
else
{
lean_object* v_reuseFailAlloc_4327_; 
v_reuseFailAlloc_4327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4327_, 0, v_a_4321_);
v___x_4326_ = v_reuseFailAlloc_4327_;
goto v_reusejp_4325_;
}
v_reusejp_4325_:
{
return v___x_4326_;
}
}
}
}
}
v___jp_4314_:
{
lean_object* v___x_4315_; lean_object* v___x_4316_; 
lean_inc(v___x_4313_);
v___x_4315_ = l_Lean_Expr_forallE___override(v_binderName_4297_, v___x_4313_, v_body_4298_, v_binderInfo_4299_);
lean_inc(v___y_4310_);
lean_inc_ref(v___y_4309_);
lean_inc(v___y_4308_);
lean_inc_ref(v___y_4307_);
v___x_4316_ = lean_apply_8(v___f_4300_, v_fvarIds_4304_, v_givenNames_x27_4306_, v___x_4315_, v___y_4307_, v___y_4308_, v___y_4309_, v___y_4310_, lean_box(0));
return v___x_4316_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__1___boxed(lean_object* v___x_4329_, lean_object* v_binderName_4330_, lean_object* v_body_4331_, lean_object* v_binderInfo_4332_, lean_object* v___f_4333_, lean_object* v_binderType_4334_, lean_object* v___x_4335_, lean_object* v_mvarId_4336_, lean_object* v_fvarIds_4337_, lean_object* v_es_4338_, lean_object* v_givenNames_x27_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_){
_start:
{
uint8_t v_binderInfo_1854__boxed_4345_; lean_object* v_res_4346_; 
v_binderInfo_1854__boxed_4345_ = lean_unbox(v_binderInfo_4332_);
v_res_4346_ = l_Lean_MVarId_extractLetsLocalDecl___lam__1(v___x_4329_, v_binderName_4330_, v_body_4331_, v_binderInfo_1854__boxed_4345_, v___f_4333_, v_binderType_4334_, v___x_4335_, v_mvarId_4336_, v_fvarIds_4337_, v_es_4338_, v_givenNames_x27_4339_, v___y_4340_, v___y_4341_, v___y_4342_, v___y_4343_);
lean_dec(v___y_4343_);
lean_dec_ref(v___y_4342_);
lean_dec(v___y_4341_);
lean_dec_ref(v___y_4340_);
lean_dec_ref(v_es_4338_);
lean_dec_ref(v_binderType_4334_);
lean_dec_ref(v___x_4329_);
return v_res_4346_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__2(lean_object* v___x_4347_, lean_object* v_declName_4348_, lean_object* v_body_4349_, uint8_t v_nondep_4350_, lean_object* v___f_4351_, lean_object* v_type_4352_, lean_object* v_value_4353_, lean_object* v___x_4354_, lean_object* v_mvarId_4355_, lean_object* v_fvarIds_4356_, lean_object* v_es_4357_, lean_object* v_givenNames_x27_4358_, lean_object* v___y_4359_, lean_object* v___y_4360_, lean_object* v___y_4361_, lean_object* v___y_4362_){
_start:
{
lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; lean_object* v___x_4371_; uint8_t v___x_4372_; 
v___x_4364_ = lean_unsigned_to_nat(0u);
v___x_4365_ = lean_array_get_borrowed(v___x_4347_, v_es_4357_, v___x_4364_);
v___x_4366_ = lean_unsigned_to_nat(1u);
v___x_4367_ = lean_array_get_borrowed(v___x_4347_, v_es_4357_, v___x_4366_);
v___x_4371_ = lean_array_get_size(v_fvarIds_4356_);
v___x_4372_ = lean_nat_dec_eq(v___x_4371_, v___x_4364_);
if (v___x_4372_ == 0)
{
lean_dec(v_mvarId_4355_);
lean_dec(v___x_4354_);
goto v___jp_4368_;
}
else
{
uint8_t v___x_4373_; 
v___x_4373_ = lean_expr_eqv(v_type_4352_, v___x_4365_);
if (v___x_4373_ == 0)
{
lean_dec(v_mvarId_4355_);
lean_dec(v___x_4354_);
goto v___jp_4368_;
}
else
{
uint8_t v___x_4374_; 
v___x_4374_ = lean_expr_eqv(v_value_4353_, v___x_4367_);
if (v___x_4374_ == 0)
{
lean_dec(v_mvarId_4355_);
lean_dec(v___x_4354_);
goto v___jp_4368_;
}
else
{
lean_object* v___x_4375_; 
v___x_4375_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4354_, v_mvarId_4355_, v___y_4359_, v___y_4360_, v___y_4361_, v___y_4362_);
if (lean_obj_tag(v___x_4375_) == 0)
{
lean_dec_ref_known(v___x_4375_, 1);
goto v___jp_4368_;
}
else
{
lean_object* v_a_4376_; lean_object* v___x_4378_; uint8_t v_isShared_4379_; uint8_t v_isSharedCheck_4383_; 
lean_dec(v_givenNames_x27_4358_);
lean_dec_ref(v_fvarIds_4356_);
lean_dec_ref(v___f_4351_);
lean_dec_ref(v_body_4349_);
lean_dec(v_declName_4348_);
v_a_4376_ = lean_ctor_get(v___x_4375_, 0);
v_isSharedCheck_4383_ = !lean_is_exclusive(v___x_4375_);
if (v_isSharedCheck_4383_ == 0)
{
v___x_4378_ = v___x_4375_;
v_isShared_4379_ = v_isSharedCheck_4383_;
goto v_resetjp_4377_;
}
else
{
lean_inc(v_a_4376_);
lean_dec(v___x_4375_);
v___x_4378_ = lean_box(0);
v_isShared_4379_ = v_isSharedCheck_4383_;
goto v_resetjp_4377_;
}
v_resetjp_4377_:
{
lean_object* v___x_4381_; 
if (v_isShared_4379_ == 0)
{
v___x_4381_ = v___x_4378_;
goto v_reusejp_4380_;
}
else
{
lean_object* v_reuseFailAlloc_4382_; 
v_reuseFailAlloc_4382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4382_, 0, v_a_4376_);
v___x_4381_ = v_reuseFailAlloc_4382_;
goto v_reusejp_4380_;
}
v_reusejp_4380_:
{
return v___x_4381_;
}
}
}
}
}
}
v___jp_4368_:
{
lean_object* v___x_4369_; lean_object* v___x_4370_; 
lean_inc(v___x_4367_);
lean_inc(v___x_4365_);
v___x_4369_ = l_Lean_Expr_letE___override(v_declName_4348_, v___x_4365_, v___x_4367_, v_body_4349_, v_nondep_4350_);
lean_inc(v___y_4362_);
lean_inc_ref(v___y_4361_);
lean_inc(v___y_4360_);
lean_inc_ref(v___y_4359_);
v___x_4370_ = lean_apply_8(v___f_4351_, v_fvarIds_4356_, v_givenNames_x27_4358_, v___x_4369_, v___y_4359_, v___y_4360_, v___y_4361_, v___y_4362_, lean_box(0));
return v___x_4370_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__2___boxed(lean_object** _args){
lean_object* v___x_4384_ = _args[0];
lean_object* v_declName_4385_ = _args[1];
lean_object* v_body_4386_ = _args[2];
lean_object* v_nondep_4387_ = _args[3];
lean_object* v___f_4388_ = _args[4];
lean_object* v_type_4389_ = _args[5];
lean_object* v_value_4390_ = _args[6];
lean_object* v___x_4391_ = _args[7];
lean_object* v_mvarId_4392_ = _args[8];
lean_object* v_fvarIds_4393_ = _args[9];
lean_object* v_es_4394_ = _args[10];
lean_object* v_givenNames_x27_4395_ = _args[11];
lean_object* v___y_4396_ = _args[12];
lean_object* v___y_4397_ = _args[13];
lean_object* v___y_4398_ = _args[14];
lean_object* v___y_4399_ = _args[15];
lean_object* v___y_4400_ = _args[16];
_start:
{
uint8_t v_nondep_1925__boxed_4401_; lean_object* v_res_4402_; 
v_nondep_1925__boxed_4401_ = lean_unbox(v_nondep_4387_);
v_res_4402_ = l_Lean_MVarId_extractLetsLocalDecl___lam__2(v___x_4384_, v_declName_4385_, v_body_4386_, v_nondep_1925__boxed_4401_, v___f_4388_, v_type_4389_, v_value_4390_, v___x_4391_, v_mvarId_4392_, v_fvarIds_4393_, v_es_4394_, v_givenNames_x27_4395_, v___y_4396_, v___y_4397_, v___y_4398_, v___y_4399_);
lean_dec(v___y_4399_);
lean_dec_ref(v___y_4398_);
lean_dec(v___y_4397_);
lean_dec_ref(v___y_4396_);
lean_dec_ref(v_es_4394_);
lean_dec_ref(v_value_4390_);
lean_dec_ref(v_type_4389_);
lean_dec_ref(v___x_4384_);
return v_res_4402_;
}
}
static lean_object* _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2(void){
_start:
{
lean_object* v___x_4406_; lean_object* v___x_4407_; 
v___x_4406_ = ((lean_object*)(l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__1));
v___x_4407_ = l_Lean_MessageData_ofFormat(v___x_4406_);
return v___x_4407_;
}
}
static lean_object* _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3(void){
_start:
{
lean_object* v___x_4408_; lean_object* v___x_4409_; 
v___x_4408_ = lean_obj_once(&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2, &l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2_once, _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2);
v___x_4409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4409_, 0, v___x_4408_);
return v___x_4409_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3(lean_object* v_mvarId_4410_, lean_object* v___x_4411_, lean_object* v___f_4412_, lean_object* v___x_4413_, lean_object* v_givenNames_4414_, lean_object* v_config_4415_, lean_object* v___y_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_, lean_object* v___y_4419_){
_start:
{
lean_object* v___x_4421_; 
lean_inc(v_mvarId_4410_);
v___x_4421_ = l_Lean_MVarId_getType(v_mvarId_4410_, v___y_4416_, v___y_4417_, v___y_4418_, v___y_4419_);
if (lean_obj_tag(v___x_4421_) == 0)
{
lean_object* v_a_4422_; 
v_a_4422_ = lean_ctor_get(v___x_4421_, 0);
lean_inc(v_a_4422_);
lean_dec_ref_known(v___x_4421_, 1);
switch(lean_obj_tag(v_a_4422_))
{
case 7:
{
lean_object* v_binderName_4423_; lean_object* v_binderType_4424_; lean_object* v_body_4425_; uint8_t v_binderInfo_4426_; lean_object* v___x_4427_; lean_object* v___f_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; 
v_binderName_4423_ = lean_ctor_get(v_a_4422_, 0);
lean_inc(v_binderName_4423_);
v_binderType_4424_ = lean_ctor_get(v_a_4422_, 1);
lean_inc_ref_n(v_binderType_4424_, 2);
v_body_4425_ = lean_ctor_get(v_a_4422_, 2);
lean_inc_ref(v_body_4425_);
v_binderInfo_4426_ = lean_ctor_get_uint8(v_a_4422_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_4422_, 3);
v___x_4427_ = lean_box(v_binderInfo_4426_);
v___f_4428_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__1___boxed), 16, 8);
lean_closure_set(v___f_4428_, 0, v___x_4411_);
lean_closure_set(v___f_4428_, 1, v_binderName_4423_);
lean_closure_set(v___f_4428_, 2, v_body_4425_);
lean_closure_set(v___f_4428_, 3, v___x_4427_);
lean_closure_set(v___f_4428_, 4, v___f_4412_);
lean_closure_set(v___f_4428_, 5, v_binderType_4424_);
lean_closure_set(v___f_4428_, 6, v___x_4413_);
lean_closure_set(v___f_4428_, 7, v_mvarId_4410_);
v___x_4429_ = lean_unsigned_to_nat(1u);
v___x_4430_ = lean_mk_empty_array_with_capacity(v___x_4429_);
v___x_4431_ = lean_array_push(v___x_4430_, v_binderType_4424_);
v___x_4432_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_4431_, v_givenNames_4414_, v___f_4428_, v_config_4415_, v___y_4416_, v___y_4417_, v___y_4418_, v___y_4419_);
return v___x_4432_;
}
case 8:
{
lean_object* v_declName_4433_; lean_object* v_type_4434_; lean_object* v_value_4435_; lean_object* v_body_4436_; uint8_t v_nondep_4437_; lean_object* v___x_4438_; lean_object* v___f_4439_; lean_object* v___x_4440_; lean_object* v___x_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; 
v_declName_4433_ = lean_ctor_get(v_a_4422_, 0);
lean_inc(v_declName_4433_);
v_type_4434_ = lean_ctor_get(v_a_4422_, 1);
lean_inc_ref_n(v_type_4434_, 2);
v_value_4435_ = lean_ctor_get(v_a_4422_, 2);
lean_inc_ref_n(v_value_4435_, 2);
v_body_4436_ = lean_ctor_get(v_a_4422_, 3);
lean_inc_ref(v_body_4436_);
v_nondep_4437_ = lean_ctor_get_uint8(v_a_4422_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_a_4422_, 4);
v___x_4438_ = lean_box(v_nondep_4437_);
v___f_4439_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__2___boxed), 17, 9);
lean_closure_set(v___f_4439_, 0, v___x_4411_);
lean_closure_set(v___f_4439_, 1, v_declName_4433_);
lean_closure_set(v___f_4439_, 2, v_body_4436_);
lean_closure_set(v___f_4439_, 3, v___x_4438_);
lean_closure_set(v___f_4439_, 4, v___f_4412_);
lean_closure_set(v___f_4439_, 5, v_type_4434_);
lean_closure_set(v___f_4439_, 6, v_value_4435_);
lean_closure_set(v___f_4439_, 7, v___x_4413_);
lean_closure_set(v___f_4439_, 8, v_mvarId_4410_);
v___x_4440_ = lean_unsigned_to_nat(2u);
v___x_4441_ = lean_mk_empty_array_with_capacity(v___x_4440_);
v___x_4442_ = lean_array_push(v___x_4441_, v_type_4434_);
v___x_4443_ = lean_array_push(v___x_4442_, v_value_4435_);
v___x_4444_ = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_4443_, v_givenNames_4414_, v___f_4439_, v_config_4415_, v___y_4416_, v___y_4417_, v___y_4418_, v___y_4419_);
return v___x_4444_;
}
default: 
{
lean_object* v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; 
lean_dec(v_a_4422_);
lean_dec(v_givenNames_4414_);
lean_dec_ref(v___f_4412_);
lean_dec_ref(v___x_4411_);
v___x_4445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4445_, 0, v_mvarId_4410_);
v___x_4446_ = lean_obj_once(&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3, &l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3_once, _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3);
v___x_4447_ = l_Lean_Meta_throwTacticEx___redArg(v___x_4413_, v___x_4445_, v___x_4446_, v___y_4416_, v___y_4417_, v___y_4418_, v___y_4419_);
return v___x_4447_;
}
}
}
else
{
lean_object* v_a_4448_; lean_object* v___x_4450_; uint8_t v_isShared_4451_; uint8_t v_isSharedCheck_4455_; 
lean_dec(v_givenNames_4414_);
lean_dec(v___x_4413_);
lean_dec_ref(v___f_4412_);
lean_dec_ref(v___x_4411_);
lean_dec(v_mvarId_4410_);
v_a_4448_ = lean_ctor_get(v___x_4421_, 0);
v_isSharedCheck_4455_ = !lean_is_exclusive(v___x_4421_);
if (v_isSharedCheck_4455_ == 0)
{
v___x_4450_ = v___x_4421_;
v_isShared_4451_ = v_isSharedCheck_4455_;
goto v_resetjp_4449_;
}
else
{
lean_inc(v_a_4448_);
lean_dec(v___x_4421_);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___boxed(lean_object* v_mvarId_4456_, lean_object* v___x_4457_, lean_object* v___f_4458_, lean_object* v___x_4459_, lean_object* v_givenNames_4460_, lean_object* v_config_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_, lean_object* v___y_4466_){
_start:
{
lean_object* v_res_4467_; 
v_res_4467_ = l_Lean_MVarId_extractLetsLocalDecl___lam__3(v_mvarId_4456_, v___x_4457_, v___f_4458_, v___x_4459_, v_givenNames_4460_, v_config_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_);
lean_dec(v___y_4465_);
lean_dec_ref(v___y_4464_);
lean_dec(v___y_4463_);
lean_dec_ref(v___y_4462_);
lean_dec_ref(v_config_4461_);
return v_res_4467_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__4(lean_object* v___x_4468_, lean_object* v___x_4469_, lean_object* v_givenNames_4470_, lean_object* v_config_4471_, lean_object* v_mvarId_4472_, lean_object* v_fvars_4473_, lean_object* v___y_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_, lean_object* v___y_4477_){
_start:
{
lean_object* v___f_4479_; lean_object* v___f_4480_; lean_object* v___x_4481_; 
lean_inc_n(v_mvarId_4472_, 2);
v___f_4479_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__0___boxed), 10, 2);
lean_closure_set(v___f_4479_, 0, v_mvarId_4472_);
lean_closure_set(v___f_4479_, 1, v_fvars_4473_);
v___f_4480_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__3___boxed), 11, 6);
lean_closure_set(v___f_4480_, 0, v_mvarId_4472_);
lean_closure_set(v___f_4480_, 1, v___x_4468_);
lean_closure_set(v___f_4480_, 2, v___f_4479_);
lean_closure_set(v___f_4480_, 3, v___x_4469_);
lean_closure_set(v___f_4480_, 4, v_givenNames_4470_);
lean_closure_set(v___f_4480_, 5, v_config_4471_);
v___x_4481_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4472_, v___f_4480_, v___y_4474_, v___y_4475_, v___y_4476_, v___y_4477_);
return v___x_4481_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__4___boxed(lean_object* v___x_4482_, lean_object* v___x_4483_, lean_object* v_givenNames_4484_, lean_object* v_config_4485_, lean_object* v_mvarId_4486_, lean_object* v_fvars_4487_, lean_object* v___y_4488_, lean_object* v___y_4489_, lean_object* v___y_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_){
_start:
{
lean_object* v_res_4493_; 
v_res_4493_ = l_Lean_MVarId_extractLetsLocalDecl___lam__4(v___x_4482_, v___x_4483_, v_givenNames_4484_, v_config_4485_, v_mvarId_4486_, v_fvars_4487_, v___y_4488_, v___y_4489_, v___y_4490_, v___y_4491_);
lean_dec(v___y_4491_);
lean_dec_ref(v___y_4490_);
lean_dec(v___y_4489_);
lean_dec_ref(v___y_4488_);
return v_res_4493_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl(lean_object* v_mvarId_4494_, lean_object* v_fvarId_4495_, lean_object* v_givenNames_4496_, lean_object* v_config_4497_, lean_object* v_a_4498_, lean_object* v_a_4499_, lean_object* v_a_4500_, lean_object* v_a_4501_){
_start:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___f_4505_; lean_object* v___x_4506_; 
v___x_4503_ = l_Lean_instInhabitedExpr;
v___x_4504_ = ((lean_object*)(l_Lean_MVarId_extractLets___closed__1));
v___f_4505_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__4___boxed), 11, 4);
lean_closure_set(v___f_4505_, 0, v___x_4503_);
lean_closure_set(v___f_4505_, 1, v___x_4504_);
lean_closure_set(v___f_4505_, 2, v_givenNames_4496_);
lean_closure_set(v___f_4505_, 3, v_config_4497_);
lean_inc(v_mvarId_4494_);
v___x_4506_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4494_, v___x_4504_, v_a_4498_, v_a_4499_, v_a_4500_, v_a_4501_);
if (lean_obj_tag(v___x_4506_) == 0)
{
lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; uint8_t v___x_4510_; lean_object* v___x_4511_; 
lean_dec_ref_known(v___x_4506_, 1);
v___x_4507_ = lean_unsigned_to_nat(1u);
v___x_4508_ = lean_mk_empty_array_with_capacity(v___x_4507_);
v___x_4509_ = lean_array_push(v___x_4508_, v_fvarId_4495_);
v___x_4510_ = 0;
v___x_4511_ = l_Lean_MVarId_withReverted___redArg(v_mvarId_4494_, v___x_4509_, v___f_4505_, v___x_4510_, v_a_4498_, v_a_4499_, v_a_4500_, v_a_4501_);
return v___x_4511_;
}
else
{
lean_object* v_a_4512_; lean_object* v___x_4514_; uint8_t v_isShared_4515_; uint8_t v_isSharedCheck_4519_; 
lean_dec_ref(v___f_4505_);
lean_dec(v_fvarId_4495_);
lean_dec(v_mvarId_4494_);
v_a_4512_ = lean_ctor_get(v___x_4506_, 0);
v_isSharedCheck_4519_ = !lean_is_exclusive(v___x_4506_);
if (v_isSharedCheck_4519_ == 0)
{
v___x_4514_ = v___x_4506_;
v_isShared_4515_ = v_isSharedCheck_4519_;
goto v_resetjp_4513_;
}
else
{
lean_inc(v_a_4512_);
lean_dec(v___x_4506_);
v___x_4514_ = lean_box(0);
v_isShared_4515_ = v_isSharedCheck_4519_;
goto v_resetjp_4513_;
}
v_resetjp_4513_:
{
lean_object* v___x_4517_; 
if (v_isShared_4515_ == 0)
{
v___x_4517_ = v___x_4514_;
goto v_reusejp_4516_;
}
else
{
lean_object* v_reuseFailAlloc_4518_; 
v_reuseFailAlloc_4518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4518_, 0, v_a_4512_);
v___x_4517_ = v_reuseFailAlloc_4518_;
goto v_reusejp_4516_;
}
v_reusejp_4516_:
{
return v___x_4517_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___boxed(lean_object* v_mvarId_4520_, lean_object* v_fvarId_4521_, lean_object* v_givenNames_4522_, lean_object* v_config_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_, lean_object* v_a_4527_, lean_object* v_a_4528_){
_start:
{
lean_object* v_res_4529_; 
v_res_4529_ = l_Lean_MVarId_extractLetsLocalDecl(v_mvarId_4520_, v_fvarId_4521_, v_givenNames_4522_, v_config_4523_, v_a_4524_, v_a_4525_, v_a_4526_, v_a_4527_);
lean_dec(v_a_4527_);
lean_dec_ref(v_a_4526_);
lean_dec(v_a_4525_);
lean_dec_ref(v_a_4524_);
return v_res_4529_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___lam__0(lean_object* v_mvarId_4530_, lean_object* v___x_4531_, lean_object* v_config_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_){
_start:
{
lean_object* v___x_4538_; 
lean_inc(v___x_4531_);
lean_inc(v_mvarId_4530_);
v___x_4538_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4530_, v___x_4531_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_);
if (lean_obj_tag(v___x_4538_) == 0)
{
lean_object* v___x_4539_; 
lean_dec_ref_known(v___x_4538_, 1);
lean_inc(v_mvarId_4530_);
v___x_4539_ = l_Lean_MVarId_getType(v_mvarId_4530_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_);
if (lean_obj_tag(v___x_4539_) == 0)
{
lean_object* v_a_4540_; lean_object* v___x_4541_; 
v_a_4540_ = lean_ctor_get(v___x_4539_, 0);
lean_inc_n(v_a_4540_, 2);
lean_dec_ref_known(v___x_4539_, 1);
v___x_4541_ = l_Lean_Meta_liftLets(v_a_4540_, v_config_4532_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_);
if (lean_obj_tag(v___x_4541_) == 0)
{
lean_object* v_a_4542_; uint8_t v___x_4543_; 
v_a_4542_ = lean_ctor_get(v___x_4541_, 0);
lean_inc(v_a_4542_);
lean_dec_ref_known(v___x_4541_, 1);
v___x_4543_ = lean_expr_eqv(v_a_4540_, v_a_4542_);
lean_dec(v_a_4540_);
if (v___x_4543_ == 0)
{
lean_object* v___x_4544_; 
lean_dec(v___x_4531_);
v___x_4544_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4530_, v_a_4542_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_);
return v___x_4544_;
}
else
{
lean_object* v___x_4545_; 
lean_inc(v_mvarId_4530_);
v___x_4545_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4531_, v_mvarId_4530_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_);
if (lean_obj_tag(v___x_4545_) == 0)
{
lean_object* v___x_4546_; 
lean_dec_ref_known(v___x_4545_, 1);
v___x_4546_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4530_, v_a_4542_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_);
return v___x_4546_;
}
else
{
lean_object* v_a_4547_; lean_object* v___x_4549_; uint8_t v_isShared_4550_; uint8_t v_isSharedCheck_4554_; 
lean_dec(v_a_4542_);
lean_dec(v_mvarId_4530_);
v_a_4547_ = lean_ctor_get(v___x_4545_, 0);
v_isSharedCheck_4554_ = !lean_is_exclusive(v___x_4545_);
if (v_isSharedCheck_4554_ == 0)
{
v___x_4549_ = v___x_4545_;
v_isShared_4550_ = v_isSharedCheck_4554_;
goto v_resetjp_4548_;
}
else
{
lean_inc(v_a_4547_);
lean_dec(v___x_4545_);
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
else
{
lean_object* v_a_4555_; lean_object* v___x_4557_; uint8_t v_isShared_4558_; uint8_t v_isSharedCheck_4562_; 
lean_dec(v_a_4540_);
lean_dec(v___x_4531_);
lean_dec(v_mvarId_4530_);
v_a_4555_ = lean_ctor_get(v___x_4541_, 0);
v_isSharedCheck_4562_ = !lean_is_exclusive(v___x_4541_);
if (v_isSharedCheck_4562_ == 0)
{
v___x_4557_ = v___x_4541_;
v_isShared_4558_ = v_isSharedCheck_4562_;
goto v_resetjp_4556_;
}
else
{
lean_inc(v_a_4555_);
lean_dec(v___x_4541_);
v___x_4557_ = lean_box(0);
v_isShared_4558_ = v_isSharedCheck_4562_;
goto v_resetjp_4556_;
}
v_resetjp_4556_:
{
lean_object* v___x_4560_; 
if (v_isShared_4558_ == 0)
{
v___x_4560_ = v___x_4557_;
goto v_reusejp_4559_;
}
else
{
lean_object* v_reuseFailAlloc_4561_; 
v_reuseFailAlloc_4561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4561_, 0, v_a_4555_);
v___x_4560_ = v_reuseFailAlloc_4561_;
goto v_reusejp_4559_;
}
v_reusejp_4559_:
{
return v___x_4560_;
}
}
}
}
else
{
lean_object* v_a_4563_; lean_object* v___x_4565_; uint8_t v_isShared_4566_; uint8_t v_isSharedCheck_4570_; 
lean_dec_ref(v_config_4532_);
lean_dec(v___x_4531_);
lean_dec(v_mvarId_4530_);
v_a_4563_ = lean_ctor_get(v___x_4539_, 0);
v_isSharedCheck_4570_ = !lean_is_exclusive(v___x_4539_);
if (v_isSharedCheck_4570_ == 0)
{
v___x_4565_ = v___x_4539_;
v_isShared_4566_ = v_isSharedCheck_4570_;
goto v_resetjp_4564_;
}
else
{
lean_inc(v_a_4563_);
lean_dec(v___x_4539_);
v___x_4565_ = lean_box(0);
v_isShared_4566_ = v_isSharedCheck_4570_;
goto v_resetjp_4564_;
}
v_resetjp_4564_:
{
lean_object* v___x_4568_; 
if (v_isShared_4566_ == 0)
{
v___x_4568_ = v___x_4565_;
goto v_reusejp_4567_;
}
else
{
lean_object* v_reuseFailAlloc_4569_; 
v_reuseFailAlloc_4569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4569_, 0, v_a_4563_);
v___x_4568_ = v_reuseFailAlloc_4569_;
goto v_reusejp_4567_;
}
v_reusejp_4567_:
{
return v___x_4568_;
}
}
}
}
else
{
lean_object* v_a_4571_; lean_object* v___x_4573_; uint8_t v_isShared_4574_; uint8_t v_isSharedCheck_4578_; 
lean_dec_ref(v_config_4532_);
lean_dec(v___x_4531_);
lean_dec(v_mvarId_4530_);
v_a_4571_ = lean_ctor_get(v___x_4538_, 0);
v_isSharedCheck_4578_ = !lean_is_exclusive(v___x_4538_);
if (v_isSharedCheck_4578_ == 0)
{
v___x_4573_ = v___x_4538_;
v_isShared_4574_ = v_isSharedCheck_4578_;
goto v_resetjp_4572_;
}
else
{
lean_inc(v_a_4571_);
lean_dec(v___x_4538_);
v___x_4573_ = lean_box(0);
v_isShared_4574_ = v_isSharedCheck_4578_;
goto v_resetjp_4572_;
}
v_resetjp_4572_:
{
lean_object* v___x_4576_; 
if (v_isShared_4574_ == 0)
{
v___x_4576_ = v___x_4573_;
goto v_reusejp_4575_;
}
else
{
lean_object* v_reuseFailAlloc_4577_; 
v_reuseFailAlloc_4577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4577_, 0, v_a_4571_);
v___x_4576_ = v_reuseFailAlloc_4577_;
goto v_reusejp_4575_;
}
v_reusejp_4575_:
{
return v___x_4576_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___lam__0___boxed(lean_object* v_mvarId_4579_, lean_object* v___x_4580_, lean_object* v_config_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_){
_start:
{
lean_object* v_res_4587_; 
v_res_4587_ = l_Lean_MVarId_liftLets___lam__0(v_mvarId_4579_, v___x_4580_, v_config_4581_, v___y_4582_, v___y_4583_, v___y_4584_, v___y_4585_);
lean_dec(v___y_4585_);
lean_dec_ref(v___y_4584_);
lean_dec(v___y_4583_);
lean_dec_ref(v___y_4582_);
return v_res_4587_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets(lean_object* v_mvarId_4591_, lean_object* v_config_4592_, lean_object* v_a_4593_, lean_object* v_a_4594_, lean_object* v_a_4595_, lean_object* v_a_4596_){
_start:
{
lean_object* v___x_4598_; lean_object* v___f_4599_; lean_object* v___x_4600_; 
v___x_4598_ = ((lean_object*)(l_Lean_MVarId_liftLets___closed__1));
lean_inc(v_mvarId_4591_);
v___f_4599_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLets___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4599_, 0, v_mvarId_4591_);
lean_closure_set(v___f_4599_, 1, v___x_4598_);
lean_closure_set(v___f_4599_, 2, v_config_4592_);
v___x_4600_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4591_, v___f_4599_, v_a_4593_, v_a_4594_, v_a_4595_, v_a_4596_);
return v___x_4600_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___boxed(lean_object* v_mvarId_4601_, lean_object* v_config_4602_, lean_object* v_a_4603_, lean_object* v_a_4604_, lean_object* v_a_4605_, lean_object* v_a_4606_, lean_object* v_a_4607_){
_start:
{
lean_object* v_res_4608_; 
v_res_4608_ = l_Lean_MVarId_liftLets(v_mvarId_4601_, v_config_4602_, v_a_4603_, v_a_4604_, v_a_4605_, v_a_4606_);
lean_dec(v_a_4606_);
lean_dec_ref(v_a_4605_);
lean_dec(v_a_4604_);
lean_dec_ref(v_a_4603_);
return v_res_4608_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__0(lean_object* v_mvarId_4609_, lean_object* v_fvars_4610_, lean_object* v_targetNew_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_, lean_object* v___y_4614_, lean_object* v___y_4615_){
_start:
{
lean_object* v___x_4617_; 
v___x_4617_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4609_, v_targetNew_4611_, v___y_4612_, v___y_4613_, v___y_4614_, v___y_4615_);
if (lean_obj_tag(v___x_4617_) == 0)
{
lean_object* v_a_4618_; lean_object* v___x_4620_; uint8_t v_isShared_4621_; uint8_t v_isSharedCheck_4631_; 
v_a_4618_ = lean_ctor_get(v___x_4617_, 0);
v_isSharedCheck_4631_ = !lean_is_exclusive(v___x_4617_);
if (v_isSharedCheck_4631_ == 0)
{
v___x_4620_ = v___x_4617_;
v_isShared_4621_ = v_isSharedCheck_4631_;
goto v_resetjp_4619_;
}
else
{
lean_inc(v_a_4618_);
lean_dec(v___x_4617_);
v___x_4620_ = lean_box(0);
v_isShared_4621_ = v_isSharedCheck_4631_;
goto v_resetjp_4619_;
}
v_resetjp_4619_:
{
lean_object* v___x_4622_; size_t v_sz_4623_; size_t v___x_4624_; lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___x_4629_; 
v___x_4622_ = lean_box(0);
v_sz_4623_ = lean_array_size(v_fvars_4610_);
v___x_4624_ = ((size_t)0ULL);
v___x_4625_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_4623_, v___x_4624_, v_fvars_4610_);
v___x_4626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4626_, 0, v___x_4625_);
lean_ctor_set(v___x_4626_, 1, v_a_4618_);
v___x_4627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4627_, 0, v___x_4622_);
lean_ctor_set(v___x_4627_, 1, v___x_4626_);
if (v_isShared_4621_ == 0)
{
lean_ctor_set(v___x_4620_, 0, v___x_4627_);
v___x_4629_ = v___x_4620_;
goto v_reusejp_4628_;
}
else
{
lean_object* v_reuseFailAlloc_4630_; 
v_reuseFailAlloc_4630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4630_, 0, v___x_4627_);
v___x_4629_ = v_reuseFailAlloc_4630_;
goto v_reusejp_4628_;
}
v_reusejp_4628_:
{
return v___x_4629_;
}
}
}
else
{
lean_object* v_a_4632_; lean_object* v___x_4634_; uint8_t v_isShared_4635_; uint8_t v_isSharedCheck_4639_; 
lean_dec_ref(v_fvars_4610_);
v_a_4632_ = lean_ctor_get(v___x_4617_, 0);
v_isSharedCheck_4639_ = !lean_is_exclusive(v___x_4617_);
if (v_isSharedCheck_4639_ == 0)
{
v___x_4634_ = v___x_4617_;
v_isShared_4635_ = v_isSharedCheck_4639_;
goto v_resetjp_4633_;
}
else
{
lean_inc(v_a_4632_);
lean_dec(v___x_4617_);
v___x_4634_ = lean_box(0);
v_isShared_4635_ = v_isSharedCheck_4639_;
goto v_resetjp_4633_;
}
v_resetjp_4633_:
{
lean_object* v___x_4637_; 
if (v_isShared_4635_ == 0)
{
v___x_4637_ = v___x_4634_;
goto v_reusejp_4636_;
}
else
{
lean_object* v_reuseFailAlloc_4638_; 
v_reuseFailAlloc_4638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4638_, 0, v_a_4632_);
v___x_4637_ = v_reuseFailAlloc_4638_;
goto v_reusejp_4636_;
}
v_reusejp_4636_:
{
return v___x_4637_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__0___boxed(lean_object* v_mvarId_4640_, lean_object* v_fvars_4641_, lean_object* v_targetNew_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_){
_start:
{
lean_object* v_res_4648_; 
v_res_4648_ = l_Lean_MVarId_liftLetsLocalDecl___lam__0(v_mvarId_4640_, v_fvars_4641_, v_targetNew_4642_, v___y_4643_, v___y_4644_, v___y_4645_, v___y_4646_);
lean_dec(v___y_4646_);
lean_dec_ref(v___y_4645_);
lean_dec(v___y_4644_);
lean_dec_ref(v___y_4643_);
return v_res_4648_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__1(lean_object* v_mvarId_4649_, lean_object* v_config_4650_, lean_object* v___f_4651_, lean_object* v___x_4652_, lean_object* v___y_4653_, lean_object* v___y_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_){
_start:
{
lean_object* v___x_4658_; 
lean_inc(v_mvarId_4649_);
v___x_4658_ = l_Lean_MVarId_getType(v_mvarId_4649_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_);
if (lean_obj_tag(v___x_4658_) == 0)
{
lean_object* v_a_4659_; 
v_a_4659_ = lean_ctor_get(v___x_4658_, 0);
lean_inc(v_a_4659_);
lean_dec_ref_known(v___x_4658_, 1);
switch(lean_obj_tag(v_a_4659_))
{
case 7:
{
lean_object* v_binderName_4660_; lean_object* v_binderType_4661_; lean_object* v_body_4662_; uint8_t v_binderInfo_4663_; lean_object* v___x_4664_; 
v_binderName_4660_ = lean_ctor_get(v_a_4659_, 0);
lean_inc(v_binderName_4660_);
v_binderType_4661_ = lean_ctor_get(v_a_4659_, 1);
lean_inc_ref_n(v_binderType_4661_, 2);
v_body_4662_ = lean_ctor_get(v_a_4659_, 2);
lean_inc_ref(v_body_4662_);
v_binderInfo_4663_ = lean_ctor_get_uint8(v_a_4659_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_4659_, 3);
v___x_4664_ = l_Lean_Meta_liftLets(v_binderType_4661_, v_config_4650_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_);
if (lean_obj_tag(v___x_4664_) == 0)
{
lean_object* v_a_4665_; lean_object* v___y_4667_; lean_object* v___y_4668_; lean_object* v___y_4669_; lean_object* v___y_4670_; uint8_t v___x_4673_; 
v_a_4665_ = lean_ctor_get(v___x_4664_, 0);
lean_inc(v_a_4665_);
lean_dec_ref_known(v___x_4664_, 1);
v___x_4673_ = lean_expr_eqv(v_binderType_4661_, v_a_4665_);
lean_dec_ref(v_binderType_4661_);
if (v___x_4673_ == 0)
{
lean_dec(v___x_4652_);
lean_dec(v_mvarId_4649_);
v___y_4667_ = v___y_4653_;
v___y_4668_ = v___y_4654_;
v___y_4669_ = v___y_4655_;
v___y_4670_ = v___y_4656_;
goto v___jp_4666_;
}
else
{
lean_object* v___x_4674_; 
v___x_4674_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4652_, v_mvarId_4649_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_);
if (lean_obj_tag(v___x_4674_) == 0)
{
lean_dec_ref_known(v___x_4674_, 1);
v___y_4667_ = v___y_4653_;
v___y_4668_ = v___y_4654_;
v___y_4669_ = v___y_4655_;
v___y_4670_ = v___y_4656_;
goto v___jp_4666_;
}
else
{
lean_object* v_a_4675_; lean_object* v___x_4677_; uint8_t v_isShared_4678_; uint8_t v_isSharedCheck_4682_; 
lean_dec(v_a_4665_);
lean_dec_ref(v_body_4662_);
lean_dec(v_binderName_4660_);
lean_dec(v___y_4656_);
lean_dec_ref(v___y_4655_);
lean_dec(v___y_4654_);
lean_dec_ref(v___y_4653_);
lean_dec_ref(v___f_4651_);
v_a_4675_ = lean_ctor_get(v___x_4674_, 0);
v_isSharedCheck_4682_ = !lean_is_exclusive(v___x_4674_);
if (v_isSharedCheck_4682_ == 0)
{
v___x_4677_ = v___x_4674_;
v_isShared_4678_ = v_isSharedCheck_4682_;
goto v_resetjp_4676_;
}
else
{
lean_inc(v_a_4675_);
lean_dec(v___x_4674_);
v___x_4677_ = lean_box(0);
v_isShared_4678_ = v_isSharedCheck_4682_;
goto v_resetjp_4676_;
}
v_resetjp_4676_:
{
lean_object* v___x_4680_; 
if (v_isShared_4678_ == 0)
{
v___x_4680_ = v___x_4677_;
goto v_reusejp_4679_;
}
else
{
lean_object* v_reuseFailAlloc_4681_; 
v_reuseFailAlloc_4681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4681_, 0, v_a_4675_);
v___x_4680_ = v_reuseFailAlloc_4681_;
goto v_reusejp_4679_;
}
v_reusejp_4679_:
{
return v___x_4680_;
}
}
}
}
v___jp_4666_:
{
lean_object* v___x_4671_; lean_object* v___x_4672_; 
v___x_4671_ = l_Lean_Expr_forallE___override(v_binderName_4660_, v_a_4665_, v_body_4662_, v_binderInfo_4663_);
v___x_4672_ = lean_apply_6(v___f_4651_, v___x_4671_, v___y_4667_, v___y_4668_, v___y_4669_, v___y_4670_, lean_box(0));
return v___x_4672_;
}
}
else
{
lean_object* v_a_4683_; lean_object* v___x_4685_; uint8_t v_isShared_4686_; uint8_t v_isSharedCheck_4690_; 
lean_dec_ref(v_body_4662_);
lean_dec_ref(v_binderType_4661_);
lean_dec(v_binderName_4660_);
lean_dec(v___y_4656_);
lean_dec_ref(v___y_4655_);
lean_dec(v___y_4654_);
lean_dec_ref(v___y_4653_);
lean_dec(v___x_4652_);
lean_dec_ref(v___f_4651_);
lean_dec(v_mvarId_4649_);
v_a_4683_ = lean_ctor_get(v___x_4664_, 0);
v_isSharedCheck_4690_ = !lean_is_exclusive(v___x_4664_);
if (v_isSharedCheck_4690_ == 0)
{
v___x_4685_ = v___x_4664_;
v_isShared_4686_ = v_isSharedCheck_4690_;
goto v_resetjp_4684_;
}
else
{
lean_inc(v_a_4683_);
lean_dec(v___x_4664_);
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
case 8:
{
lean_object* v_declName_4691_; lean_object* v_type_4692_; lean_object* v_value_4693_; lean_object* v_body_4694_; uint8_t v_nondep_4695_; lean_object* v___x_4696_; 
v_declName_4691_ = lean_ctor_get(v_a_4659_, 0);
lean_inc(v_declName_4691_);
v_type_4692_ = lean_ctor_get(v_a_4659_, 1);
lean_inc_ref_n(v_type_4692_, 2);
v_value_4693_ = lean_ctor_get(v_a_4659_, 2);
lean_inc_ref(v_value_4693_);
v_body_4694_ = lean_ctor_get(v_a_4659_, 3);
lean_inc_ref(v_body_4694_);
v_nondep_4695_ = lean_ctor_get_uint8(v_a_4659_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_a_4659_, 4);
lean_inc_ref(v_config_4650_);
v___x_4696_ = l_Lean_Meta_liftLets(v_type_4692_, v_config_4650_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_);
if (lean_obj_tag(v___x_4696_) == 0)
{
lean_object* v_a_4697_; lean_object* v___x_4698_; 
v_a_4697_ = lean_ctor_get(v___x_4696_, 0);
lean_inc(v_a_4697_);
lean_dec_ref_known(v___x_4696_, 1);
lean_inc_ref(v_value_4693_);
v___x_4698_ = l_Lean_Meta_liftLets(v_value_4693_, v_config_4650_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_);
if (lean_obj_tag(v___x_4698_) == 0)
{
lean_object* v_a_4699_; lean_object* v___y_4701_; lean_object* v___y_4702_; lean_object* v___y_4703_; lean_object* v___y_4704_; uint8_t v___x_4707_; 
v_a_4699_ = lean_ctor_get(v___x_4698_, 0);
lean_inc(v_a_4699_);
lean_dec_ref_known(v___x_4698_, 1);
v___x_4707_ = lean_expr_eqv(v_type_4692_, v_a_4697_);
lean_dec_ref(v_type_4692_);
if (v___x_4707_ == 0)
{
lean_dec_ref(v_value_4693_);
lean_dec(v___x_4652_);
lean_dec(v_mvarId_4649_);
v___y_4701_ = v___y_4653_;
v___y_4702_ = v___y_4654_;
v___y_4703_ = v___y_4655_;
v___y_4704_ = v___y_4656_;
goto v___jp_4700_;
}
else
{
uint8_t v___x_4708_; 
v___x_4708_ = lean_expr_eqv(v_value_4693_, v_a_4699_);
lean_dec_ref(v_value_4693_);
if (v___x_4708_ == 0)
{
lean_dec(v___x_4652_);
lean_dec(v_mvarId_4649_);
v___y_4701_ = v___y_4653_;
v___y_4702_ = v___y_4654_;
v___y_4703_ = v___y_4655_;
v___y_4704_ = v___y_4656_;
goto v___jp_4700_;
}
else
{
lean_object* v___x_4709_; 
v___x_4709_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4652_, v_mvarId_4649_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_);
if (lean_obj_tag(v___x_4709_) == 0)
{
lean_dec_ref_known(v___x_4709_, 1);
v___y_4701_ = v___y_4653_;
v___y_4702_ = v___y_4654_;
v___y_4703_ = v___y_4655_;
v___y_4704_ = v___y_4656_;
goto v___jp_4700_;
}
else
{
lean_object* v_a_4710_; lean_object* v___x_4712_; uint8_t v_isShared_4713_; uint8_t v_isSharedCheck_4717_; 
lean_dec(v_a_4699_);
lean_dec(v_a_4697_);
lean_dec_ref(v_body_4694_);
lean_dec(v_declName_4691_);
lean_dec(v___y_4656_);
lean_dec_ref(v___y_4655_);
lean_dec(v___y_4654_);
lean_dec_ref(v___y_4653_);
lean_dec_ref(v___f_4651_);
v_a_4710_ = lean_ctor_get(v___x_4709_, 0);
v_isSharedCheck_4717_ = !lean_is_exclusive(v___x_4709_);
if (v_isSharedCheck_4717_ == 0)
{
v___x_4712_ = v___x_4709_;
v_isShared_4713_ = v_isSharedCheck_4717_;
goto v_resetjp_4711_;
}
else
{
lean_inc(v_a_4710_);
lean_dec(v___x_4709_);
v___x_4712_ = lean_box(0);
v_isShared_4713_ = v_isSharedCheck_4717_;
goto v_resetjp_4711_;
}
v_resetjp_4711_:
{
lean_object* v___x_4715_; 
if (v_isShared_4713_ == 0)
{
v___x_4715_ = v___x_4712_;
goto v_reusejp_4714_;
}
else
{
lean_object* v_reuseFailAlloc_4716_; 
v_reuseFailAlloc_4716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4716_, 0, v_a_4710_);
v___x_4715_ = v_reuseFailAlloc_4716_;
goto v_reusejp_4714_;
}
v_reusejp_4714_:
{
return v___x_4715_;
}
}
}
}
}
v___jp_4700_:
{
lean_object* v___x_4705_; lean_object* v___x_4706_; 
v___x_4705_ = l_Lean_Expr_letE___override(v_declName_4691_, v_a_4697_, v_a_4699_, v_body_4694_, v_nondep_4695_);
v___x_4706_ = lean_apply_6(v___f_4651_, v___x_4705_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, lean_box(0));
return v___x_4706_;
}
}
else
{
lean_object* v_a_4718_; lean_object* v___x_4720_; uint8_t v_isShared_4721_; uint8_t v_isSharedCheck_4725_; 
lean_dec(v_a_4697_);
lean_dec_ref(v_body_4694_);
lean_dec_ref(v_value_4693_);
lean_dec_ref(v_type_4692_);
lean_dec(v_declName_4691_);
lean_dec(v___y_4656_);
lean_dec_ref(v___y_4655_);
lean_dec(v___y_4654_);
lean_dec_ref(v___y_4653_);
lean_dec(v___x_4652_);
lean_dec_ref(v___f_4651_);
lean_dec(v_mvarId_4649_);
v_a_4718_ = lean_ctor_get(v___x_4698_, 0);
v_isSharedCheck_4725_ = !lean_is_exclusive(v___x_4698_);
if (v_isSharedCheck_4725_ == 0)
{
v___x_4720_ = v___x_4698_;
v_isShared_4721_ = v_isSharedCheck_4725_;
goto v_resetjp_4719_;
}
else
{
lean_inc(v_a_4718_);
lean_dec(v___x_4698_);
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
else
{
lean_object* v_a_4726_; lean_object* v___x_4728_; uint8_t v_isShared_4729_; uint8_t v_isSharedCheck_4733_; 
lean_dec_ref(v_body_4694_);
lean_dec_ref(v_value_4693_);
lean_dec_ref(v_type_4692_);
lean_dec(v_declName_4691_);
lean_dec(v___y_4656_);
lean_dec_ref(v___y_4655_);
lean_dec(v___y_4654_);
lean_dec_ref(v___y_4653_);
lean_dec(v___x_4652_);
lean_dec_ref(v___f_4651_);
lean_dec_ref(v_config_4650_);
lean_dec(v_mvarId_4649_);
v_a_4726_ = lean_ctor_get(v___x_4696_, 0);
v_isSharedCheck_4733_ = !lean_is_exclusive(v___x_4696_);
if (v_isSharedCheck_4733_ == 0)
{
v___x_4728_ = v___x_4696_;
v_isShared_4729_ = v_isSharedCheck_4733_;
goto v_resetjp_4727_;
}
else
{
lean_inc(v_a_4726_);
lean_dec(v___x_4696_);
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
default: 
{
lean_object* v___x_4734_; lean_object* v___x_4735_; lean_object* v___x_4736_; 
lean_dec(v_a_4659_);
lean_dec_ref(v___f_4651_);
lean_dec_ref(v_config_4650_);
v___x_4734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4734_, 0, v_mvarId_4649_);
v___x_4735_ = lean_obj_once(&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3, &l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3_once, _init_l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3);
v___x_4736_ = l_Lean_Meta_throwTacticEx___redArg(v___x_4652_, v___x_4734_, v___x_4735_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_);
lean_dec(v___y_4656_);
lean_dec_ref(v___y_4655_);
lean_dec(v___y_4654_);
lean_dec_ref(v___y_4653_);
return v___x_4736_;
}
}
}
else
{
lean_object* v_a_4737_; lean_object* v___x_4739_; uint8_t v_isShared_4740_; uint8_t v_isSharedCheck_4744_; 
lean_dec(v___y_4656_);
lean_dec_ref(v___y_4655_);
lean_dec(v___y_4654_);
lean_dec_ref(v___y_4653_);
lean_dec(v___x_4652_);
lean_dec_ref(v___f_4651_);
lean_dec_ref(v_config_4650_);
lean_dec(v_mvarId_4649_);
v_a_4737_ = lean_ctor_get(v___x_4658_, 0);
v_isSharedCheck_4744_ = !lean_is_exclusive(v___x_4658_);
if (v_isSharedCheck_4744_ == 0)
{
v___x_4739_ = v___x_4658_;
v_isShared_4740_ = v_isSharedCheck_4744_;
goto v_resetjp_4738_;
}
else
{
lean_inc(v_a_4737_);
lean_dec(v___x_4658_);
v___x_4739_ = lean_box(0);
v_isShared_4740_ = v_isSharedCheck_4744_;
goto v_resetjp_4738_;
}
v_resetjp_4738_:
{
lean_object* v___x_4742_; 
if (v_isShared_4740_ == 0)
{
v___x_4742_ = v___x_4739_;
goto v_reusejp_4741_;
}
else
{
lean_object* v_reuseFailAlloc_4743_; 
v_reuseFailAlloc_4743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4743_, 0, v_a_4737_);
v___x_4742_ = v_reuseFailAlloc_4743_;
goto v_reusejp_4741_;
}
v_reusejp_4741_:
{
return v___x_4742_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__1___boxed(lean_object* v_mvarId_4745_, lean_object* v_config_4746_, lean_object* v___f_4747_, lean_object* v___x_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_, lean_object* v___y_4753_){
_start:
{
lean_object* v_res_4754_; 
v_res_4754_ = l_Lean_MVarId_liftLetsLocalDecl___lam__1(v_mvarId_4745_, v_config_4746_, v___f_4747_, v___x_4748_, v___y_4749_, v___y_4750_, v___y_4751_, v___y_4752_);
return v_res_4754_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__2(lean_object* v_config_4755_, lean_object* v___x_4756_, lean_object* v_mvarId_4757_, lean_object* v_fvars_4758_, lean_object* v___y_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_, lean_object* v___y_4762_){
_start:
{
lean_object* v___f_4764_; lean_object* v___f_4765_; lean_object* v___x_4766_; 
lean_inc_n(v_mvarId_4757_, 2);
v___f_4764_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__0___boxed), 8, 2);
lean_closure_set(v___f_4764_, 0, v_mvarId_4757_);
lean_closure_set(v___f_4764_, 1, v_fvars_4758_);
v___f_4765_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4765_, 0, v_mvarId_4757_);
lean_closure_set(v___f_4765_, 1, v_config_4755_);
lean_closure_set(v___f_4765_, 2, v___f_4764_);
lean_closure_set(v___f_4765_, 3, v___x_4756_);
v___x_4766_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4757_, v___f_4765_, v___y_4759_, v___y_4760_, v___y_4761_, v___y_4762_);
return v___x_4766_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__2___boxed(lean_object* v_config_4767_, lean_object* v___x_4768_, lean_object* v_mvarId_4769_, lean_object* v_fvars_4770_, lean_object* v___y_4771_, lean_object* v___y_4772_, lean_object* v___y_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_){
_start:
{
lean_object* v_res_4776_; 
v_res_4776_ = l_Lean_MVarId_liftLetsLocalDecl___lam__2(v_config_4767_, v___x_4768_, v_mvarId_4769_, v_fvars_4770_, v___y_4771_, v___y_4772_, v___y_4773_, v___y_4774_);
lean_dec(v___y_4774_);
lean_dec_ref(v___y_4773_);
lean_dec(v___y_4772_);
lean_dec_ref(v___y_4771_);
return v_res_4776_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl(lean_object* v_mvarId_4777_, lean_object* v_fvarId_4778_, lean_object* v_config_4779_, lean_object* v_a_4780_, lean_object* v_a_4781_, lean_object* v_a_4782_, lean_object* v_a_4783_){
_start:
{
lean_object* v___x_4785_; lean_object* v___f_4786_; lean_object* v___x_4787_; 
v___x_4785_ = ((lean_object*)(l_Lean_MVarId_liftLets___closed__1));
v___f_4786_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__2___boxed), 9, 2);
lean_closure_set(v___f_4786_, 0, v_config_4779_);
lean_closure_set(v___f_4786_, 1, v___x_4785_);
lean_inc(v_mvarId_4777_);
v___x_4787_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4777_, v___x_4785_, v_a_4780_, v_a_4781_, v_a_4782_, v_a_4783_);
if (lean_obj_tag(v___x_4787_) == 0)
{
lean_object* v___x_4788_; lean_object* v___x_4789_; lean_object* v___x_4790_; uint8_t v___x_4791_; lean_object* v___x_4792_; 
lean_dec_ref_known(v___x_4787_, 1);
v___x_4788_ = lean_unsigned_to_nat(1u);
v___x_4789_ = lean_mk_empty_array_with_capacity(v___x_4788_);
v___x_4790_ = lean_array_push(v___x_4789_, v_fvarId_4778_);
v___x_4791_ = 0;
v___x_4792_ = l_Lean_MVarId_withReverted___redArg(v_mvarId_4777_, v___x_4790_, v___f_4786_, v___x_4791_, v_a_4780_, v_a_4781_, v_a_4782_, v_a_4783_);
if (lean_obj_tag(v___x_4792_) == 0)
{
lean_object* v_a_4793_; lean_object* v___x_4795_; uint8_t v_isShared_4796_; uint8_t v_isSharedCheck_4801_; 
v_a_4793_ = lean_ctor_get(v___x_4792_, 0);
v_isSharedCheck_4801_ = !lean_is_exclusive(v___x_4792_);
if (v_isSharedCheck_4801_ == 0)
{
v___x_4795_ = v___x_4792_;
v_isShared_4796_ = v_isSharedCheck_4801_;
goto v_resetjp_4794_;
}
else
{
lean_inc(v_a_4793_);
lean_dec(v___x_4792_);
v___x_4795_ = lean_box(0);
v_isShared_4796_ = v_isSharedCheck_4801_;
goto v_resetjp_4794_;
}
v_resetjp_4794_:
{
lean_object* v_snd_4797_; lean_object* v___x_4799_; 
v_snd_4797_ = lean_ctor_get(v_a_4793_, 1);
lean_inc(v_snd_4797_);
lean_dec(v_a_4793_);
if (v_isShared_4796_ == 0)
{
lean_ctor_set(v___x_4795_, 0, v_snd_4797_);
v___x_4799_ = v___x_4795_;
goto v_reusejp_4798_;
}
else
{
lean_object* v_reuseFailAlloc_4800_; 
v_reuseFailAlloc_4800_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4800_, 0, v_snd_4797_);
v___x_4799_ = v_reuseFailAlloc_4800_;
goto v_reusejp_4798_;
}
v_reusejp_4798_:
{
return v___x_4799_;
}
}
}
else
{
lean_object* v_a_4802_; lean_object* v___x_4804_; uint8_t v_isShared_4805_; uint8_t v_isSharedCheck_4809_; 
v_a_4802_ = lean_ctor_get(v___x_4792_, 0);
v_isSharedCheck_4809_ = !lean_is_exclusive(v___x_4792_);
if (v_isSharedCheck_4809_ == 0)
{
v___x_4804_ = v___x_4792_;
v_isShared_4805_ = v_isSharedCheck_4809_;
goto v_resetjp_4803_;
}
else
{
lean_inc(v_a_4802_);
lean_dec(v___x_4792_);
v___x_4804_ = lean_box(0);
v_isShared_4805_ = v_isSharedCheck_4809_;
goto v_resetjp_4803_;
}
v_resetjp_4803_:
{
lean_object* v___x_4807_; 
if (v_isShared_4805_ == 0)
{
v___x_4807_ = v___x_4804_;
goto v_reusejp_4806_;
}
else
{
lean_object* v_reuseFailAlloc_4808_; 
v_reuseFailAlloc_4808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4808_, 0, v_a_4802_);
v___x_4807_ = v_reuseFailAlloc_4808_;
goto v_reusejp_4806_;
}
v_reusejp_4806_:
{
return v___x_4807_;
}
}
}
}
else
{
lean_object* v_a_4810_; lean_object* v___x_4812_; uint8_t v_isShared_4813_; uint8_t v_isSharedCheck_4817_; 
lean_dec_ref(v___f_4786_);
lean_dec(v_fvarId_4778_);
lean_dec(v_mvarId_4777_);
v_a_4810_ = lean_ctor_get(v___x_4787_, 0);
v_isSharedCheck_4817_ = !lean_is_exclusive(v___x_4787_);
if (v_isSharedCheck_4817_ == 0)
{
v___x_4812_ = v___x_4787_;
v_isShared_4813_ = v_isSharedCheck_4817_;
goto v_resetjp_4811_;
}
else
{
lean_inc(v_a_4810_);
lean_dec(v___x_4787_);
v___x_4812_ = lean_box(0);
v_isShared_4813_ = v_isSharedCheck_4817_;
goto v_resetjp_4811_;
}
v_resetjp_4811_:
{
lean_object* v___x_4815_; 
if (v_isShared_4813_ == 0)
{
v___x_4815_ = v___x_4812_;
goto v_reusejp_4814_;
}
else
{
lean_object* v_reuseFailAlloc_4816_; 
v_reuseFailAlloc_4816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4816_, 0, v_a_4810_);
v___x_4815_ = v_reuseFailAlloc_4816_;
goto v_reusejp_4814_;
}
v_reusejp_4814_:
{
return v___x_4815_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___boxed(lean_object* v_mvarId_4818_, lean_object* v_fvarId_4819_, lean_object* v_config_4820_, lean_object* v_a_4821_, lean_object* v_a_4822_, lean_object* v_a_4823_, lean_object* v_a_4824_, lean_object* v_a_4825_){
_start:
{
lean_object* v_res_4826_; 
v_res_4826_ = l_Lean_MVarId_liftLetsLocalDecl(v_mvarId_4818_, v_fvarId_4819_, v_config_4820_, v_a_4821_, v_a_4822_, v_a_4823_, v_a_4824_);
lean_dec(v_a_4824_);
lean_dec_ref(v_a_4823_);
lean_dec(v_a_4822_);
lean_dec_ref(v_a_4821_);
return v_res_4826_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___lam__0(lean_object* v_mvarId_4827_, lean_object* v___x_4828_, uint8_t v_failIfUnchanged_4829_, lean_object* v___y_4830_, lean_object* v___y_4831_, lean_object* v___y_4832_, lean_object* v___y_4833_){
_start:
{
lean_object* v___x_4835_; 
lean_inc(v___x_4828_);
lean_inc(v_mvarId_4827_);
v___x_4835_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4827_, v___x_4828_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_);
if (lean_obj_tag(v___x_4835_) == 0)
{
lean_object* v___x_4836_; 
lean_dec_ref_known(v___x_4835_, 1);
lean_inc(v_mvarId_4827_);
v___x_4836_ = l_Lean_MVarId_getType(v_mvarId_4827_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_);
if (lean_obj_tag(v___x_4836_) == 0)
{
lean_object* v_a_4837_; lean_object* v___x_4838_; 
v_a_4837_ = lean_ctor_get(v___x_4836_, 0);
lean_inc_n(v_a_4837_, 2);
lean_dec_ref_known(v___x_4836_, 1);
v___x_4838_ = l_Lean_Meta_letToHave(v_a_4837_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_);
if (lean_obj_tag(v___x_4838_) == 0)
{
if (v_failIfUnchanged_4829_ == 0)
{
lean_object* v_a_4839_; lean_object* v___x_4840_; 
lean_dec(v_a_4837_);
lean_dec(v___x_4828_);
v_a_4839_ = lean_ctor_get(v___x_4838_, 0);
lean_inc(v_a_4839_);
lean_dec_ref_known(v___x_4838_, 1);
v___x_4840_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4827_, v_a_4839_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_);
return v___x_4840_;
}
else
{
lean_object* v_a_4841_; uint8_t v___x_4842_; 
v_a_4841_ = lean_ctor_get(v___x_4838_, 0);
lean_inc(v_a_4841_);
lean_dec_ref_known(v___x_4838_, 1);
v___x_4842_ = lean_expr_eqv(v_a_4837_, v_a_4841_);
lean_dec(v_a_4837_);
if (v___x_4842_ == 0)
{
lean_object* v___x_4843_; 
lean_dec(v___x_4828_);
v___x_4843_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4827_, v_a_4841_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_);
return v___x_4843_;
}
else
{
lean_object* v___x_4844_; 
lean_inc(v_mvarId_4827_);
v___x_4844_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4828_, v_mvarId_4827_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_);
if (lean_obj_tag(v___x_4844_) == 0)
{
lean_object* v___x_4845_; 
lean_dec_ref_known(v___x_4844_, 1);
v___x_4845_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4827_, v_a_4841_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_);
return v___x_4845_;
}
else
{
lean_object* v_a_4846_; lean_object* v___x_4848_; uint8_t v_isShared_4849_; uint8_t v_isSharedCheck_4853_; 
lean_dec(v_a_4841_);
lean_dec(v_mvarId_4827_);
v_a_4846_ = lean_ctor_get(v___x_4844_, 0);
v_isSharedCheck_4853_ = !lean_is_exclusive(v___x_4844_);
if (v_isSharedCheck_4853_ == 0)
{
v___x_4848_ = v___x_4844_;
v_isShared_4849_ = v_isSharedCheck_4853_;
goto v_resetjp_4847_;
}
else
{
lean_inc(v_a_4846_);
lean_dec(v___x_4844_);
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
}
}
else
{
lean_object* v_a_4854_; lean_object* v___x_4856_; uint8_t v_isShared_4857_; uint8_t v_isSharedCheck_4861_; 
lean_dec(v_a_4837_);
lean_dec(v___x_4828_);
lean_dec(v_mvarId_4827_);
v_a_4854_ = lean_ctor_get(v___x_4838_, 0);
v_isSharedCheck_4861_ = !lean_is_exclusive(v___x_4838_);
if (v_isSharedCheck_4861_ == 0)
{
v___x_4856_ = v___x_4838_;
v_isShared_4857_ = v_isSharedCheck_4861_;
goto v_resetjp_4855_;
}
else
{
lean_inc(v_a_4854_);
lean_dec(v___x_4838_);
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
else
{
lean_object* v_a_4862_; lean_object* v___x_4864_; uint8_t v_isShared_4865_; uint8_t v_isSharedCheck_4869_; 
lean_dec(v___x_4828_);
lean_dec(v_mvarId_4827_);
v_a_4862_ = lean_ctor_get(v___x_4836_, 0);
v_isSharedCheck_4869_ = !lean_is_exclusive(v___x_4836_);
if (v_isSharedCheck_4869_ == 0)
{
v___x_4864_ = v___x_4836_;
v_isShared_4865_ = v_isSharedCheck_4869_;
goto v_resetjp_4863_;
}
else
{
lean_inc(v_a_4862_);
lean_dec(v___x_4836_);
v___x_4864_ = lean_box(0);
v_isShared_4865_ = v_isSharedCheck_4869_;
goto v_resetjp_4863_;
}
v_resetjp_4863_:
{
lean_object* v___x_4867_; 
if (v_isShared_4865_ == 0)
{
v___x_4867_ = v___x_4864_;
goto v_reusejp_4866_;
}
else
{
lean_object* v_reuseFailAlloc_4868_; 
v_reuseFailAlloc_4868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4868_, 0, v_a_4862_);
v___x_4867_ = v_reuseFailAlloc_4868_;
goto v_reusejp_4866_;
}
v_reusejp_4866_:
{
return v___x_4867_;
}
}
}
}
else
{
lean_object* v_a_4870_; lean_object* v___x_4872_; uint8_t v_isShared_4873_; uint8_t v_isSharedCheck_4877_; 
lean_dec(v___x_4828_);
lean_dec(v_mvarId_4827_);
v_a_4870_ = lean_ctor_get(v___x_4835_, 0);
v_isSharedCheck_4877_ = !lean_is_exclusive(v___x_4835_);
if (v_isSharedCheck_4877_ == 0)
{
v___x_4872_ = v___x_4835_;
v_isShared_4873_ = v_isSharedCheck_4877_;
goto v_resetjp_4871_;
}
else
{
lean_inc(v_a_4870_);
lean_dec(v___x_4835_);
v___x_4872_ = lean_box(0);
v_isShared_4873_ = v_isSharedCheck_4877_;
goto v_resetjp_4871_;
}
v_resetjp_4871_:
{
lean_object* v___x_4875_; 
if (v_isShared_4873_ == 0)
{
v___x_4875_ = v___x_4872_;
goto v_reusejp_4874_;
}
else
{
lean_object* v_reuseFailAlloc_4876_; 
v_reuseFailAlloc_4876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4876_, 0, v_a_4870_);
v___x_4875_ = v_reuseFailAlloc_4876_;
goto v_reusejp_4874_;
}
v_reusejp_4874_:
{
return v___x_4875_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___lam__0___boxed(lean_object* v_mvarId_4878_, lean_object* v___x_4879_, lean_object* v_failIfUnchanged_4880_, lean_object* v___y_4881_, lean_object* v___y_4882_, lean_object* v___y_4883_, lean_object* v___y_4884_, lean_object* v___y_4885_){
_start:
{
uint8_t v_failIfUnchanged_boxed_4886_; lean_object* v_res_4887_; 
v_failIfUnchanged_boxed_4886_ = lean_unbox(v_failIfUnchanged_4880_);
v_res_4887_ = l_Lean_MVarId_letToHave___lam__0(v_mvarId_4878_, v___x_4879_, v_failIfUnchanged_boxed_4886_, v___y_4881_, v___y_4882_, v___y_4883_, v___y_4884_);
lean_dec(v___y_4884_);
lean_dec_ref(v___y_4883_);
lean_dec(v___y_4882_);
lean_dec_ref(v___y_4881_);
return v_res_4887_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave(lean_object* v_mvarId_4891_, uint8_t v_failIfUnchanged_4892_, lean_object* v_a_4893_, lean_object* v_a_4894_, lean_object* v_a_4895_, lean_object* v_a_4896_){
_start:
{
lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v___f_4900_; lean_object* v___x_4901_; 
v___x_4898_ = ((lean_object*)(l_Lean_MVarId_letToHave___closed__1));
v___x_4899_ = lean_box(v_failIfUnchanged_4892_);
lean_inc(v_mvarId_4891_);
v___f_4900_ = lean_alloc_closure((void*)(l_Lean_MVarId_letToHave___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4900_, 0, v_mvarId_4891_);
lean_closure_set(v___f_4900_, 1, v___x_4898_);
lean_closure_set(v___f_4900_, 2, v___x_4899_);
v___x_4901_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4891_, v___f_4900_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
return v___x_4901_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___boxed(lean_object* v_mvarId_4902_, lean_object* v_failIfUnchanged_4903_, lean_object* v_a_4904_, lean_object* v_a_4905_, lean_object* v_a_4906_, lean_object* v_a_4907_, lean_object* v_a_4908_){
_start:
{
uint8_t v_failIfUnchanged_boxed_4909_; lean_object* v_res_4910_; 
v_failIfUnchanged_boxed_4909_ = lean_unbox(v_failIfUnchanged_4903_);
v_res_4910_ = l_Lean_MVarId_letToHave(v_mvarId_4902_, v_failIfUnchanged_boxed_4909_, v_a_4904_, v_a_4905_, v_a_4906_, v_a_4907_);
lean_dec(v_a_4907_);
lean_dec_ref(v_a_4906_);
lean_dec(v_a_4905_);
lean_dec_ref(v_a_4904_);
return v_res_4910_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___lam__0(lean_object* v_mvarId_4911_, lean_object* v___x_4912_, lean_object* v_fvarId_4913_, uint8_t v_failIfUnchanged_4914_, lean_object* v___y_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_, lean_object* v___y_4918_){
_start:
{
lean_object* v___x_4920_; 
lean_inc(v___x_4912_);
lean_inc(v_mvarId_4911_);
v___x_4920_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_4911_, v___x_4912_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_);
if (lean_obj_tag(v___x_4920_) == 0)
{
lean_object* v___x_4921_; 
lean_dec_ref_known(v___x_4920_, 1);
lean_inc(v_fvarId_4913_);
v___x_4921_ = l_Lean_FVarId_getType___redArg(v_fvarId_4913_, v___y_4915_, v___y_4917_, v___y_4918_);
if (lean_obj_tag(v___x_4921_) == 0)
{
lean_object* v_a_4922_; lean_object* v___x_4923_; 
v_a_4922_ = lean_ctor_get(v___x_4921_, 0);
lean_inc_n(v_a_4922_, 2);
lean_dec_ref_known(v___x_4921_, 1);
v___x_4923_ = l_Lean_Meta_letToHave(v_a_4922_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_);
if (lean_obj_tag(v___x_4923_) == 0)
{
if (v_failIfUnchanged_4914_ == 0)
{
lean_object* v_a_4924_; lean_object* v___x_4925_; 
lean_dec(v_a_4922_);
lean_dec(v___x_4912_);
v_a_4924_ = lean_ctor_get(v___x_4923_, 0);
lean_inc(v_a_4924_);
lean_dec_ref_known(v___x_4923_, 1);
v___x_4925_ = l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_4911_, v_fvarId_4913_, v_a_4924_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_);
return v___x_4925_;
}
else
{
lean_object* v_a_4926_; uint8_t v___x_4927_; 
v_a_4926_ = lean_ctor_get(v___x_4923_, 0);
lean_inc(v_a_4926_);
lean_dec_ref_known(v___x_4923_, 1);
v___x_4927_ = lean_expr_eqv(v_a_4922_, v_a_4926_);
lean_dec(v_a_4922_);
if (v___x_4927_ == 0)
{
lean_object* v___x_4928_; 
lean_dec(v___x_4912_);
v___x_4928_ = l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_4911_, v_fvarId_4913_, v_a_4926_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_);
return v___x_4928_;
}
else
{
lean_object* v___x_4929_; 
lean_inc(v_mvarId_4911_);
v___x_4929_ = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4912_, v_mvarId_4911_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_);
if (lean_obj_tag(v___x_4929_) == 0)
{
lean_object* v___x_4930_; 
lean_dec_ref_known(v___x_4929_, 1);
v___x_4930_ = l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_4911_, v_fvarId_4913_, v_a_4926_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_);
return v___x_4930_;
}
else
{
lean_object* v_a_4931_; lean_object* v___x_4933_; uint8_t v_isShared_4934_; uint8_t v_isSharedCheck_4938_; 
lean_dec(v_a_4926_);
lean_dec(v_fvarId_4913_);
lean_dec(v_mvarId_4911_);
v_a_4931_ = lean_ctor_get(v___x_4929_, 0);
v_isSharedCheck_4938_ = !lean_is_exclusive(v___x_4929_);
if (v_isSharedCheck_4938_ == 0)
{
v___x_4933_ = v___x_4929_;
v_isShared_4934_ = v_isSharedCheck_4938_;
goto v_resetjp_4932_;
}
else
{
lean_inc(v_a_4931_);
lean_dec(v___x_4929_);
v___x_4933_ = lean_box(0);
v_isShared_4934_ = v_isSharedCheck_4938_;
goto v_resetjp_4932_;
}
v_resetjp_4932_:
{
lean_object* v___x_4936_; 
if (v_isShared_4934_ == 0)
{
v___x_4936_ = v___x_4933_;
goto v_reusejp_4935_;
}
else
{
lean_object* v_reuseFailAlloc_4937_; 
v_reuseFailAlloc_4937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4937_, 0, v_a_4931_);
v___x_4936_ = v_reuseFailAlloc_4937_;
goto v_reusejp_4935_;
}
v_reusejp_4935_:
{
return v___x_4936_;
}
}
}
}
}
}
else
{
lean_object* v_a_4939_; lean_object* v___x_4941_; uint8_t v_isShared_4942_; uint8_t v_isSharedCheck_4946_; 
lean_dec(v_a_4922_);
lean_dec(v_fvarId_4913_);
lean_dec(v___x_4912_);
lean_dec(v_mvarId_4911_);
v_a_4939_ = lean_ctor_get(v___x_4923_, 0);
v_isSharedCheck_4946_ = !lean_is_exclusive(v___x_4923_);
if (v_isSharedCheck_4946_ == 0)
{
v___x_4941_ = v___x_4923_;
v_isShared_4942_ = v_isSharedCheck_4946_;
goto v_resetjp_4940_;
}
else
{
lean_inc(v_a_4939_);
lean_dec(v___x_4923_);
v___x_4941_ = lean_box(0);
v_isShared_4942_ = v_isSharedCheck_4946_;
goto v_resetjp_4940_;
}
v_resetjp_4940_:
{
lean_object* v___x_4944_; 
if (v_isShared_4942_ == 0)
{
v___x_4944_ = v___x_4941_;
goto v_reusejp_4943_;
}
else
{
lean_object* v_reuseFailAlloc_4945_; 
v_reuseFailAlloc_4945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4945_, 0, v_a_4939_);
v___x_4944_ = v_reuseFailAlloc_4945_;
goto v_reusejp_4943_;
}
v_reusejp_4943_:
{
return v___x_4944_;
}
}
}
}
else
{
lean_object* v_a_4947_; lean_object* v___x_4949_; uint8_t v_isShared_4950_; uint8_t v_isSharedCheck_4954_; 
lean_dec(v_fvarId_4913_);
lean_dec(v___x_4912_);
lean_dec(v_mvarId_4911_);
v_a_4947_ = lean_ctor_get(v___x_4921_, 0);
v_isSharedCheck_4954_ = !lean_is_exclusive(v___x_4921_);
if (v_isSharedCheck_4954_ == 0)
{
v___x_4949_ = v___x_4921_;
v_isShared_4950_ = v_isSharedCheck_4954_;
goto v_resetjp_4948_;
}
else
{
lean_inc(v_a_4947_);
lean_dec(v___x_4921_);
v___x_4949_ = lean_box(0);
v_isShared_4950_ = v_isSharedCheck_4954_;
goto v_resetjp_4948_;
}
v_resetjp_4948_:
{
lean_object* v___x_4952_; 
if (v_isShared_4950_ == 0)
{
v___x_4952_ = v___x_4949_;
goto v_reusejp_4951_;
}
else
{
lean_object* v_reuseFailAlloc_4953_; 
v_reuseFailAlloc_4953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4953_, 0, v_a_4947_);
v___x_4952_ = v_reuseFailAlloc_4953_;
goto v_reusejp_4951_;
}
v_reusejp_4951_:
{
return v___x_4952_;
}
}
}
}
else
{
lean_object* v_a_4955_; lean_object* v___x_4957_; uint8_t v_isShared_4958_; uint8_t v_isSharedCheck_4962_; 
lean_dec(v_fvarId_4913_);
lean_dec(v___x_4912_);
lean_dec(v_mvarId_4911_);
v_a_4955_ = lean_ctor_get(v___x_4920_, 0);
v_isSharedCheck_4962_ = !lean_is_exclusive(v___x_4920_);
if (v_isSharedCheck_4962_ == 0)
{
v___x_4957_ = v___x_4920_;
v_isShared_4958_ = v_isSharedCheck_4962_;
goto v_resetjp_4956_;
}
else
{
lean_inc(v_a_4955_);
lean_dec(v___x_4920_);
v___x_4957_ = lean_box(0);
v_isShared_4958_ = v_isSharedCheck_4962_;
goto v_resetjp_4956_;
}
v_resetjp_4956_:
{
lean_object* v___x_4960_; 
if (v_isShared_4958_ == 0)
{
v___x_4960_ = v___x_4957_;
goto v_reusejp_4959_;
}
else
{
lean_object* v_reuseFailAlloc_4961_; 
v_reuseFailAlloc_4961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4961_, 0, v_a_4955_);
v___x_4960_ = v_reuseFailAlloc_4961_;
goto v_reusejp_4959_;
}
v_reusejp_4959_:
{
return v___x_4960_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___lam__0___boxed(lean_object* v_mvarId_4963_, lean_object* v___x_4964_, lean_object* v_fvarId_4965_, lean_object* v_failIfUnchanged_4966_, lean_object* v___y_4967_, lean_object* v___y_4968_, lean_object* v___y_4969_, lean_object* v___y_4970_, lean_object* v___y_4971_){
_start:
{
uint8_t v_failIfUnchanged_boxed_4972_; lean_object* v_res_4973_; 
v_failIfUnchanged_boxed_4972_ = lean_unbox(v_failIfUnchanged_4966_);
v_res_4973_ = l_Lean_MVarId_letToHaveLocalDecl___lam__0(v_mvarId_4963_, v___x_4964_, v_fvarId_4965_, v_failIfUnchanged_boxed_4972_, v___y_4967_, v___y_4968_, v___y_4969_, v___y_4970_);
lean_dec(v___y_4970_);
lean_dec_ref(v___y_4969_);
lean_dec(v___y_4968_);
lean_dec_ref(v___y_4967_);
return v_res_4973_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl(lean_object* v_mvarId_4974_, lean_object* v_fvarId_4975_, uint8_t v_failIfUnchanged_4976_, lean_object* v_a_4977_, lean_object* v_a_4978_, lean_object* v_a_4979_, lean_object* v_a_4980_){
_start:
{
lean_object* v___x_4982_; lean_object* v___x_4983_; lean_object* v___f_4984_; lean_object* v___x_4985_; 
v___x_4982_ = ((lean_object*)(l_Lean_MVarId_letToHave___closed__1));
v___x_4983_ = lean_box(v_failIfUnchanged_4976_);
lean_inc(v_mvarId_4974_);
v___f_4984_ = lean_alloc_closure((void*)(l_Lean_MVarId_letToHaveLocalDecl___lam__0___boxed), 9, 4);
lean_closure_set(v___f_4984_, 0, v_mvarId_4974_);
lean_closure_set(v___f_4984_, 1, v___x_4982_);
lean_closure_set(v___f_4984_, 2, v_fvarId_4975_);
lean_closure_set(v___f_4984_, 3, v___x_4983_);
v___x_4985_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4974_, v___f_4984_, v_a_4977_, v_a_4978_, v_a_4979_, v_a_4980_);
return v___x_4985_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___boxed(lean_object* v_mvarId_4986_, lean_object* v_fvarId_4987_, lean_object* v_failIfUnchanged_4988_, lean_object* v_a_4989_, lean_object* v_a_4990_, lean_object* v_a_4991_, lean_object* v_a_4992_, lean_object* v_a_4993_){
_start:
{
uint8_t v_failIfUnchanged_boxed_4994_; lean_object* v_res_4995_; 
v_failIfUnchanged_boxed_4994_ = lean_unbox(v_failIfUnchanged_4988_);
v_res_4995_ = l_Lean_MVarId_letToHaveLocalDecl(v_mvarId_4986_, v_fvarId_4987_, v_failIfUnchanged_boxed_4994_, v_a_4989_, v_a_4990_, v_a_4991_, v_a_4992_);
lean_dec(v_a_4992_);
lean_dec_ref(v_a_4991_);
lean_dec(v_a_4990_);
lean_dec_ref(v_a_4989_);
return v_res_4995_;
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
