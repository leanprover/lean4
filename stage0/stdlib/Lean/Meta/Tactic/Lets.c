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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
uint8_t l_Lean_LocalContext_contains(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_isLet___boxed(lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateForallWithParamInfos(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_isType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLet(lean_object*);
uint8_t l_Lean_Expr_isMData(lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_left(size_t, size_t);
uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_withReverted___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceLocalDeclDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_hasNextName___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_hasNextName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__1_value)}};
static const lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_nextName_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_nextName_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_extractable___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractable___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_extractable(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractable___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_isExtractableLet___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_isExtractableLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_addDecl___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_addDecl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_ExtractLets_flushDecls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0_value),((lean_object*)&l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0_value)}};
static const lean_object* l_Lean_Meta_ExtractLets_flushDecls___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_flushDecls___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_flushDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_ensureIsLet___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_ensureIsLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_withDeclInContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_withDeclInContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_initializeValueMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_initializeValueMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_ExtractLets_containsLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_isLet___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ExtractLets_containsLet___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_containsLet___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_containsLet(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_containsLet___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extractCore___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__3 = (const lean_object*)&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__3_value;
static const lean_string_object l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Meta.ExtractLets.extractCore"};
static const lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__2 = (const lean_object*)&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__2_value;
static const lean_string_object l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Meta.Tactic.Lets"};
static const lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__1_value;
static lean_once_cell_t l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extractCore___lam__3(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extractCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extractCore___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extractTopLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractTopLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extract___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_extractLets___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_extractLets___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_liftLets___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_liftLets___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_liftLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_liftLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "made no progress"};
static const lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLets___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLets___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_extractLets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extract_lets"};
static const lean_object* l_Lean_MVarId_extractLets___closed__0 = (const lean_object*)&l_Lean_MVarId_extractLets___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_extractLets___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_extractLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(104, 33, 143, 120, 246, 234, 114, 64)}};
static const lean_object* l_Lean_MVarId_extractLets___closed__1 = (const lean_object*)&l_Lean_MVarId_extractLets___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__2___boxed(lean_object**);
static const lean_string_object l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unexpected auxiliary target"};
static const lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__0 = (const lean_object*)&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__0_value)}};
static const lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__1 = (const lean_object*)&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__1_value;
static const lean_ctor_object l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__1_value)}};
static const lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2 = (const lean_object*)&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__2_value)}};
static const lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3 = (const lean_object*)&l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLets___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_liftLets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "lift_lets"};
static const lean_object* l_Lean_MVarId_liftLets___closed__0 = (const lean_object*)&l_Lean_MVarId_liftLets___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_liftLets___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_liftLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 227, 82, 255, 128, 171, 101)}};
static const lean_object* l_Lean_MVarId_liftLets___closed__1 = (const lean_object*)&l_Lean_MVarId_liftLets___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLetsLocalDecl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLetsLocalDecl___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLetsLocalDecl___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLetsLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_letToHave___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_letToHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "let_to_have"};
static const lean_object* l_Lean_MVarId_letToHave___closed__0 = (const lean_object*)&l_Lean_MVarId_letToHave___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_letToHave___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_letToHave___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 121, 21, 93, 142, 174, 18, 85)}};
static const lean_object* l_Lean_MVarId_letToHave___closed__1 = (const lean_object*)&l_Lean_MVarId_letToHave___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_letToHave(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_letToHaveLocalDecl___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_letToHaveLocalDecl(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_hasNextName___redArg(lean_object* v_a_15_, lean_object* v_a_16_){
_start:
{
lean_object* v___x_18_; uint8_t v_onlyGivenNames_19_; 
v___x_18_ = lean_st_ref_get(v_a_16_);
v_onlyGivenNames_19_ = lean_ctor_get_uint8(v_a_15_, 8);
if (v_onlyGivenNames_19_ == 0)
{
uint8_t v___x_20_; uint8_t v_tag_21_; lean_object* v___x_22_; 
lean_dec(v___x_18_);
v___x_20_ = 1;
v_tag_21_ = 0;
v___x_22_ = lean_box(v___x_20_);
struct lean_results_1 _res = {v___x_22_, v_tag_21_};
return _res;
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
uint8_t v_tag_25_; lean_object* v___x_26_; 
v_tag_25_ = 0;
v___x_26_ = lean_box(v_onlyGivenNames_19_);
struct lean_results_1 _res = {v___x_26_, v_tag_25_};
return _res;
}
else
{
uint8_t v___x_27_; uint8_t v_tag_28_; lean_object* v___x_29_; 
v___x_27_ = 0;
v_tag_28_ = 0;
v___x_29_ = lean_box(v___x_27_);
struct lean_results_1 _res = {v___x_29_, v_tag_28_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName___redArg___boxed(lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_hasNextName___redArg(v_a_30_, v_a_31_);
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
lean_dec(v_a_31_);
lean_dec_ref(v_a_30_);
return v_res_33_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_hasNextName(lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_){
_start:
{
return l_Lean_Meta_ExtractLets_hasNextName___redArg(v_a_34_, v_a_36_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_hasNextName___boxed(lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v_res_52_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_hasNextName(v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v_res_52_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_52_, 0, _res.v0);
}
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec(v_a_46_);
lean_dec(v_a_45_);
lean_dec_ref(v_a_44_);
return v_res_52_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_nextName_x3f___redArg(lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v___x_61_; lean_object* v_givenNames_62_; 
v___x_61_ = lean_st_ref_get(v_a_59_);
v_givenNames_62_ = lean_ctor_get(v___x_61_, 0);
lean_inc(v_givenNames_62_);
if (!lean_is_scalar(v_givenNames_62_))
{
lean_object* v_decls_68_; lean_object* v_valueMap_69_; lean_object* v___x_71_; uint8_t v_isShared_72_; uint8_t v_isSharedCheck_81_; 
v_decls_68_ = lean_ctor_get(v___x_61_, 1);
v_valueMap_69_ = lean_ctor_get(v___x_61_, 2);
v_isSharedCheck_81_ = !lean_is_exclusive(v___x_61_);
if (v_isSharedCheck_81_ == 0)
{
lean_object* v_unused_82_; 
v_unused_82_ = lean_ctor_get(v___x_61_, 0);
lean_dec(v_unused_82_);
v___x_71_ = v___x_61_;
v_isShared_72_ = v_isSharedCheck_81_;
goto v_resetjp_70_;
}
else
{
lean_inc(v_valueMap_69_);
lean_inc(v_decls_68_);
lean_dec(v___x_61_);
v___x_71_ = lean_box(0);
v_isShared_72_ = v_isSharedCheck_81_;
goto v_resetjp_70_;
}
v_resetjp_70_:
{
lean_object* v_head_73_; lean_object* v_tail_74_; lean_object* v___x_76_; 
v_head_73_ = lean_ctor_get(v_givenNames_62_, 0);
lean_inc(v_head_73_);
v_tail_74_ = lean_ctor_get(v_givenNames_62_, 1);
lean_inc(v_tail_74_);
lean_dec_ref_known(v_givenNames_62_, 2);
if (v_isShared_72_ == 0)
{
lean_ctor_set(v___x_71_, 0, v_tail_74_);
v___x_76_ = v___x_71_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v_tail_74_);
lean_ctor_set(v_reuseFailAlloc_80_, 1, v_decls_68_);
lean_ctor_set(v_reuseFailAlloc_80_, 2, v_valueMap_69_);
v___x_76_ = v_reuseFailAlloc_80_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v_tag_79_; 
v___x_77_ = lean_st_ref_swap(v_a_59_, v___x_76_);
lean_dec(v___x_77_);
v___x_78_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_78_, 0, v_head_73_);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_79_};
return _res;
}
}
}
else
{
uint8_t v_onlyGivenNames_63_; 
lean_dec(v___x_61_);
v_onlyGivenNames_63_ = lean_ctor_get_uint8(v_a_58_, 8);
if (v_onlyGivenNames_63_ == 0)
{
lean_object* v___x_64_; uint8_t v_tag_65_; 
v___x_64_ = ((lean_object*)(l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__2));
v_tag_65_ = 0;
struct lean_results_1 _res = {v___x_64_, v_tag_65_};
return _res;
}
else
{
lean_object* v___x_66_; uint8_t v_tag_67_; 
v___x_66_ = lean_box(0);
v_tag_67_ = 0;
struct lean_results_1 _res = {v___x_66_, v_tag_67_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___redArg___boxed(lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_nextName_x3f___redArg(v_a_83_, v_a_84_);
v_res_86_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_86_, 0, _res.v0);
}
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
return v_res_86_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_nextName_x3f(lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_){
_start:
{
return l_Lean_Meta_ExtractLets_nextName_x3f___redArg(v_a_87_, v_a_89_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextName_x3f___boxed(lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_){
_start:
{
lean_object* v_res_105_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_nextName_x3f(v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_);
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
lean_dec(v_a_103_);
lean_dec_ref(v_a_102_);
lean_dec(v_a_101_);
lean_dec_ref(v_a_100_);
lean_dec(v_a_99_);
lean_dec(v_a_98_);
lean_dec_ref(v_a_97_);
return v_res_105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(lean_object* v_binderName_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_){
_start:
{
lean_object* v___y_115_; uint8_t v___y_116_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_nextName_x3f___redArg(v_a_110_, v_a_111_);
v___y_115_ = _res.v0;
v___y_116_ = _res.v1;
}
if (lean_obj_tag(v___y_115_) == 1)
{
lean_object* v_val_117_; lean_object* v___x_118_; uint8_t v___x_119_; 
v_val_117_ = lean_ctor_get(v___y_115_, 0);
v___x_118_ = ((lean_object*)(l_Lean_Meta_ExtractLets_nextName_x3f___redArg___closed__1));
v___x_119_ = lean_name_eq(v_val_117_, v___x_118_);
if (v___x_119_ == 0)
{
lean_dec(v_binderName_109_);
struct lean_results_1 _res = {v___y_115_, v___y_116_};
return _res;
}
else
{
uint8_t v___x_120_; 
v___x_120_ = l_Lean_Name_isAnonymous(v_binderName_109_);
if (v___x_120_ == 0)
{
uint8_t v_preserveBinderNames_121_; 
v_preserveBinderNames_121_ = lean_ctor_get_uint8(v_a_110_, 9);
if (v_preserveBinderNames_121_ == 0)
{
uint8_t v___x_122_; 
v___x_122_ = l_Lean_Name_hasMacroScopes(v_val_117_);
if (v___x_122_ == 0)
{
lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_133_; 
v_isSharedCheck_133_ = !lean_is_exclusive(v___y_115_);
if (v_isSharedCheck_133_ == 0)
{
lean_object* v_unused_134_; 
v_unused_134_ = lean_ctor_get(v___y_115_, 0);
lean_dec(v_unused_134_);
v___x_124_ = v___y_115_;
v_isShared_125_ = v_isSharedCheck_133_;
goto v_resetjp_123_;
}
else
{
lean_dec(v___y_115_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_133_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
lean_object* v___y_126_; uint8_t v___y_127_; 
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v_binderName_109_, v_a_112_, v_a_113_);
v___y_126_ = _res.v0;
v___y_127_ = _res.v1;
}
if (v___y_127_ == 0)
{
lean_object* v___x_129_; 
if (v_isShared_125_ == 0)
{
lean_ctor_set(v___x_124_, 0, v___y_126_);
v___x_129_ = v___x_124_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___y_126_);
v___x_129_ = v_reuseFailAlloc_131_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
uint8_t v_tag_130_; 
v_tag_130_ = 0;
struct lean_results_1 _res = {v___x_129_, v_tag_130_};
return _res;
}
}
else
{
uint8_t v_tag_132_; 
lean_del_object(v___x_124_);
v_tag_132_ = 1;
struct lean_results_1 _res = {v___y_126_, v_tag_132_};
return _res;
}
}
}
else
{
lean_dec(v_binderName_109_);
struct lean_results_1 _res = {v___y_115_, v___y_116_};
return _res;
}
}
else
{
lean_dec(v_binderName_109_);
struct lean_results_1 _res = {v___y_115_, v___y_116_};
return _res;
}
}
else
{
lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_146_; 
lean_dec(v_binderName_109_);
v_isSharedCheck_146_ = !lean_is_exclusive(v___y_115_);
if (v_isSharedCheck_146_ == 0)
{
lean_object* v_unused_147_; 
v_unused_147_ = lean_ctor_get(v___y_115_, 0);
lean_dec(v_unused_147_);
v___x_136_ = v___y_115_;
v_isShared_137_ = v_isSharedCheck_146_;
goto v_resetjp_135_;
}
else
{
lean_dec(v___y_115_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_146_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v___x_138_; lean_object* v___y_139_; uint8_t v___y_140_; 
v___x_138_ = ((lean_object*)(l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_138_, v_a_112_, v_a_113_);
v___y_139_ = _res.v0;
v___y_140_ = _res.v1;
}
if (v___y_140_ == 0)
{
lean_object* v___x_142_; 
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 0, v___y_139_);
v___x_142_ = v___x_136_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v___y_139_);
v___x_142_ = v_reuseFailAlloc_144_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
uint8_t v_tag_143_; 
v_tag_143_ = 0;
struct lean_results_1 _res = {v___x_142_, v_tag_143_};
return _res;
}
}
else
{
uint8_t v_tag_145_; 
lean_del_object(v___x_136_);
v_tag_145_ = 1;
struct lean_results_1 _res = {v___y_139_, v_tag_145_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_148_; uint8_t v_tag_149_; 
lean_dec(v___y_115_);
lean_dec(v_binderName_109_);
v___x_148_ = lean_box(0);
v_tag_149_ = 0;
struct lean_results_1 _res = {v___x_148_, v_tag_149_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg___boxed(lean_object* v_binderName_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_){
_start:
{
lean_object* v_res_156_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(v_binderName_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_);
v_res_156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_156_, 0, _res.v0);
}
lean_dec(v_a_154_);
lean_dec_ref(v_a_153_);
lean_dec(v_a_152_);
lean_dec_ref(v_a_151_);
return v_res_156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f(lean_object* v_binderName_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_){
_start:
{
return l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(v_binderName_157_, v_a_158_, v_a_160_, v_a_163_, v_a_164_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___boxed(lean_object* v_binderName_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_){
_start:
{
lean_object* v_res_177_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f(v_binderName_168_, v_a_169_, v_a_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_);
v_res_177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_177_, 0, _res.v0);
}
lean_dec(v_a_175_);
lean_dec_ref(v_a_174_);
lean_dec(v_a_173_);
lean_dec_ref(v_a_172_);
lean_dec(v_a_171_);
lean_dec(v_a_170_);
lean_dec_ref(v_a_169_);
return v_res_177_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(lean_object* v_a_178_, lean_object* v_x_179_){
_start:
{
if (!lean_is_scalar(v_x_179_))
{
lean_object* v_head_181_; lean_object* v_tail_182_; uint8_t v___x_183_; 
v_head_181_ = lean_ctor_get(v_x_179_, 0);
v_tail_182_ = lean_ctor_get(v_x_179_, 1);
v___x_183_ = lean_expr_eqv(v_a_178_, v_head_181_);
if (v___x_183_ == 0)
{
v_x_179_ = v_tail_182_;
goto _start;
}
else
{
return v___x_183_;
}
}
else
{
uint8_t v___x_180_; 
v___x_180_ = 0;
return v___x_180_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0___boxed(lean_object* v_a_185_, lean_object* v_x_186_){
_start:
{
uint8_t v_res_187_; lean_object* v_r_188_; 
v_res_187_ = l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(v_a_185_, v_x_186_);
lean_dec(v_x_186_);
lean_dec_ref(v_a_185_);
v_r_188_ = lean_box(v_res_187_);
return v_r_188_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_extractable___lam__0(lean_object* v_fvars_189_, lean_object* v_e_190_){
_start:
{
uint8_t v___x_191_; 
v___x_191_ = l_Lean_Expr_hasFVar(v_e_190_);
if (v___x_191_ == 0)
{
uint8_t v___x_192_; 
v___x_192_ = 2;
return v___x_192_;
}
else
{
if (lean_ptr_tag(v_e_190_) == 1)
{
uint8_t v___x_193_; 
v___x_193_ = l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(v_e_190_, v_fvars_189_);
if (v___x_193_ == 0)
{
uint8_t v___x_194_; 
v___x_194_ = 1;
return v___x_194_;
}
else
{
uint8_t v___x_195_; 
v___x_195_ = 0;
return v___x_195_;
}
}
else
{
uint8_t v___x_196_; 
v___x_196_ = 1;
return v___x_196_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractable___lam__0___boxed(lean_object* v_fvars_197_, lean_object* v_e_198_){
_start:
{
uint8_t v_res_199_; lean_object* v_r_200_; 
v_res_199_ = l_Lean_Meta_ExtractLets_extractable___lam__0(v_fvars_197_, v_e_198_);
lean_dec_ref(v_e_198_);
lean_dec(v_fvars_197_);
v_r_200_ = lean_box(v_res_199_);
return v_r_200_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(lean_object* v_fvars_201_, lean_object* v_e_202_){
_start:
{
uint8_t v___x_203_; lean_object* v_d_205_; lean_object* v_b_206_; 
v___x_203_ = l_Lean_Expr_hasFVar(v_e_202_);
if (v___x_203_ == 0)
{
return v___x_203_;
}
else
{
switch(lean_ptr_tag(v_e_202_))
{
case 7:
{
lean_object* v_binderType_209_; lean_object* v_body_210_; 
v_binderType_209_ = lean_ctor_get(v_e_202_, 1);
v_body_210_ = lean_ctor_get(v_e_202_, 2);
v_d_205_ = v_binderType_209_;
v_b_206_ = v_body_210_;
goto v___jp_204_;
}
case 6:
{
lean_object* v_binderType_211_; lean_object* v_body_212_; 
v_binderType_211_ = lean_ctor_get(v_e_202_, 1);
v_body_212_ = lean_ctor_get(v_e_202_, 2);
v_d_205_ = v_binderType_211_;
v_b_206_ = v_body_212_;
goto v___jp_204_;
}
case 10:
{
lean_object* v_expr_213_; 
v_expr_213_ = lean_ctor_get(v_e_202_, 1);
v_e_202_ = v_expr_213_;
goto _start;
}
case 11:
{
lean_object* v_struct_215_; 
v_struct_215_ = lean_ctor_get(v_e_202_, 2);
v_e_202_ = v_struct_215_;
goto _start;
}
case 8:
{
lean_object* v_type_217_; lean_object* v_value_218_; lean_object* v_body_219_; uint8_t v___x_220_; 
v_type_217_ = lean_ctor_get(v_e_202_, 1);
v_value_218_ = lean_ctor_get(v_e_202_, 2);
v_body_219_ = lean_ctor_get(v_e_202_, 3);
v___x_220_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_201_, v_type_217_);
if (v___x_220_ == 0)
{
uint8_t v___x_221_; 
v___x_221_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_201_, v_value_218_);
if (v___x_221_ == 0)
{
v_e_202_ = v_body_219_;
goto _start;
}
else
{
return v___x_203_;
}
}
else
{
return v___x_203_;
}
}
case 5:
{
lean_object* v_fn_223_; lean_object* v_arg_224_; uint8_t v___x_225_; 
v_fn_223_ = lean_ctor_get(v_e_202_, 0);
v_arg_224_ = lean_ctor_get(v_e_202_, 1);
v___x_225_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_201_, v_fn_223_);
if (v___x_225_ == 0)
{
v_e_202_ = v_arg_224_;
goto _start;
}
else
{
return v___x_203_;
}
}
default: 
{
if (lean_ptr_tag(v_e_202_) == 1)
{
uint8_t v___x_227_; 
v___x_227_ = l_List_elem___at___00Lean_Meta_ExtractLets_extractable_spec__0(v_e_202_, v_fvars_201_);
return v___x_227_;
}
else
{
uint8_t v___x_228_; 
v___x_228_ = 0;
return v___x_228_;
}
}
}
}
v___jp_204_:
{
uint8_t v___x_207_; 
v___x_207_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_201_, v_d_205_);
if (v___x_207_ == 0)
{
v_e_202_ = v_b_206_;
goto _start;
}
else
{
return v___x_203_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1___boxed(lean_object* v_fvars_229_, lean_object* v_e_230_){
_start:
{
uint8_t v_res_231_; lean_object* v_r_232_; 
v_res_231_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_229_, v_e_230_);
lean_dec_ref(v_e_230_);
lean_dec(v_fvars_229_);
v_r_232_ = lean_box(v_res_231_);
return v_r_232_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_extractable(lean_object* v_fvars_233_, lean_object* v_e_234_){
_start:
{
uint8_t v___x_235_; 
v___x_235_ = l_Lean_Expr_hasFVar(v_e_234_);
if (v___x_235_ == 0)
{
uint8_t v___x_236_; 
lean_dec(v_fvars_233_);
v___x_236_ = 1;
return v___x_236_;
}
else
{
uint32_t v___x_237_; uint32_t v___x_238_; uint8_t v___x_239_; 
v___x_237_ = l_Lean_Expr_approxDepth(v_e_234_);
v___x_238_ = 6;
v___x_239_ = lean_uint32_dec_lt(v___x_237_, v___x_238_);
if (v___x_239_ == 0)
{
lean_object* v___f_240_; lean_object* v___x_241_; 
v___f_240_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractable___lam__0___boxed), 2, 1);
lean_closure_set(v___f_240_, 0, v_fvars_233_);
v___x_241_ = lean_find_ext_expr(v___f_240_, v_e_234_);
lean_dec_ref(v___f_240_);
if (!lean_is_scalar(v___x_241_))
{
lean_dec_ref_known(v___x_241_, 1);
return v___x_239_;
}
else
{
return v___x_235_;
}
}
else
{
uint8_t v___x_242_; 
v___x_242_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_extractable_spec__1(v_fvars_233_, v_e_234_);
lean_dec(v_fvars_233_);
if (v___x_242_ == 0)
{
return v___x_239_;
}
else
{
uint8_t v___x_243_; 
v___x_243_ = 0;
return v___x_243_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractable___boxed(lean_object* v_fvars_244_, lean_object* v_e_245_){
_start:
{
uint8_t v_res_246_; lean_object* v_r_247_; 
v_res_246_ = l_Lean_Meta_ExtractLets_extractable(v_fvars_244_, v_e_245_);
lean_dec_ref(v_e_245_);
v_r_247_ = lean_box(v_res_246_);
return v_r_247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_isExtractableLet___redArg(lean_object* v_fvars_248_, lean_object* v_n_249_, lean_object* v_t_250_, lean_object* v_v_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_){
_start:
{
lean_object* v___y_258_; lean_object* v___y_263_; uint8_t v___y_264_; uint8_t v___x_265_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_hasNextName___redArg(v_a_252_, v_a_253_);
v___y_263_ = _res.v0;
v___y_264_ = _res.v1;
}
v___x_265_ = lean_unbox(v___y_263_);
lean_dec(v___y_263_);
if (v___x_265_ == 0)
{
lean_dec(v_fvars_248_);
v___y_258_ = v_a_252_;
goto v___jp_257_;
}
else
{
uint8_t v___x_266_; 
lean_inc(v_fvars_248_);
v___x_266_ = l_Lean_Meta_ExtractLets_extractable(v_fvars_248_, v_t_250_);
if (v___x_266_ == 0)
{
lean_dec(v_fvars_248_);
v___y_258_ = v_a_252_;
goto v___jp_257_;
}
else
{
uint8_t v___x_267_; 
v___x_267_ = l_Lean_Meta_ExtractLets_extractable(v_fvars_248_, v_v_251_);
if (v___x_267_ == 0)
{
v___y_258_ = v_a_252_;
goto v___jp_257_;
}
else
{
lean_object* v___y_268_; uint8_t v___y_269_; 
lean_inc(v_n_249_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_nextNameForBinderName_x3f___redArg(v_n_249_, v_a_252_, v_a_253_, v_a_254_, v_a_255_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
if (lean_obj_tag(v___y_268_) == 1)
{
lean_object* v_val_270_; lean_object* v___x_271_; lean_object* v___x_272_; uint8_t v_tag_273_; 
lean_dec(v_n_249_);
v_val_270_ = lean_ctor_get(v___y_268_, 0);
lean_inc(v_val_270_);
lean_dec_ref_known(v___y_268_, 1);
v___x_271_ = lean_box(v___x_266_);
v___x_272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_272_, 0, v___x_271_);
lean_ctor_set(v___x_272_, 1, v_val_270_);
v_tag_273_ = 0;
struct lean_results_1 _res = {v___x_272_, v_tag_273_};
return _res;
}
else
{
lean_dec(v___y_268_);
v___y_258_ = v_a_252_;
goto v___jp_257_;
}
}
else
{
uint8_t v_tag_274_; 
lean_dec(v_n_249_);
v_tag_274_ = 1;
struct lean_results_1 _res = {v___y_268_, v_tag_274_};
return _res;
}
}
}
}
v___jp_257_:
{
uint8_t v_lift_259_; lean_object* v___x_260_; lean_object* v___x_261_; uint8_t v_tag_262_; 
v_lift_259_ = lean_ctor_get_uint8(v___y_258_, 10);
v___x_260_ = lean_box(v_lift_259_);
v___x_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_261_, 0, v___x_260_);
lean_ctor_set(v___x_261_, 1, v_n_249_);
v_tag_262_ = 0;
struct lean_results_1 _res = {v___x_261_, v_tag_262_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___redArg___boxed(lean_object* v_fvars_275_, lean_object* v_n_276_, lean_object* v_t_277_, lean_object* v_v_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_){
_start:
{
lean_object* v_res_284_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_isExtractableLet___redArg(v_fvars_275_, v_n_276_, v_t_277_, v_v_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_);
v_res_284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_284_, 0, _res.v0);
}
lean_dec(v_a_282_);
lean_dec_ref(v_a_281_);
lean_dec(v_a_280_);
lean_dec_ref(v_a_279_);
lean_dec_ref(v_v_278_);
lean_dec_ref(v_t_277_);
return v_res_284_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_isExtractableLet(lean_object* v_fvars_285_, lean_object* v_n_286_, lean_object* v_t_287_, lean_object* v_v_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_){
_start:
{
return l_Lean_Meta_ExtractLets_isExtractableLet___redArg(v_fvars_285_, v_n_286_, v_t_287_, v_v_288_, v_a_289_, v_a_291_, v_a_294_, v_a_295_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_isExtractableLet___boxed(lean_object* v_fvars_299_, lean_object* v_n_300_, lean_object* v_t_301_, lean_object* v_v_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_){
_start:
{
lean_object* v_res_311_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_isExtractableLet(v_fvars_299_, v_n_300_, v_t_301_, v_v_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_);
v_res_311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_311_, 0, _res.v0);
}
lean_dec(v_a_309_);
lean_dec_ref(v_a_308_);
lean_dec(v_a_307_);
lean_dec_ref(v_a_306_);
lean_dec(v_a_305_);
lean_dec(v_a_304_);
lean_dec_ref(v_a_303_);
lean_dec_ref(v_v_302_);
lean_dec_ref(v_t_301_);
return v_res_311_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(lean_object* v_a_312_, lean_object* v_x_313_){
_start:
{
if (!lean_is_scalar(v_x_313_))
{
lean_object* v_key_315_; lean_object* v_tail_316_; uint8_t v___x_317_; 
v_key_315_ = lean_ctor_get(v_x_313_, 0);
v_tail_316_ = lean_ctor_get(v_x_313_, 2);
v___x_317_ = l_Lean_ExprStructEq_beq(v_key_315_, v_a_312_);
if (v___x_317_ == 0)
{
v_x_313_ = v_tail_316_;
goto _start;
}
else
{
return v___x_317_;
}
}
else
{
uint8_t v___x_314_; 
v___x_314_ = 0;
return v___x_314_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg___boxed(lean_object* v_a_319_, lean_object* v_x_320_){
_start:
{
uint8_t v_res_321_; lean_object* v_r_322_; 
v_res_321_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(v_a_319_, v_x_320_);
lean_dec(v_x_320_);
lean_dec_ref(v_a_319_);
v_r_322_ = lean_box(v_res_321_);
return v_r_322_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(lean_object* v_a_323_, lean_object* v_b_324_, lean_object* v_x_325_){
_start:
{
if (!lean_is_scalar(v_x_325_))
{
lean_object* v_key_326_; lean_object* v_value_327_; lean_object* v_tail_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_340_; 
v_key_326_ = lean_ctor_get(v_x_325_, 0);
v_value_327_ = lean_ctor_get(v_x_325_, 1);
v_tail_328_ = lean_ctor_get(v_x_325_, 2);
v_isSharedCheck_340_ = !lean_is_exclusive(v_x_325_);
if (v_isSharedCheck_340_ == 0)
{
v___x_330_ = v_x_325_;
v_isShared_331_ = v_isSharedCheck_340_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_tail_328_);
lean_inc(v_value_327_);
lean_inc(v_key_326_);
lean_dec(v_x_325_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_340_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
uint8_t v___x_332_; 
v___x_332_ = l_Lean_ExprStructEq_beq(v_key_326_, v_a_323_);
if (v___x_332_ == 0)
{
lean_object* v___x_333_; lean_object* v___x_335_; 
v___x_333_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(v_a_323_, v_b_324_, v_tail_328_);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 2, v___x_333_);
v___x_335_ = v___x_330_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_key_326_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v_value_327_);
lean_ctor_set(v_reuseFailAlloc_336_, 2, v___x_333_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
return v___x_335_;
}
}
else
{
lean_object* v___x_338_; 
lean_dec(v_value_327_);
lean_dec(v_key_326_);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 1, v_b_324_);
lean_ctor_set(v___x_330_, 0, v_a_323_);
v___x_338_ = v___x_330_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v_a_323_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_b_324_);
lean_ctor_set(v_reuseFailAlloc_339_, 2, v_tail_328_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
return v___x_338_;
}
}
}
}
else
{
lean_dec(v_b_324_);
lean_dec_ref(v_a_323_);
return v_x_325_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_341_, lean_object* v_x_342_){
_start:
{
if (!lean_is_scalar(v_x_342_))
{
lean_object* v_key_343_; lean_object* v_value_344_; lean_object* v_tail_345_; lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_368_; 
v_key_343_ = lean_ctor_get(v_x_342_, 0);
v_value_344_ = lean_ctor_get(v_x_342_, 1);
v_tail_345_ = lean_ctor_get(v_x_342_, 2);
v_isSharedCheck_368_ = !lean_is_exclusive(v_x_342_);
if (v_isSharedCheck_368_ == 0)
{
v___x_347_ = v_x_342_;
v_isShared_348_ = v_isSharedCheck_368_;
goto v_resetjp_346_;
}
else
{
lean_inc(v_tail_345_);
lean_inc(v_value_344_);
lean_inc(v_key_343_);
lean_dec(v_x_342_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_368_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
lean_object* v___x_349_; uint64_t v___x_350_; uint64_t v___x_351_; uint64_t v___x_352_; uint64_t v_fold_353_; uint64_t v___x_354_; uint64_t v___x_355_; uint64_t v___x_356_; size_t v___x_357_; size_t v___x_358_; size_t v___x_359_; size_t v___x_360_; size_t v___x_361_; lean_object* v___x_362_; lean_object* v___x_364_; 
v___x_349_ = lean_array_get_size(v_x_341_);
v___x_350_ = l_Lean_ExprStructEq_hash(v_key_343_);
v___x_351_ = 32ULL;
v___x_352_ = lean_uint64_shift_right(v___x_350_, v___x_351_);
v_fold_353_ = lean_uint64_xor(v___x_350_, v___x_352_);
v___x_354_ = 16ULL;
v___x_355_ = lean_uint64_shift_right(v_fold_353_, v___x_354_);
v___x_356_ = lean_uint64_xor(v_fold_353_, v___x_355_);
v___x_357_ = lean_uint64_to_usize(v___x_356_);
v___x_358_ = lean_usize_of_nat(v___x_349_);
v___x_359_ = ((size_t)1ULL);
v___x_360_ = lean_usize_sub(v___x_358_, v___x_359_);
v___x_361_ = lean_usize_land(v___x_357_, v___x_360_);
v___x_362_ = lean_array_uget_borrowed(v_x_341_, v___x_361_);
lean_inc(v___x_362_);
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 2, v___x_362_);
v___x_364_ = v___x_347_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_key_343_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_value_344_);
lean_ctor_set(v_reuseFailAlloc_367_, 2, v___x_362_);
v___x_364_ = v_reuseFailAlloc_367_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
lean_object* v___x_365_; 
v___x_365_ = lean_array_uset(v_x_341_, v___x_361_, v___x_364_);
v_x_341_ = v___x_365_;
v_x_342_ = v_tail_345_;
goto _start;
}
}
}
else
{
return v_x_341_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(lean_object* v_i_369_, lean_object* v_source_370_, lean_object* v_target_371_){
_start:
{
lean_object* v___x_372_; uint8_t v___x_373_; 
v___x_372_ = lean_array_get_size(v_source_370_);
v___x_373_ = lean_nat_dec_lt(v_i_369_, v___x_372_);
if (v___x_373_ == 0)
{
lean_dec_ref(v_source_370_);
lean_dec(v_i_369_);
return v_target_371_;
}
else
{
lean_object* v_xs_374_; lean_object* v_es_375_; lean_object* v___x_376_; lean_object* v_source_377_; lean_object* v_target_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v_xs_374_ = lean_ensure_exclusive_array(v_source_370_);
v_es_375_ = lean_array_fget_borrowed(v_xs_374_, v_i_369_);
v___x_376_ = lean_box(0);
v_source_377_ = lean_array_fset_exclusive_no_dec(v_xs_374_, v_i_369_, v___x_376_);
v_target_378_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(v_target_371_, v_es_375_);
v___x_379_ = lean_unsigned_to_nat(1u);
v___x_380_ = lean_nat_add(v_i_369_, v___x_379_);
lean_dec(v_i_369_);
v_i_369_ = v___x_380_;
v_source_370_ = v_source_377_;
v_target_371_ = v_target_378_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(lean_object* v_data_382_){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v_nbuckets_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_383_ = lean_array_get_size(v_data_382_);
v___x_384_ = lean_unsigned_to_nat(2u);
v_nbuckets_385_ = lean_nat_mul(v___x_383_, v___x_384_);
v___x_386_ = lean_unsigned_to_nat(0u);
v___x_387_ = lean_box(0);
v___x_388_ = lean_mk_array(v_nbuckets_385_, v___x_387_);
v___x_389_ = lean_array_propagate_mark(v_data_382_, v___x_388_);
v___x_390_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(v___x_386_, v_data_382_, v___x_389_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(lean_object* v_m_391_, lean_object* v_a_392_, lean_object* v_b_393_){
_start:
{
lean_object* v_size_394_; lean_object* v_buckets_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_438_; 
v_size_394_ = lean_ctor_get(v_m_391_, 0);
v_buckets_395_ = lean_ctor_get(v_m_391_, 1);
v_isSharedCheck_438_ = !lean_is_exclusive(v_m_391_);
if (v_isSharedCheck_438_ == 0)
{
v___x_397_ = v_m_391_;
v_isShared_398_ = v_isSharedCheck_438_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_buckets_395_);
lean_inc(v_size_394_);
lean_dec(v_m_391_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_438_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___x_399_; uint64_t v___x_400_; uint64_t v___x_401_; uint64_t v___x_402_; uint64_t v_fold_403_; uint64_t v___x_404_; uint64_t v___x_405_; uint64_t v___x_406_; size_t v___x_407_; size_t v___x_408_; size_t v___x_409_; size_t v___x_410_; size_t v___x_411_; lean_object* v_bkt_412_; uint8_t v___x_413_; 
v___x_399_ = lean_array_get_size(v_buckets_395_);
v___x_400_ = l_Lean_ExprStructEq_hash(v_a_392_);
v___x_401_ = 32ULL;
v___x_402_ = lean_uint64_shift_right(v___x_400_, v___x_401_);
v_fold_403_ = lean_uint64_xor(v___x_400_, v___x_402_);
v___x_404_ = 16ULL;
v___x_405_ = lean_uint64_shift_right(v_fold_403_, v___x_404_);
v___x_406_ = lean_uint64_xor(v_fold_403_, v___x_405_);
v___x_407_ = lean_uint64_to_usize(v___x_406_);
v___x_408_ = lean_usize_of_nat(v___x_399_);
v___x_409_ = ((size_t)1ULL);
v___x_410_ = lean_usize_sub(v___x_408_, v___x_409_);
v___x_411_ = lean_usize_land(v___x_407_, v___x_410_);
v_bkt_412_ = lean_array_uget_borrowed(v_buckets_395_, v___x_411_);
v___x_413_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(v_a_392_, v_bkt_412_);
if (v___x_413_ == 0)
{
lean_object* v___x_414_; lean_object* v_size_x27_415_; lean_object* v___x_416_; lean_object* v_buckets_x27_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v___x_423_; 
v___x_414_ = lean_unsigned_to_nat(1u);
v_size_x27_415_ = lean_nat_add(v_size_394_, v___x_414_);
lean_dec(v_size_394_);
lean_inc(v_bkt_412_);
v___x_416_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_416_, 0, v_a_392_);
lean_ctor_set(v___x_416_, 1, v_b_393_);
lean_ctor_set(v___x_416_, 2, v_bkt_412_);
v_buckets_x27_417_ = lean_array_uset(v_buckets_395_, v___x_411_, v___x_416_);
v___x_418_ = lean_unsigned_to_nat(4u);
v___x_419_ = lean_nat_mul(v_size_x27_415_, v___x_418_);
v___x_420_ = lean_unsigned_to_nat(3u);
v___x_421_ = lean_nat_div(v___x_419_, v___x_420_);
lean_dec(v___x_419_);
v___x_422_ = lean_array_get_size(v_buckets_x27_417_);
v___x_423_ = lean_nat_dec_le(v___x_421_, v___x_422_);
lean_dec(v___x_421_);
if (v___x_423_ == 0)
{
lean_object* v_val_424_; lean_object* v___x_426_; 
v_val_424_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(v_buckets_x27_417_);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 1, v_val_424_);
lean_ctor_set(v___x_397_, 0, v_size_x27_415_);
v___x_426_ = v___x_397_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_427_; 
v_reuseFailAlloc_427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_427_, 0, v_size_x27_415_);
lean_ctor_set(v_reuseFailAlloc_427_, 1, v_val_424_);
v___x_426_ = v_reuseFailAlloc_427_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
return v___x_426_;
}
}
else
{
lean_object* v___x_429_; 
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 1, v_buckets_x27_417_);
lean_ctor_set(v___x_397_, 0, v_size_x27_415_);
v___x_429_ = v___x_397_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v_size_x27_415_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v_buckets_x27_417_);
v___x_429_ = v_reuseFailAlloc_430_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
return v___x_429_;
}
}
}
else
{
lean_object* v___x_431_; lean_object* v_buckets_x27_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_436_; 
lean_inc(v_bkt_412_);
v___x_431_ = lean_box(0);
v_buckets_x27_432_ = lean_array_uset(v_buckets_395_, v___x_411_, v___x_431_);
v___x_433_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(v_a_392_, v_b_393_, v_bkt_412_);
v___x_434_ = lean_array_uset(v_buckets_x27_432_, v___x_411_, v___x_433_);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 1, v___x_434_);
v___x_436_ = v___x_397_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v_size_394_);
lean_ctor_set(v_reuseFailAlloc_437_, 1, v___x_434_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
return v___x_436_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_addDecl___redArg(lean_object* v_decl_439_, uint8_t v_isLet_440_, lean_object* v_a_441_, lean_object* v_a_442_){
_start:
{
lean_object* v___x_444_; lean_object* v_fst_446_; lean_object* v_snd_447_; lean_object* v_givenNames_450_; lean_object* v_decls_451_; lean_object* v_valueMap_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_470_; 
v___x_444_ = lean_st_ref_take(v_a_442_);
v_givenNames_450_ = lean_ctor_get(v___x_444_, 0);
v_decls_451_ = lean_ctor_get(v___x_444_, 1);
v_valueMap_452_ = lean_ctor_get(v___x_444_, 2);
v_isSharedCheck_470_ = !lean_is_exclusive(v___x_444_);
if (v_isSharedCheck_470_ == 0)
{
v___x_454_ = v___x_444_;
v_isShared_455_ = v_isSharedCheck_470_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_valueMap_452_);
lean_inc(v_decls_451_);
lean_inc(v_givenNames_450_);
lean_dec(v___x_444_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_470_;
goto v_resetjp_453_;
}
v___jp_445_:
{
lean_object* v___x_448_; uint8_t v_tag_449_; 
v___x_448_ = lean_st_ref_put(v_a_442_, v_snd_447_);
v_tag_449_ = 0;
struct lean_results_1 _res = {v_fst_446_, v_tag_449_};
return _res;
}
v_resetjp_453_:
{
uint8_t v_merge_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v_merge_456_ = lean_ctor_get_uint8(v_a_441_, 6);
v___x_457_ = lean_box(0);
lean_inc_ref(v_decl_439_);
v___x_458_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_458_, 0, v_decl_439_);
lean_ctor_set_uint8(v___x_458_, sizeof(void*)*1, v_isLet_440_);
v___x_459_ = lean_array_push(v_decls_451_, v___x_458_);
if (v_merge_456_ == 0)
{
lean_object* v___x_461_; 
lean_dec_ref(v_decl_439_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 1, v___x_459_);
v___x_461_ = v___x_454_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_givenNames_450_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v___x_459_);
lean_ctor_set(v_reuseFailAlloc_462_, 2, v_valueMap_452_);
v___x_461_ = v_reuseFailAlloc_462_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
v_fst_446_ = v___x_457_;
v_snd_447_ = v___x_461_;
goto v___jp_445_;
}
}
else
{
uint8_t v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_468_; 
v___x_463_ = 0;
v___x_464_ = l_Lean_LocalDecl_value(v_decl_439_, v___x_463_);
v___x_465_ = l_Lean_LocalDecl_fvarId(v_decl_439_);
lean_dec_ref(v_decl_439_);
v___x_466_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_452_, v___x_464_, v___x_465_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 2, v___x_466_);
lean_ctor_set(v___x_454_, 1, v___x_459_);
v___x_468_ = v___x_454_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v_givenNames_450_);
lean_ctor_set(v_reuseFailAlloc_469_, 1, v___x_459_);
lean_ctor_set(v_reuseFailAlloc_469_, 2, v___x_466_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
v_fst_446_ = v___x_457_;
v_snd_447_ = v___x_468_;
goto v___jp_445_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___redArg___boxed(lean_object* v_decl_471_, lean_object* v_isLet_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
uint8_t v_isLet_boxed_476_; lean_object* v_res_477_; 
v_isLet_boxed_476_ = lean_unbox(v_isLet_472_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_addDecl___redArg(v_decl_471_, v_isLet_boxed_476_, v_a_473_, v_a_474_);
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
lean_dec(v_a_474_);
lean_dec_ref(v_a_473_);
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_addDecl(lean_object* v_decl_478_, uint8_t v_isLet_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
return l_Lean_Meta_ExtractLets_addDecl___redArg(v_decl_478_, v_isLet_479_, v_a_480_, v_a_482_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_addDecl___boxed(lean_object* v_decl_490_, lean_object* v_isLet_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_){
_start:
{
uint8_t v_isLet_boxed_500_; lean_object* v_res_501_; 
v_isLet_boxed_500_ = lean_unbox(v_isLet_491_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_addDecl(v_decl_490_, v_isLet_boxed_500_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_, v_a_497_, v_a_498_);
v_res_501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_501_, 0, _res.v0);
}
lean_dec(v_a_498_);
lean_dec_ref(v_a_497_);
lean_dec(v_a_496_);
lean_dec_ref(v_a_495_);
lean_dec(v_a_494_);
lean_dec(v_a_493_);
lean_dec_ref(v_a_492_);
return v_res_501_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0(lean_object* v_00_u03b2_502_, lean_object* v_m_503_, lean_object* v_a_504_, lean_object* v_b_505_){
_start:
{
lean_object* v___x_506_; 
v___x_506_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_m_503_, v_a_504_, v_b_505_);
return v___x_506_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0(lean_object* v_00_u03b2_507_, lean_object* v_a_508_, lean_object* v_x_509_){
_start:
{
uint8_t v___x_510_; 
v___x_510_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___redArg(v_a_508_, v_x_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_511_, lean_object* v_a_512_, lean_object* v_x_513_){
_start:
{
uint8_t v_res_514_; lean_object* v_r_515_; 
v_res_514_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__0(v_00_u03b2_511_, v_a_512_, v_x_513_);
lean_dec(v_x_513_);
lean_dec_ref(v_a_512_);
v_r_515_ = lean_box(v_res_514_);
return v_r_515_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1(lean_object* v_00_u03b2_516_, lean_object* v_data_517_){
_start:
{
lean_object* v___x_518_; 
v___x_518_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1___redArg(v_data_517_);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2(lean_object* v_00_u03b2_519_, lean_object* v_a_520_, lean_object* v_b_521_, lean_object* v_x_522_){
_start:
{
lean_object* v___x_523_; 
v___x_523_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__2___redArg(v_a_520_, v_b_521_, v_x_522_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_524_, lean_object* v_i_525_, lean_object* v_source_526_, lean_object* v_target_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2___redArg(v_i_525_, v_source_526_, v_target_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_529_, lean_object* v_x_530_, lean_object* v_x_531_){
_start:
{
lean_object* v___x_532_; 
v___x_532_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0_spec__1_spec__2_spec__3___redArg(v_x_530_, v_x_531_);
return v___x_532_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(lean_object* v_k_533_, lean_object* v_t_534_){
_start:
{
if (!lean_is_scalar(v_t_534_))
{
lean_object* v_k_535_; lean_object* v_l_536_; lean_object* v_r_537_; uint8_t v___x_538_; 
v_k_535_ = lean_ctor_get(v_t_534_, 1);
v_l_536_ = lean_ctor_get(v_t_534_, 3);
v_r_537_ = lean_ctor_get(v_t_534_, 4);
v___x_538_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_533_, v_k_535_);
switch(v___x_538_)
{
case 0:
{
v_t_534_ = v_l_536_;
goto _start;
}
case 1:
{
uint8_t v___x_540_; 
v___x_540_ = 1;
return v___x_540_;
}
case 2:
{
v_t_534_ = v_r_537_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_542_; 
v___x_542_ = 0;
return v___x_542_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg___boxed(lean_object* v_k_543_, lean_object* v_t_544_){
_start:
{
uint8_t v_res_545_; lean_object* v_r_546_; 
v_res_545_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_k_543_, v_t_544_);
lean_dec(v_t_544_);
lean_dec(v_k_543_);
v_r_546_ = lean_box(v_res_545_);
return v_r_546_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0(lean_object* v_fst_547_, lean_object* v_e_548_){
_start:
{
uint8_t v___x_549_; 
v___x_549_ = l_Lean_Expr_hasFVar(v_e_548_);
if (v___x_549_ == 0)
{
uint8_t v___x_550_; 
v___x_550_ = 2;
return v___x_550_;
}
else
{
if (lean_ptr_tag(v_e_548_) == 1)
{
lean_object* v_fvarId_551_; uint8_t v___x_552_; 
v_fvarId_551_ = lean_ctor_get(v_e_548_, 0);
v___x_552_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_fvarId_551_, v_fst_547_);
if (v___x_552_ == 0)
{
uint8_t v___x_553_; 
v___x_553_ = 1;
return v___x_553_;
}
else
{
uint8_t v___x_554_; 
v___x_554_ = 0;
return v___x_554_;
}
}
else
{
uint8_t v___x_555_; 
v___x_555_ = 1;
return v___x_555_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed(lean_object* v_fst_556_, lean_object* v_e_557_){
_start:
{
uint8_t v_res_558_; lean_object* v_r_559_; 
v_res_558_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0(v_fst_556_, v_e_557_);
lean_dec_ref(v_e_557_);
lean_dec(v_fst_556_);
v_r_559_ = lean_box(v_res_558_);
return v_r_559_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(lean_object* v___x_560_, uint8_t v___y_561_, lean_object* v_e_562_){
_start:
{
uint8_t v___x_563_; lean_object* v_d_565_; lean_object* v_b_566_; 
v___x_563_ = l_Lean_Expr_hasFVar(v_e_562_);
if (v___x_563_ == 0)
{
return v___x_563_;
}
else
{
switch(lean_ptr_tag(v_e_562_))
{
case 7:
{
lean_object* v_binderType_569_; lean_object* v_body_570_; 
v_binderType_569_ = lean_ctor_get(v_e_562_, 1);
v_body_570_ = lean_ctor_get(v_e_562_, 2);
v_d_565_ = v_binderType_569_;
v_b_566_ = v_body_570_;
goto v___jp_564_;
}
case 6:
{
lean_object* v_binderType_571_; lean_object* v_body_572_; 
v_binderType_571_ = lean_ctor_get(v_e_562_, 1);
v_body_572_ = lean_ctor_get(v_e_562_, 2);
v_d_565_ = v_binderType_571_;
v_b_566_ = v_body_572_;
goto v___jp_564_;
}
case 10:
{
lean_object* v_expr_573_; 
v_expr_573_ = lean_ctor_get(v_e_562_, 1);
v_e_562_ = v_expr_573_;
goto _start;
}
case 11:
{
lean_object* v_struct_575_; 
v_struct_575_ = lean_ctor_get(v_e_562_, 2);
v_e_562_ = v_struct_575_;
goto _start;
}
case 8:
{
lean_object* v_type_577_; lean_object* v_value_578_; lean_object* v_body_579_; uint8_t v___x_580_; 
v_type_577_ = lean_ctor_get(v_e_562_, 1);
v_value_578_ = lean_ctor_get(v_e_562_, 2);
v_body_579_ = lean_ctor_get(v_e_562_, 3);
v___x_580_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_560_, v___y_561_, v_type_577_);
if (v___x_580_ == 0)
{
uint8_t v___x_581_; 
v___x_581_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_560_, v___y_561_, v_value_578_);
if (v___x_581_ == 0)
{
v_e_562_ = v_body_579_;
goto _start;
}
else
{
return v___x_563_;
}
}
else
{
return v___x_563_;
}
}
case 5:
{
lean_object* v_fn_583_; lean_object* v_arg_584_; uint8_t v___x_585_; 
v_fn_583_ = lean_ctor_get(v_e_562_, 0);
v_arg_584_ = lean_ctor_get(v_e_562_, 1);
v___x_585_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_560_, v___y_561_, v_fn_583_);
if (v___x_585_ == 0)
{
v_e_562_ = v_arg_584_;
goto _start;
}
else
{
return v___x_563_;
}
}
default: 
{
if (lean_ptr_tag(v_e_562_) == 1)
{
lean_object* v_fvarId_587_; uint8_t v___x_588_; 
v_fvarId_587_ = lean_ctor_get(v_e_562_, 0);
v___x_588_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_fvarId_587_, v___x_560_);
return v___x_588_;
}
else
{
return v___y_561_;
}
}
}
}
v___jp_564_:
{
uint8_t v___x_567_; 
v___x_567_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_560_, v___y_561_, v_d_565_);
if (v___x_567_ == 0)
{
v_e_562_ = v_b_566_;
goto _start;
}
else
{
return v___x_563_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1___boxed(lean_object* v___x_589_, lean_object* v___y_590_, lean_object* v_e_591_){
_start:
{
uint8_t v___y_4740__boxed_592_; uint8_t v_res_593_; lean_object* v_r_594_; 
v___y_4740__boxed_592_ = lean_unbox(v___y_590_);
v_res_593_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v___x_589_, v___y_4740__boxed_592_, v_e_591_);
lean_dec_ref(v_e_591_);
lean_dec(v___x_589_);
v_r_594_ = lean_box(v_res_593_);
return v_r_594_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(lean_object* v___x_595_, lean_object* v_e_596_){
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
switch(lean_ptr_tag(v_e_596_))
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
v___x_614_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_595_, v_type_611_);
if (v___x_614_ == 0)
{
uint8_t v___x_615_; 
v___x_615_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_595_, v_value_612_);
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
v___x_619_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_595_, v_fn_617_);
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
if (lean_ptr_tag(v_e_596_) == 1)
{
lean_object* v_fvarId_621_; uint8_t v___x_622_; 
v_fvarId_621_ = lean_ctor_get(v_e_596_, 0);
v___x_622_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_fvarId_621_, v___x_595_);
return v___x_622_;
}
else
{
uint8_t v___x_623_; 
v___x_623_ = 0;
return v___x_623_;
}
}
}
}
v___jp_598_:
{
uint8_t v___x_601_; 
v___x_601_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_595_, v_d_599_);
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
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2___boxed(lean_object* v___x_624_, lean_object* v_e_625_){
_start:
{
uint8_t v_res_626_; lean_object* v_r_627_; 
v_res_626_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v___x_624_, v_e_625_);
lean_dec_ref(v_e_625_);
lean_dec(v___x_624_);
v_r_627_ = lean_box(v_res_626_);
return v_r_627_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(lean_object* v_as_628_, size_t v_sz_629_, size_t v_i_630_, lean_object* v_b_631_){
_start:
{
lean_object* v_a_634_; uint8_t v___x_639_; 
v___x_639_ = lean_usize_dec_lt(v_i_630_, v_sz_629_);
if (v___x_639_ == 0)
{
uint8_t v_tag_640_; 
v_tag_640_ = 0;
struct lean_results_1 _res = {v_b_631_, v_tag_640_};
return _res;
}
else
{
lean_object* v_snd_641_; lean_object* v_fst_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_686_; 
v_snd_641_ = lean_ctor_get(v_b_631_, 1);
v_fst_642_ = lean_ctor_get(v_b_631_, 0);
v_isSharedCheck_686_ = !lean_is_exclusive(v_b_631_);
if (v_isSharedCheck_686_ == 0)
{
v___x_644_ = v_b_631_;
v_isShared_645_ = v_isSharedCheck_686_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_snd_641_);
lean_inc(v_fst_642_);
lean_dec(v_b_631_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_686_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v_fst_646_; lean_object* v_snd_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_685_; 
v_fst_646_ = lean_ctor_get(v_snd_641_, 0);
v_snd_647_ = lean_ctor_get(v_snd_641_, 1);
v_isSharedCheck_685_ = !lean_is_exclusive(v_snd_641_);
if (v_isSharedCheck_685_ == 0)
{
v___x_649_ = v_snd_641_;
v_isShared_650_ = v_isSharedCheck_685_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_snd_647_);
lean_inc(v_fst_646_);
lean_dec(v_snd_641_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_685_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v_a_651_; lean_object* v_decl_660_; uint8_t v___y_668_; lean_object* v___x_677_; uint8_t v___x_678_; 
v_a_651_ = lean_array_uget_borrowed(v_as_628_, v_i_630_);
v_decl_660_ = lean_ctor_get(v_a_651_, 0);
v___x_677_ = l_Lean_LocalDecl_type(v_decl_660_);
v___x_678_ = l_Lean_Expr_hasFVar(v___x_677_);
if (v___x_678_ == 0)
{
lean_dec_ref(v___x_677_);
v___y_668_ = v___x_678_;
goto v___jp_667_;
}
else
{
uint32_t v___x_679_; uint32_t v___x_680_; uint8_t v___x_681_; 
v___x_679_ = l_Lean_Expr_approxDepth(v___x_677_);
v___x_680_ = 6;
v___x_681_ = lean_uint32_dec_lt(v___x_679_, v___x_680_);
if (v___x_681_ == 0)
{
lean_object* v___f_682_; lean_object* v___x_683_; 
lean_inc(v_fst_642_);
v___f_682_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_682_, 0, v_fst_642_);
v___x_683_ = lean_find_ext_expr(v___f_682_, v___x_677_);
lean_dec_ref(v___x_677_);
lean_dec_ref(v___f_682_);
if (!lean_is_scalar(v___x_683_))
{
lean_dec_ref_known(v___x_683_, 1);
lean_del_object(v___x_649_);
lean_del_object(v___x_644_);
goto v___jp_661_;
}
else
{
v___y_668_ = v___x_681_;
goto v___jp_667_;
}
}
else
{
uint8_t v___x_684_; 
v___x_684_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v_fst_642_, v___x_677_);
lean_dec_ref(v___x_677_);
if (v___x_684_ == 0)
{
v___y_668_ = v___x_684_;
goto v___jp_667_;
}
else
{
lean_del_object(v___x_649_);
lean_del_object(v___x_644_);
goto v___jp_661_;
}
}
}
v___jp_652_:
{
lean_object* v___x_653_; lean_object* v___x_655_; 
lean_inc(v_a_651_);
v___x_653_ = lean_array_push(v_fst_646_, v_a_651_);
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 0, v___x_653_);
v___x_655_ = v___x_649_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v___x_653_);
lean_ctor_set(v_reuseFailAlloc_659_, 1, v_snd_647_);
v___x_655_ = v_reuseFailAlloc_659_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
lean_object* v___x_657_; 
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 1, v___x_655_);
v___x_657_ = v___x_644_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v_fst_642_);
lean_ctor_set(v_reuseFailAlloc_658_, 1, v___x_655_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
v_a_634_ = v___x_657_;
goto v___jp_633_;
}
}
}
v___jp_661_:
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; 
lean_inc(v_a_651_);
v___x_662_ = lean_array_push(v_snd_647_, v_a_651_);
v___x_663_ = l_Lean_LocalDecl_fvarId(v_decl_660_);
v___x_664_ = l_Lean_FVarIdSet_insert(v_fst_642_, v___x_663_);
v___x_665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_665_, 0, v_fst_646_);
lean_ctor_set(v___x_665_, 1, v___x_662_);
v___x_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_664_);
lean_ctor_set(v___x_666_, 1, v___x_665_);
v_a_634_ = v___x_666_;
goto v___jp_633_;
}
v___jp_667_:
{
lean_object* v___x_669_; uint8_t v___x_670_; 
v___x_669_ = l_Lean_LocalDecl_value(v_decl_660_, v___y_668_);
v___x_670_ = l_Lean_Expr_hasFVar(v___x_669_);
if (v___x_670_ == 0)
{
lean_dec_ref(v___x_669_);
goto v___jp_652_;
}
else
{
uint32_t v___x_671_; uint32_t v___x_672_; uint8_t v___x_673_; 
v___x_671_ = l_Lean_Expr_approxDepth(v___x_669_);
v___x_672_ = 6;
v___x_673_ = lean_uint32_dec_lt(v___x_671_, v___x_672_);
if (v___x_673_ == 0)
{
lean_object* v___f_674_; lean_object* v___x_675_; 
lean_inc(v_fst_642_);
v___f_674_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_674_, 0, v_fst_642_);
v___x_675_ = lean_find_ext_expr(v___f_674_, v___x_669_);
lean_dec_ref(v___x_669_);
lean_dec_ref(v___f_674_);
if (!lean_is_scalar(v___x_675_))
{
lean_dec_ref_known(v___x_675_, 1);
lean_del_object(v___x_649_);
lean_del_object(v___x_644_);
goto v___jp_661_;
}
else
{
goto v___jp_652_;
}
}
else
{
uint8_t v___x_676_; 
v___x_676_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v_fst_642_, v___y_668_, v___x_669_);
lean_dec_ref(v___x_669_);
if (v___x_676_ == 0)
{
goto v___jp_652_;
}
else
{
lean_del_object(v___x_649_);
lean_del_object(v___x_644_);
goto v___jp_661_;
}
}
}
}
}
}
}
v___jp_633_:
{
size_t v___x_635_; size_t v___x_636_; 
v___x_635_ = ((size_t)1ULL);
v___x_636_ = lean_usize_add(v_i_630_, v___x_635_);
v_i_630_ = v___x_636_;
v_b_631_ = v_a_634_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg___boxed(lean_object* v_as_687_, lean_object* v_sz_688_, lean_object* v_i_689_, lean_object* v_b_690_, lean_object* v___y_691_){
_start:
{
size_t v_sz_boxed_692_; size_t v_i_boxed_693_; lean_object* v_res_694_; 
v_sz_boxed_692_ = lean_unbox_usize(v_sz_688_);
lean_dec(v_sz_688_);
v_i_boxed_693_ = lean_unbox_usize(v_i_689_);
lean_dec(v_i_689_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(v_as_687_, v_sz_boxed_692_, v_i_boxed_693_, v_b_690_);
v_res_694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_694_, 0, _res.v0);
}
lean_dec_ref(v_as_687_);
return v_res_694_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3(lean_object* v_as_695_, size_t v_sz_696_, size_t v_i_697_, lean_object* v_b_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_){
_start:
{
lean_object* v_a_708_; uint8_t v___x_713_; 
v___x_713_ = lean_usize_dec_lt(v_i_697_, v_sz_696_);
if (v___x_713_ == 0)
{
uint8_t v_tag_714_; 
v_tag_714_ = 0;
struct lean_results_1 _res = {v_b_698_, v_tag_714_};
return _res;
}
else
{
lean_object* v_snd_715_; lean_object* v_fst_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_760_; 
v_snd_715_ = lean_ctor_get(v_b_698_, 1);
v_fst_716_ = lean_ctor_get(v_b_698_, 0);
v_isSharedCheck_760_ = !lean_is_exclusive(v_b_698_);
if (v_isSharedCheck_760_ == 0)
{
v___x_718_ = v_b_698_;
v_isShared_719_ = v_isSharedCheck_760_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_snd_715_);
lean_inc(v_fst_716_);
lean_dec(v_b_698_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_760_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v_fst_720_; lean_object* v_snd_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_759_; 
v_fst_720_ = lean_ctor_get(v_snd_715_, 0);
v_snd_721_ = lean_ctor_get(v_snd_715_, 1);
v_isSharedCheck_759_ = !lean_is_exclusive(v_snd_715_);
if (v_isSharedCheck_759_ == 0)
{
v___x_723_ = v_snd_715_;
v_isShared_724_ = v_isSharedCheck_759_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_snd_721_);
lean_inc(v_fst_720_);
lean_dec(v_snd_715_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_759_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v_a_725_; lean_object* v_decl_734_; uint8_t v___y_742_; lean_object* v___x_751_; uint8_t v___x_752_; 
v_a_725_ = lean_array_uget_borrowed(v_as_695_, v_i_697_);
v_decl_734_ = lean_ctor_get(v_a_725_, 0);
v___x_751_ = l_Lean_LocalDecl_type(v_decl_734_);
v___x_752_ = l_Lean_Expr_hasFVar(v___x_751_);
if (v___x_752_ == 0)
{
lean_dec_ref(v___x_751_);
v___y_742_ = v___x_752_;
goto v___jp_741_;
}
else
{
uint32_t v___x_753_; uint32_t v___x_754_; uint8_t v___x_755_; 
v___x_753_ = l_Lean_Expr_approxDepth(v___x_751_);
v___x_754_ = 6;
v___x_755_ = lean_uint32_dec_lt(v___x_753_, v___x_754_);
if (v___x_755_ == 0)
{
lean_object* v___f_756_; lean_object* v___x_757_; 
lean_inc(v_fst_716_);
v___f_756_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_756_, 0, v_fst_716_);
v___x_757_ = lean_find_ext_expr(v___f_756_, v___x_751_);
lean_dec_ref(v___x_751_);
lean_dec_ref(v___f_756_);
if (!lean_is_scalar(v___x_757_))
{
lean_dec_ref_known(v___x_757_, 1);
lean_del_object(v___x_723_);
lean_del_object(v___x_718_);
goto v___jp_735_;
}
else
{
v___y_742_ = v___x_755_;
goto v___jp_741_;
}
}
else
{
uint8_t v___x_758_; 
v___x_758_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__2(v_fst_716_, v___x_751_);
lean_dec_ref(v___x_751_);
if (v___x_758_ == 0)
{
v___y_742_ = v___x_758_;
goto v___jp_741_;
}
else
{
lean_del_object(v___x_723_);
lean_del_object(v___x_718_);
goto v___jp_735_;
}
}
}
v___jp_726_:
{
lean_object* v___x_727_; lean_object* v___x_729_; 
lean_inc(v_a_725_);
v___x_727_ = lean_array_push(v_fst_720_, v_a_725_);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 0, v___x_727_);
v___x_729_ = v___x_723_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v___x_727_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v_snd_721_);
v___x_729_ = v_reuseFailAlloc_733_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
lean_object* v___x_731_; 
if (v_isShared_719_ == 0)
{
lean_ctor_set(v___x_718_, 1, v___x_729_);
v___x_731_ = v___x_718_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v_fst_716_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v___x_729_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
v_a_708_ = v___x_731_;
goto v___jp_707_;
}
}
}
v___jp_735_:
{
lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
lean_inc(v_a_725_);
v___x_736_ = lean_array_push(v_snd_721_, v_a_725_);
v___x_737_ = l_Lean_LocalDecl_fvarId(v_decl_734_);
v___x_738_ = l_Lean_FVarIdSet_insert(v_fst_716_, v___x_737_);
v___x_739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_739_, 0, v_fst_720_);
lean_ctor_set(v___x_739_, 1, v___x_736_);
v___x_740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_740_, 0, v___x_738_);
lean_ctor_set(v___x_740_, 1, v___x_739_);
v_a_708_ = v___x_740_;
goto v___jp_707_;
}
v___jp_741_:
{
lean_object* v___x_743_; uint8_t v___x_744_; 
v___x_743_ = l_Lean_LocalDecl_value(v_decl_734_, v___y_742_);
v___x_744_ = l_Lean_Expr_hasFVar(v___x_743_);
if (v___x_744_ == 0)
{
lean_dec_ref(v___x_743_);
goto v___jp_726_;
}
else
{
uint32_t v___x_745_; uint32_t v___x_746_; uint8_t v___x_747_; 
v___x_745_ = l_Lean_Expr_approxDepth(v___x_743_);
v___x_746_ = 6;
v___x_747_ = lean_uint32_dec_lt(v___x_745_, v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___f_748_; lean_object* v___x_749_; 
lean_inc(v_fst_716_);
v___f_748_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_748_, 0, v_fst_716_);
v___x_749_ = lean_find_ext_expr(v___f_748_, v___x_743_);
lean_dec_ref(v___x_743_);
lean_dec_ref(v___f_748_);
if (!lean_is_scalar(v___x_749_))
{
lean_dec_ref_known(v___x_749_, 1);
lean_del_object(v___x_723_);
lean_del_object(v___x_718_);
goto v___jp_735_;
}
else
{
goto v___jp_726_;
}
}
else
{
uint8_t v___x_750_; 
v___x_750_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_ExtractLets_flushDecls_spec__1(v_fst_716_, v___y_742_, v___x_743_);
lean_dec_ref(v___x_743_);
if (v___x_750_ == 0)
{
goto v___jp_726_;
}
else
{
lean_del_object(v___x_723_);
lean_del_object(v___x_718_);
goto v___jp_735_;
}
}
}
}
}
}
}
v___jp_707_:
{
size_t v___x_709_; size_t v___x_710_; 
v___x_709_ = ((size_t)1ULL);
v___x_710_ = lean_usize_add(v_i_697_, v___x_709_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(v_as_695_, v_sz_696_, v___x_710_, v_a_708_);
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3___boxed(lean_object* v_as_761_, lean_object* v_sz_762_, lean_object* v_i_763_, lean_object* v_b_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
size_t v_sz_boxed_773_; size_t v_i_boxed_774_; lean_object* v_res_775_; 
v_sz_boxed_773_ = lean_unbox_usize(v_sz_762_);
lean_dec(v_sz_762_);
v_i_boxed_774_ = lean_unbox_usize(v_i_763_);
lean_dec(v_i_763_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3(v_as_761_, v_sz_boxed_773_, v_i_boxed_774_, v_b_764_, v___y_765_, v___y_766_, v___y_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
v_res_775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_775_, 0, _res.v0);
}
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v___y_769_);
lean_dec_ref(v___y_768_);
lean_dec(v___y_767_);
lean_dec(v___y_766_);
lean_dec_ref(v___y_765_);
lean_dec_ref(v_as_761_);
return v_res_775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_flushDecls(lean_object* v_fvar_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_){
_start:
{
lean_object* v_fvarSet_787_; lean_object* v_fvarSet_788_; lean_object* v___x_789_; lean_object* v_decls_790_; lean_object* v___x_791_; lean_object* v___x_792_; size_t v_sz_793_; size_t v___x_794_; lean_object* v___y_795_; uint8_t v___y_796_; 
v_fvarSet_787_ = lean_box(1);
v_fvarSet_788_ = l_Lean_FVarIdSet_insert(v_fvarSet_787_, v_fvar_778_);
v___x_789_ = lean_st_ref_get(v_a_781_);
v_decls_790_ = lean_ctor_get(v___x_789_, 1);
lean_inc_ref(v_decls_790_);
lean_dec(v___x_789_);
v___x_791_ = ((lean_object*)(l_Lean_Meta_ExtractLets_flushDecls___closed__0));
v___x_792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_792_, 0, v_fvarSet_788_);
lean_ctor_set(v___x_792_, 1, v___x_791_);
v_sz_793_ = lean_array_size(v_decls_790_);
v___x_794_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3(v_decls_790_, v_sz_793_, v___x_794_, v___x_792_, v_a_779_, v_a_780_, v_a_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_);
v___y_795_ = _res.v0;
v___y_796_ = _res.v1;
}
lean_dec_ref(v_decls_790_);
if (v___y_796_ == 0)
{
lean_object* v_snd_797_; lean_object* v_fst_798_; lean_object* v_snd_799_; lean_object* v___x_800_; lean_object* v_givenNames_801_; lean_object* v_valueMap_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_811_; 
v_snd_797_ = lean_ctor_get(v___y_795_, 1);
lean_inc(v_snd_797_);
lean_dec(v___y_795_);
v_fst_798_ = lean_ctor_get(v_snd_797_, 0);
lean_inc(v_fst_798_);
v_snd_799_ = lean_ctor_get(v_snd_797_, 1);
lean_inc(v_snd_799_);
lean_dec(v_snd_797_);
v___x_800_ = lean_st_ref_take(v_a_781_);
v_givenNames_801_ = lean_ctor_get(v___x_800_, 0);
v_valueMap_802_ = lean_ctor_get(v___x_800_, 2);
v_isSharedCheck_811_ = !lean_is_exclusive(v___x_800_);
if (v_isSharedCheck_811_ == 0)
{
lean_object* v_unused_812_; 
v_unused_812_ = lean_ctor_get(v___x_800_, 1);
lean_dec(v_unused_812_);
v___x_804_ = v___x_800_;
v_isShared_805_ = v_isSharedCheck_811_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_valueMap_802_);
lean_inc(v_givenNames_801_);
lean_dec(v___x_800_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_811_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v___x_807_; 
if (v_isShared_805_ == 0)
{
lean_ctor_set(v___x_804_, 1, v_fst_798_);
v___x_807_ = v___x_804_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_810_; 
v_reuseFailAlloc_810_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_810_, 0, v_givenNames_801_);
lean_ctor_set(v_reuseFailAlloc_810_, 1, v_fst_798_);
lean_ctor_set(v_reuseFailAlloc_810_, 2, v_valueMap_802_);
v___x_807_ = v_reuseFailAlloc_810_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
lean_object* v___x_808_; uint8_t v_tag_809_; 
v___x_808_ = lean_st_ref_put(v_a_781_, v___x_807_);
v_tag_809_ = 0;
struct lean_results_1 _res = {v_snd_799_, v_tag_809_};
return _res;
}
}
}
else
{
uint8_t v_tag_813_; 
v_tag_813_ = 1;
struct lean_results_1 _res = {v___y_795_, v_tag_813_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_flushDecls___boxed(lean_object* v_fvar_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_){
_start:
{
lean_object* v_res_823_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_flushDecls(v_fvar_814_, v_a_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_);
v_res_823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_823_, 0, _res.v0);
}
lean_dec(v_a_821_);
lean_dec_ref(v_a_820_);
lean_dec(v_a_819_);
lean_dec_ref(v_a_818_);
lean_dec(v_a_817_);
lean_dec(v_a_816_);
lean_dec_ref(v_a_815_);
return v_res_823_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0(lean_object* v_00_u03b2_824_, lean_object* v_k_825_, lean_object* v_t_826_){
_start:
{
uint8_t v___x_827_; 
v___x_827_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___redArg(v_k_825_, v_t_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0___boxed(lean_object* v_00_u03b2_828_, lean_object* v_k_829_, lean_object* v_t_830_){
_start:
{
uint8_t v_res_831_; lean_object* v_r_832_; 
v_res_831_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_ExtractLets_flushDecls_spec__0(v_00_u03b2_828_, v_k_829_, v_t_830_);
lean_dec(v_t_830_);
lean_dec(v_k_829_);
v_r_832_ = lean_box(v_res_831_);
return v_r_832_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3(lean_object* v_as_833_, size_t v_sz_834_, size_t v_i_835_, lean_object* v_b_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___redArg(v_as_833_, v_sz_834_, v_i_835_, v_b_836_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3___boxed(lean_object* v_as_847_, lean_object* v_sz_848_, lean_object* v_i_849_, lean_object* v_b_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
size_t v_sz_boxed_859_; size_t v_i_boxed_860_; lean_object* v_res_861_; 
v_sz_boxed_859_ = lean_unbox_usize(v_sz_848_);
lean_dec(v_sz_848_);
v_i_boxed_860_ = lean_unbox_usize(v_i_849_);
lean_dec(v_i_849_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ExtractLets_flushDecls_spec__3_spec__3(v_as_847_, v_sz_boxed_859_, v_i_boxed_860_, v_b_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
v_res_861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_861_, 0, _res.v0);
}
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec(v___y_853_);
lean_dec(v___y_852_);
lean_dec_ref(v___y_851_);
lean_dec_ref(v_as_847_);
return v_res_861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0(lean_object* v_x_862_){
_start:
{
lean_object* v_decl_863_; 
v_decl_863_ = lean_ctor_get(v_x_862_, 0);
lean_inc_ref(v_decl_863_);
return v_decl_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0___boxed(lean_object* v_x_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__0(v_x_864_);
lean_dec_ref(v_x_864_);
return v_res_865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1(lean_object* v_lctx_866_, lean_object* v_x1_867_, lean_object* v_x2_868_){
_start:
{
lean_object* v_decl_869_; lean_object* v___x_870_; uint8_t v___x_871_; 
v_decl_869_ = lean_ctor_get(v_x2_868_, 0);
v___x_870_ = l_Lean_LocalDecl_fvarId(v_decl_869_);
v___x_871_ = l_Lean_LocalContext_contains(v_lctx_866_, v___x_870_);
lean_dec(v___x_870_);
if (v___x_871_ == 0)
{
lean_object* v___x_872_; 
v___x_872_ = lean_array_push(v_x1_867_, v_x2_868_);
return v___x_872_;
}
else
{
lean_dec_ref(v_x2_868_);
return v_x1_867_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1___boxed(lean_object* v_lctx_873_, lean_object* v_x1_874_, lean_object* v_x2_875_){
_start:
{
lean_object* v_res_876_; 
v_res_876_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1(v_lctx_873_, v_x1_874_, v_x2_875_);
lean_dec_ref(v_lctx_873_);
return v_res_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2(lean_object* v___f_896_, lean_object* v_inst_897_, lean_object* v_inst_898_, lean_object* v_k_899_, lean_object* v_decls_900_, lean_object* v_lctx_901_){
_start:
{
lean_object* v___y_903_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; uint8_t v___x_914_; 
v___x_910_ = lean_unsigned_to_nat(0u);
v___x_911_ = lean_array_get_size(v_decls_900_);
v___x_912_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_913_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__9));
v___x_914_ = lean_nat_dec_lt(v___x_910_, v___x_911_);
if (v___x_914_ == 0)
{
lean_dec_ref(v_lctx_901_);
lean_dec_ref(v_decls_900_);
v___y_903_ = v___x_912_;
goto v___jp_902_;
}
else
{
lean_object* v___f_915_; size_t v___x_916_; size_t v___x_917_; lean_object* v___x_918_; 
v___f_915_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_915_, 0, v_lctx_901_);
v___x_916_ = ((size_t)0ULL);
v___x_917_ = lean_usize_of_nat(v___x_911_);
v___x_918_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_913_, v___f_915_, v_decls_900_, v___x_916_, v___x_917_, v___x_912_);
v___y_903_ = v___x_918_;
goto v___jp_902_;
}
v___jp_902_:
{
lean_object* v___x_904_; size_t v_sz_905_; size_t v___x_906_; lean_object* v_decls_907_; lean_object* v___x_908_; lean_object* v___x_909_; 
v___x_904_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2___closed__9));
v_sz_905_ = lean_array_size(v___y_903_);
v___x_906_ = ((size_t)0ULL);
v_decls_907_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_904_, v___f_896_, v_sz_905_, v___x_906_, v___y_903_);
v___x_908_ = lean_array_to_list(v_decls_907_);
v___x_909_ = l_Lean_Meta_withExistingLocalDecls___redArg(v_inst_897_, v_inst_898_, v___x_908_, v_k_899_);
return v___x_909_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg(lean_object* v_inst_920_, lean_object* v_inst_921_, lean_object* v_inst_922_, lean_object* v_decls_923_, lean_object* v_k_924_){
_start:
{
lean_object* v_toBind_925_; lean_object* v___f_926_; lean_object* v___f_927_; lean_object* v___x_928_; 
v_toBind_925_ = lean_ctor_get(v_inst_920_, 1);
lean_inc(v_toBind_925_);
v___f_926_ = ((lean_object*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___closed__0));
v___f_927_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg___lam__2), 6, 5);
lean_closure_set(v___f_927_, 0, v___f_926_);
lean_closure_set(v___f_927_, 1, v_inst_921_);
lean_closure_set(v___f_927_, 2, v_inst_920_);
lean_closure_set(v___f_927_, 3, v_k_924_);
lean_closure_set(v___f_927_, 4, v_decls_923_);
v___x_928_ = lean_apply_4(v_toBind_925_, lean_box(0), lean_box(0), v_inst_922_, v___f_927_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext(lean_object* v_m_929_, lean_object* v_00_u03b1_930_, lean_object* v_inst_931_, lean_object* v_inst_932_, lean_object* v_inst_933_, lean_object* v_decls_934_, lean_object* v_k_935_){
_start:
{
lean_object* v___x_936_; 
v___x_936_ = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___redArg(v_inst_931_, v_inst_932_, v_inst_933_, v_decls_934_, v_k_935_);
return v___x_936_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(lean_object* v_as_937_, size_t v_i_938_, size_t v_stop_939_, lean_object* v_b_940_){
_start:
{
uint8_t v___x_941_; 
v___x_941_ = lean_usize_dec_eq(v_i_938_, v_stop_939_);
if (v___x_941_ == 0)
{
size_t v___x_942_; size_t v___x_943_; lean_object* v___x_944_; lean_object* v_decl_945_; uint8_t v_isLet_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_942_ = ((size_t)1ULL);
v___x_943_ = lean_usize_sub(v_i_938_, v___x_942_);
v___x_944_ = lean_array_uget_borrowed(v_as_937_, v___x_943_);
v_decl_945_ = lean_ctor_get(v___x_944_, 0);
v_isLet_946_ = lean_ctor_get_uint8(v___x_944_, sizeof(void*)*1);
v___x_947_ = l_Lean_LocalDecl_userName(v_decl_945_);
v___x_948_ = l_Lean_LocalDecl_type(v_decl_945_);
v___x_949_ = l_Lean_LocalDecl_value(v_decl_945_, v___x_941_);
lean_inc_ref(v_decl_945_);
v___x_950_ = l_Lean_LocalDecl_toExpr(v_decl_945_);
v___x_951_ = lean_unsigned_to_nat(1u);
v___x_952_ = lean_mk_empty_array_with_capacity(v___x_951_);
v___x_953_ = lean_array_push(v___x_952_, v___x_950_);
v___x_954_ = lean_expr_abstract(v_b_940_, v___x_953_);
lean_dec_ref(v___x_953_);
lean_dec_ref(v_b_940_);
if (v_isLet_946_ == 0)
{
uint8_t v___x_955_; lean_object* v___x_956_; 
v___x_955_ = 1;
v___x_956_ = l_Lean_Expr_letE___override(v___x_947_, v___x_948_, v___x_949_, v___x_954_, v___x_955_);
v_i_938_ = v___x_943_;
v_b_940_ = v___x_956_;
goto _start;
}
else
{
lean_object* v___x_958_; 
v___x_958_ = l_Lean_Expr_letE___override(v___x_947_, v___x_948_, v___x_949_, v___x_954_, v___x_941_);
v_i_938_ = v___x_943_;
v_b_940_ = v___x_958_;
goto _start;
}
}
else
{
return v_b_940_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0___boxed(lean_object* v_as_960_, lean_object* v_i_961_, lean_object* v_stop_962_, lean_object* v_b_963_){
_start:
{
size_t v_i_boxed_964_; size_t v_stop_boxed_965_; lean_object* v_res_966_; 
v_i_boxed_964_ = lean_unbox_usize(v_i_961_);
lean_dec(v_i_961_);
v_stop_boxed_965_ = lean_unbox_usize(v_stop_962_);
lean_dec(v_stop_962_);
v_res_966_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(v_as_960_, v_i_boxed_964_, v_stop_boxed_965_, v_b_963_);
lean_dec_ref(v_as_960_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_mkLetDecls(lean_object* v_decls_967_, lean_object* v_e_968_){
_start:
{
lean_object* v___x_969_; lean_object* v___x_970_; uint8_t v___x_971_; 
v___x_969_ = lean_array_get_size(v_decls_967_);
v___x_970_ = lean_unsigned_to_nat(0u);
v___x_971_ = lean_nat_dec_lt(v___x_970_, v___x_969_);
if (v___x_971_ == 0)
{
return v_e_968_;
}
else
{
size_t v___x_972_; size_t v___x_973_; lean_object* v___x_974_; 
v___x_972_ = lean_usize_of_nat(v___x_969_);
v___x_973_ = ((size_t)0ULL);
v___x_974_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_ExtractLets_mkLetDecls_spec__0(v_decls_967_, v___x_972_, v___x_973_, v_e_968_);
return v___x_974_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_mkLetDecls___boxed(lean_object* v_decls_975_, lean_object* v_e_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l_Lean_Meta_ExtractLets_mkLetDecls(v_decls_975_, v_e_976_);
lean_dec_ref(v_decls_975_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(lean_object* v_fvarId_978_, size_t v_sz_979_, size_t v_i_980_, lean_object* v_bs_981_){
_start:
{
uint8_t v___x_982_; 
v___x_982_ = lean_usize_dec_lt(v_i_980_, v_sz_979_);
if (v___x_982_ == 0)
{
return v_bs_981_;
}
else
{
lean_object* v_v_983_; lean_object* v_decl_984_; lean_object* v___x_985_; lean_object* v_bs_x27_986_; lean_object* v___y_988_; lean_object* v___x_993_; uint8_t v___x_994_; 
v_v_983_ = lean_array_uget(v_bs_981_, v_i_980_);
v_decl_984_ = lean_ctor_get(v_v_983_, 0);
v___x_985_ = lean_unsigned_to_nat(0u);
v_bs_x27_986_ = lean_array_uset(v_bs_981_, v_i_980_, v___x_985_);
v___x_993_ = l_Lean_LocalDecl_fvarId(v_decl_984_);
v___x_994_ = l_Lean_instBEqFVarId_beq(v___x_993_, v_fvarId_978_);
lean_dec(v___x_993_);
if (v___x_994_ == 0)
{
v___y_988_ = v_v_983_;
goto v___jp_987_;
}
else
{
lean_object* v___x_996_; uint8_t v_isShared_997_; uint8_t v_isSharedCheck_1001_; 
lean_inc_ref(v_decl_984_);
v_isSharedCheck_1001_ = !lean_is_exclusive(v_v_983_);
if (v_isSharedCheck_1001_ == 0)
{
lean_object* v_unused_1002_; 
v_unused_1002_ = lean_ctor_get(v_v_983_, 0);
lean_dec(v_unused_1002_);
v___x_996_ = v_v_983_;
v_isShared_997_ = v_isSharedCheck_1001_;
goto v_resetjp_995_;
}
else
{
lean_dec(v_v_983_);
v___x_996_ = lean_box(0);
v_isShared_997_ = v_isSharedCheck_1001_;
goto v_resetjp_995_;
}
v_resetjp_995_:
{
lean_object* v___x_999_; 
if (v_isShared_997_ == 0)
{
v___x_999_ = v___x_996_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v_decl_984_);
v___x_999_ = v_reuseFailAlloc_1000_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
lean_ctor_set_uint8(v___x_999_, sizeof(void*)*1, v___x_994_);
v___y_988_ = v___x_999_;
goto v___jp_987_;
}
}
}
v___jp_987_:
{
size_t v___x_989_; size_t v___x_990_; lean_object* v___x_991_; 
v___x_989_ = ((size_t)1ULL);
v___x_990_ = lean_usize_add(v_i_980_, v___x_989_);
v___x_991_ = lean_array_uset(v_bs_x27_986_, v_i_980_, v___y_988_);
v_i_980_ = v___x_990_;
v_bs_981_ = v___x_991_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0___boxed(lean_object* v_fvarId_1003_, lean_object* v_sz_1004_, lean_object* v_i_1005_, lean_object* v_bs_1006_){
_start:
{
size_t v_sz_boxed_1007_; size_t v_i_boxed_1008_; lean_object* v_res_1009_; 
v_sz_boxed_1007_ = lean_unbox_usize(v_sz_1004_);
lean_dec(v_sz_1004_);
v_i_boxed_1008_ = lean_unbox_usize(v_i_1005_);
lean_dec(v_i_1005_);
v_res_1009_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(v_fvarId_1003_, v_sz_boxed_1007_, v_i_boxed_1008_, v_bs_1006_);
lean_dec(v_fvarId_1003_);
return v_res_1009_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_ensureIsLet___redArg(lean_object* v_fvarId_1010_, lean_object* v_a_1011_){
_start:
{
lean_object* v___x_1013_; lean_object* v_givenNames_1014_; lean_object* v_decls_1015_; lean_object* v_valueMap_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1029_; 
v___x_1013_ = lean_st_ref_take(v_a_1011_);
v_givenNames_1014_ = lean_ctor_get(v___x_1013_, 0);
v_decls_1015_ = lean_ctor_get(v___x_1013_, 1);
v_valueMap_1016_ = lean_ctor_get(v___x_1013_, 2);
v_isSharedCheck_1029_ = !lean_is_exclusive(v___x_1013_);
if (v_isSharedCheck_1029_ == 0)
{
v___x_1018_ = v___x_1013_;
v_isShared_1019_ = v_isSharedCheck_1029_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_valueMap_1016_);
lean_inc(v_decls_1015_);
lean_inc(v_givenNames_1014_);
lean_dec(v___x_1013_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1029_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
lean_object* v___x_1020_; size_t v_sz_1021_; size_t v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1025_; 
v___x_1020_ = lean_box(0);
v_sz_1021_ = lean_array_size(v_decls_1015_);
v___x_1022_ = ((size_t)0ULL);
v___x_1023_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_ensureIsLet_spec__0(v_fvarId_1010_, v_sz_1021_, v___x_1022_, v_decls_1015_);
if (v_isShared_1019_ == 0)
{
lean_ctor_set(v___x_1018_, 1, v___x_1023_);
v___x_1025_ = v___x_1018_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v_givenNames_1014_);
lean_ctor_set(v_reuseFailAlloc_1028_, 1, v___x_1023_);
lean_ctor_set(v_reuseFailAlloc_1028_, 2, v_valueMap_1016_);
v___x_1025_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
lean_object* v___x_1026_; uint8_t v_tag_1027_; 
v___x_1026_ = lean_st_ref_put(v_a_1011_, v___x_1025_);
v_tag_1027_ = 0;
struct lean_results_1 _res = {v___x_1020_, v_tag_1027_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___redArg___boxed(lean_object* v_fvarId_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_){
_start:
{
lean_object* v_res_1033_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_fvarId_1030_, v_a_1031_);
v_res_1033_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1033_, 0, _res.v0);
}
lean_dec(v_a_1031_);
lean_dec(v_fvarId_1030_);
return v_res_1033_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_ensureIsLet(lean_object* v_fvarId_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_){
_start:
{
return l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_fvarId_1034_, v_a_1037_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_ensureIsLet___boxed(lean_object* v_fvarId_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v_res_1054_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_ensureIsLet(v_fvarId_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v_res_1054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1054_, 0, _res.v0);
}
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
lean_dec(v_a_1050_);
lean_dec_ref(v_a_1049_);
lean_dec(v_a_1048_);
lean_dec(v_a_1047_);
lean_dec_ref(v_a_1046_);
lean_dec(v_fvarId_1045_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(size_t v_sz_1055_, size_t v_i_1056_, lean_object* v_bs_1057_){
_start:
{
uint8_t v___x_1058_; 
v___x_1058_ = lean_usize_dec_lt(v_i_1056_, v_sz_1055_);
if (v___x_1058_ == 0)
{
return v_bs_1057_;
}
else
{
lean_object* v_v_1059_; lean_object* v_decl_1060_; lean_object* v___x_1061_; lean_object* v_bs_x27_1062_; size_t v___x_1063_; size_t v___x_1064_; lean_object* v___x_1065_; 
v_v_1059_ = lean_array_uget_borrowed(v_bs_1057_, v_i_1056_);
v_decl_1060_ = lean_ctor_get(v_v_1059_, 0);
lean_inc_ref(v_decl_1060_);
v___x_1061_ = lean_unsigned_to_nat(0u);
v_bs_x27_1062_ = lean_array_uset(v_bs_1057_, v_i_1056_, v___x_1061_);
v___x_1063_ = ((size_t)1ULL);
v___x_1064_ = lean_usize_add(v_i_1056_, v___x_1063_);
v___x_1065_ = lean_array_uset(v_bs_x27_1062_, v_i_1056_, v_decl_1060_);
v_i_1056_ = v___x_1064_;
v_bs_1057_ = v___x_1065_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1___boxed(lean_object* v_sz_1067_, lean_object* v_i_1068_, lean_object* v_bs_1069_){
_start:
{
size_t v_sz_boxed_1070_; size_t v_i_boxed_1071_; lean_object* v_res_1072_; 
v_sz_boxed_1070_ = lean_unbox_usize(v_sz_1067_);
lean_dec(v_sz_1067_);
v_i_boxed_1071_ = lean_unbox_usize(v_i_1068_);
lean_dec(v_i_1068_);
v_res_1072_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_boxed_1070_, v_i_boxed_1071_, v_bs_1069_);
return v_res_1072_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0(lean_object* v_x_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v___x_1082_; 
lean_inc(v___y_1076_);
lean_inc(v___y_1075_);
lean_inc_ref(v___y_1074_);
v___x_1082_ = lean_apply_8(v_x_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1082_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1082_);
lean_dec_ref(v___x_1082_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0___boxed(lean_object* v_x_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_){
_start:
{
lean_object* v_res_1092_; 
{
struct lean_results_1 _res = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0(v_x_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
v_res_1092_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1092_, 0, _res.v0);
}
lean_dec(v___y_1086_);
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
return v_res_1092_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(lean_object* v_decls_1093_, lean_object* v_x_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v___f_1103_; lean_object* v___y_1104_; uint8_t v___y_1105_; 
lean_inc(v___y_1097_);
lean_inc(v___y_1096_);
lean_inc_ref(v___y_1095_);
v___f_1103_ = lean_alloc_closure((void*)(l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1103_, 0, v_x_1094_);
lean_closure_set(v___f_1103_, 1, v___y_1095_);
lean_closure_set(v___f_1103_, 2, v___y_1096_);
lean_closure_set(v___f_1103_, 3, v___y_1097_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_1093_, v___f_1103_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
v___y_1104_ = _res.v0;
v___y_1105_ = _res.v1;
}
if (v___y_1105_ == 0)
{
struct lean_results_1 _res = {v___y_1104_, v___y_1105_};
return _res;
}
else
{
uint8_t v_tag_1106_; 
v_tag_1106_ = 1;
struct lean_results_1 _res = {v___y_1104_, v_tag_1106_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg___boxed(lean_object* v_decls_1107_, lean_object* v_x_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
lean_object* v_res_1117_; 
{
struct lean_results_1 _res = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v_decls_1107_, v_x_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_);
v_res_1117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1117_, 0, _res.v0);
}
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
lean_dec(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
return v_res_1117_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(lean_object* v___x_1118_, lean_object* v_as_1119_, size_t v_i_1120_, size_t v_stop_1121_, lean_object* v_b_1122_){
_start:
{
lean_object* v___y_1124_; uint8_t v___x_1128_; 
v___x_1128_ = lean_usize_dec_eq(v_i_1120_, v_stop_1121_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; lean_object* v_decl_1130_; lean_object* v___x_1131_; uint8_t v___x_1132_; 
v___x_1129_ = lean_array_uget_borrowed(v_as_1119_, v_i_1120_);
v_decl_1130_ = lean_ctor_get(v___x_1129_, 0);
v___x_1131_ = l_Lean_LocalDecl_fvarId(v_decl_1130_);
v___x_1132_ = l_Lean_LocalContext_contains(v___x_1118_, v___x_1131_);
lean_dec(v___x_1131_);
if (v___x_1132_ == 0)
{
lean_object* v___x_1133_; 
lean_inc(v___x_1129_);
v___x_1133_ = lean_array_push(v_b_1122_, v___x_1129_);
v___y_1124_ = v___x_1133_;
goto v___jp_1123_;
}
else
{
v___y_1124_ = v_b_1122_;
goto v___jp_1123_;
}
}
else
{
return v_b_1122_;
}
v___jp_1123_:
{
size_t v___x_1125_; size_t v___x_1126_; 
v___x_1125_ = ((size_t)1ULL);
v___x_1126_ = lean_usize_add(v_i_1120_, v___x_1125_);
v_i_1120_ = v___x_1126_;
v_b_1122_ = v___y_1124_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3___boxed(lean_object* v___x_1134_, lean_object* v_as_1135_, lean_object* v_i_1136_, lean_object* v_stop_1137_, lean_object* v_b_1138_){
_start:
{
size_t v_i_boxed_1139_; size_t v_stop_boxed_1140_; lean_object* v_res_1141_; 
v_i_boxed_1139_ = lean_unbox_usize(v_i_1136_);
lean_dec(v_i_1136_);
v_stop_boxed_1140_ = lean_unbox_usize(v_stop_1137_);
lean_dec(v_stop_1137_);
v_res_1141_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(v___x_1134_, v_as_1135_, v_i_boxed_1139_, v_stop_boxed_1140_, v_b_1138_);
lean_dec_ref(v_as_1135_);
lean_dec_ref(v___x_1134_);
return v_res_1141_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(lean_object* v_decls_1142_, lean_object* v_k_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_){
_start:
{
lean_object* v___y_1153_; lean_object* v_lctx_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; uint8_t v___x_1164_; 
v_lctx_1160_ = lean_ctor_get(v___y_1147_, 2);
v___x_1161_ = lean_unsigned_to_nat(0u);
v___x_1162_ = lean_array_get_size(v_decls_1142_);
v___x_1163_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_1164_ = lean_nat_dec_lt(v___x_1161_, v___x_1162_);
if (v___x_1164_ == 0)
{
v___y_1153_ = v___x_1163_;
goto v___jp_1152_;
}
else
{
size_t v___x_1165_; size_t v___x_1166_; lean_object* v___x_1167_; 
v___x_1165_ = ((size_t)0ULL);
v___x_1166_ = lean_usize_of_nat(v___x_1162_);
v___x_1167_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__3(v_lctx_1160_, v_decls_1142_, v___x_1165_, v___x_1166_, v___x_1163_);
v___y_1153_ = v___x_1167_;
goto v___jp_1152_;
}
v___jp_1152_:
{
size_t v_sz_1154_; size_t v___x_1155_; lean_object* v_decls_1156_; lean_object* v___x_1157_; 
v_sz_1154_ = lean_array_size(v___y_1153_);
v___x_1155_ = ((size_t)0ULL);
v_decls_1156_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_1154_, v___x_1155_, v___y_1153_);
v___x_1157_ = lean_array_to_list(v_decls_1156_);
return l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v___x_1157_, v_k_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg___boxed(lean_object* v_decls_1168_, lean_object* v_k_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_){
_start:
{
lean_object* v_res_1178_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v_decls_1168_, v_k_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_);
v_res_1178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1178_, 0, _res.v0);
}
lean_dec(v___y_1176_);
lean_dec_ref(v___y_1175_);
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec(v___y_1171_);
lean_dec_ref(v___y_1170_);
lean_dec_ref(v_decls_1168_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(lean_object* v_fvarId_1179_, lean_object* v_as_1180_, lean_object* v_j_1181_){
_start:
{
lean_object* v___x_1182_; uint8_t v___x_1183_; 
v___x_1182_ = lean_array_get_size(v_as_1180_);
v___x_1183_ = lean_nat_dec_lt(v_j_1181_, v___x_1182_);
if (v___x_1183_ == 0)
{
lean_object* v___x_1184_; 
lean_dec(v_j_1181_);
v___x_1184_ = lean_box(0);
return v___x_1184_;
}
else
{
lean_object* v___x_1185_; lean_object* v_decl_1186_; lean_object* v___x_1187_; uint8_t v___x_1188_; 
v___x_1185_ = lean_array_fget_borrowed(v_as_1180_, v_j_1181_);
v_decl_1186_ = lean_ctor_get(v___x_1185_, 0);
v___x_1187_ = l_Lean_LocalDecl_fvarId(v_decl_1186_);
v___x_1188_ = l_Lean_instBEqFVarId_beq(v___x_1187_, v_fvarId_1179_);
lean_dec(v___x_1187_);
if (v___x_1188_ == 0)
{
lean_object* v___x_1189_; lean_object* v___x_1190_; 
v___x_1189_ = lean_unsigned_to_nat(1u);
v___x_1190_ = lean_nat_add(v_j_1181_, v___x_1189_);
lean_dec(v_j_1181_);
v_j_1181_ = v___x_1190_;
goto _start;
}
else
{
lean_object* v___x_1192_; 
v___x_1192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1192_, 0, v_j_1181_);
return v___x_1192_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0___boxed(lean_object* v_fvarId_1193_, lean_object* v_as_1194_, lean_object* v_j_1195_){
_start:
{
lean_object* v_res_1196_; 
v_res_1196_ = l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(v_fvarId_1193_, v_as_1194_, v_j_1195_);
lean_dec_ref(v_as_1194_);
lean_dec(v_fvarId_1193_);
return v_res_1196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_withDeclInContext___redArg(lean_object* v_fvarId_1197_, lean_object* v_k_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_){
_start:
{
lean_object* v___x_1207_; lean_object* v_lctx_1208_; uint8_t v___x_1209_; 
v___x_1207_ = lean_st_ref_get(v_a_1201_);
v_lctx_1208_ = lean_ctor_get(v_a_1202_, 2);
v___x_1209_ = l_Lean_LocalContext_contains(v_lctx_1208_, v_fvarId_1197_);
if (v___x_1209_ == 0)
{
lean_object* v_decls_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; 
v_decls_1210_ = lean_ctor_get(v___x_1207_, 1);
lean_inc_ref(v_decls_1210_);
lean_dec(v___x_1207_);
v___x_1211_ = lean_unsigned_to_nat(0u);
v___x_1212_ = l_Array_findIdx_x3f_loop___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__0(v_fvarId_1197_, v_decls_1210_, v___x_1211_);
if (lean_obj_tag(v___x_1212_) == 1)
{
lean_object* v_val_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___y_1218_; uint8_t v___y_1219_; 
v_val_1213_ = lean_ctor_get(v___x_1212_, 0);
lean_inc(v_val_1213_);
lean_dec_ref_known(v___x_1212_, 1);
v___x_1214_ = lean_unsigned_to_nat(1u);
v___x_1215_ = lean_nat_add(v_val_1213_, v___x_1214_);
lean_dec(v_val_1213_);
v___x_1216_ = l_Array_toSubarray___redArg(v_decls_1210_, v___x_1211_, v___x_1215_);
v___x_1217_ = l_Subarray_copy___redArg(v___x_1216_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v___x_1217_, v_k_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
v___y_1218_ = _res.v0;
v___y_1219_ = _res.v1;
}
lean_dec_ref(v___x_1217_);
struct lean_results_1 _res = {v___y_1218_, v___y_1219_};
return _res;
}
else
{
lean_object* v___x_1220_; 
lean_dec(v___x_1212_);
lean_dec_ref(v_decls_1210_);
lean_inc(v_a_1205_);
lean_inc_ref(v_a_1204_);
lean_inc(v_a_1203_);
lean_inc_ref(v_a_1202_);
lean_inc(v_a_1201_);
lean_inc(v_a_1200_);
lean_inc_ref(v_a_1199_);
v___x_1220_ = lean_apply_8(v_k_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1220_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1220_);
lean_dec_ref(v___x_1220_);
return _res;
}
}
else
{
lean_object* v___x_1221_; 
lean_dec(v___x_1207_);
lean_inc(v_a_1205_);
lean_inc_ref(v_a_1204_);
lean_inc(v_a_1203_);
lean_inc_ref(v_a_1202_);
lean_inc(v_a_1201_);
lean_inc(v_a_1200_);
lean_inc_ref(v_a_1199_);
v___x_1221_ = lean_apply_8(v_k_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1221_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1221_);
lean_dec_ref(v___x_1221_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___redArg___boxed(lean_object* v_fvarId_1222_, lean_object* v_k_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_){
_start:
{
lean_object* v_res_1232_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v_fvarId_1222_, v_k_1223_, v_a_1224_, v_a_1225_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_);
v_res_1232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1232_, 0, _res.v0);
}
lean_dec(v_a_1230_);
lean_dec_ref(v_a_1229_);
lean_dec(v_a_1228_);
lean_dec_ref(v_a_1227_);
lean_dec(v_a_1226_);
lean_dec(v_a_1225_);
lean_dec_ref(v_a_1224_);
lean_dec(v_fvarId_1222_);
return v_res_1232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_withDeclInContext(lean_object* v_00_u03b1_1233_, lean_object* v_fvarId_1234_, lean_object* v_k_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_){
_start:
{
return l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v_fvarId_1234_, v_k_1235_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withDeclInContext___boxed(lean_object* v_00_u03b1_1246_, lean_object* v_fvarId_1247_, lean_object* v_k_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_){
_start:
{
lean_object* v_res_1257_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_withDeclInContext(v_00_u03b1_1246_, v_fvarId_1247_, v_k_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_);
v_res_1257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1257_, 0, _res.v0);
}
lean_dec(v_a_1255_);
lean_dec_ref(v_a_1254_);
lean_dec(v_a_1253_);
lean_dec_ref(v_a_1252_);
lean_dec(v_a_1251_);
lean_dec(v_a_1250_);
lean_dec_ref(v_a_1249_);
lean_dec(v_fvarId_1247_);
return v_res_1257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2(lean_object* v_00_u03b1_1258_, lean_object* v_decls_1259_, lean_object* v_x_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_){
_start:
{
return l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___redArg(v_decls_1259_, v_x_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1271_, lean_object* v_decls_1272_, lean_object* v_x_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
lean_object* v_res_1282_; 
{
struct lean_results_1 _res = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__2(v_00_u03b1_1271_, v_decls_1272_, v_x_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
v_res_1282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1282_, 0, _res.v0);
}
lean_dec(v___y_1280_);
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1278_);
lean_dec_ref(v___y_1277_);
lean_dec(v___y_1276_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
return v_res_1282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1(lean_object* v_00_u03b1_1283_, lean_object* v_decls_1284_, lean_object* v_k_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_){
_start:
{
return l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___redArg(v_decls_1284_, v_k_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1___boxed(lean_object* v_00_u03b1_1296_, lean_object* v_decls_1297_, lean_object* v_k_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
lean_object* v_res_1307_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1(v_00_u03b1_1296_, v_decls_1297_, v_k_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v_res_1307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1307_, 0, _res.v0);
}
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec_ref(v_decls_1297_);
return v_res_1307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(lean_object* v_e_1308_, lean_object* v___y_1309_){
_start:
{
uint8_t v___x_1311_; 
v___x_1311_ = l_Lean_Expr_hasMVar(v_e_1308_);
if (v___x_1311_ == 0)
{
uint8_t v_tag_1312_; 
v_tag_1312_ = 0;
struct lean_results_1 _res = {v_e_1308_, v_tag_1312_};
return _res;
}
else
{
lean_object* v___x_1313_; lean_object* v_mctx_1314_; lean_object* v___x_1315_; lean_object* v_fst_1316_; lean_object* v_snd_1317_; lean_object* v___x_1318_; lean_object* v_cache_1319_; lean_object* v_zetaDeltaFVarIds_1320_; lean_object* v_postponed_1321_; lean_object* v_diag_1322_; lean_object* v___x_1324_; uint8_t v_isShared_1325_; uint8_t v_isSharedCheck_1331_; 
v___x_1313_ = lean_st_ref_get(v___y_1309_);
v_mctx_1314_ = lean_ctor_get(v___x_1313_, 0);
lean_inc_ref(v_mctx_1314_);
lean_dec(v___x_1313_);
v___x_1315_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1308_, v_mctx_1314_);
v_fst_1316_ = lean_ctor_get(v___x_1315_, 0);
lean_inc(v_fst_1316_);
v_snd_1317_ = lean_ctor_get(v___x_1315_, 1);
lean_inc(v_snd_1317_);
lean_dec_ref(v___x_1315_);
v___x_1318_ = lean_st_ref_take(v___y_1309_);
v_cache_1319_ = lean_ctor_get(v___x_1318_, 1);
v_zetaDeltaFVarIds_1320_ = lean_ctor_get(v___x_1318_, 2);
v_postponed_1321_ = lean_ctor_get(v___x_1318_, 3);
v_diag_1322_ = lean_ctor_get(v___x_1318_, 4);
v_isSharedCheck_1331_ = !lean_is_exclusive(v___x_1318_);
if (v_isSharedCheck_1331_ == 0)
{
lean_object* v_unused_1332_; 
v_unused_1332_ = lean_ctor_get(v___x_1318_, 0);
lean_dec(v_unused_1332_);
v___x_1324_ = v___x_1318_;
v_isShared_1325_ = v_isSharedCheck_1331_;
goto v_resetjp_1323_;
}
else
{
lean_inc(v_diag_1322_);
lean_inc(v_postponed_1321_);
lean_inc(v_zetaDeltaFVarIds_1320_);
lean_inc(v_cache_1319_);
lean_dec(v___x_1318_);
v___x_1324_ = lean_box(0);
v_isShared_1325_ = v_isSharedCheck_1331_;
goto v_resetjp_1323_;
}
v_resetjp_1323_:
{
lean_object* v___x_1327_; 
if (v_isShared_1325_ == 0)
{
lean_ctor_set(v___x_1324_, 0, v_snd_1317_);
v___x_1327_ = v___x_1324_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v_snd_1317_);
lean_ctor_set(v_reuseFailAlloc_1330_, 1, v_cache_1319_);
lean_ctor_set(v_reuseFailAlloc_1330_, 2, v_zetaDeltaFVarIds_1320_);
lean_ctor_set(v_reuseFailAlloc_1330_, 3, v_postponed_1321_);
lean_ctor_set(v_reuseFailAlloc_1330_, 4, v_diag_1322_);
v___x_1327_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
lean_object* v___x_1328_; uint8_t v_tag_1329_; 
v___x_1328_ = lean_st_ref_put(v___y_1309_, v___x_1327_);
v_tag_1329_ = 0;
struct lean_results_1 _res = {v_fst_1316_, v_tag_1329_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg___boxed(lean_object* v_e_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_){
_start:
{
lean_object* v_res_1336_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_1333_, v___y_1334_);
v_res_1336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1336_, 0, _res.v0);
}
lean_dec(v___y_1334_);
return v_res_1336_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0(lean_object* v_e_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_1337_, v___y_1342_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___boxed(lean_object* v_e_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_){
_start:
{
lean_object* v_res_1357_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0(v_e_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
v_res_1357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1357_, 0, _res.v0);
}
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec(v___y_1350_);
lean_dec_ref(v___y_1349_);
return v_res_1357_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(lean_object* v_as_1358_, size_t v_i_1359_, size_t v_stop_1360_, lean_object* v_b_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v_a_1371_; uint8_t v___x_1378_; 
v___x_1378_ = lean_usize_dec_eq(v_i_1359_, v_stop_1360_);
if (v___x_1378_ == 0)
{
lean_object* v___x_1379_; 
v___x_1379_ = lean_array_uget_borrowed(v_as_1358_, v_i_1359_);
if (!lean_is_scalar(v___x_1379_))
{
lean_object* v_val_1381_; uint8_t v___x_1382_; 
v_val_1381_ = lean_ctor_get(v___x_1379_, 0);
v___x_1382_ = l_Lean_LocalDecl_isLet(v_val_1381_, v___x_1378_);
if (v___x_1382_ == 0)
{
goto v___jp_1376_;
}
else
{
uint8_t v___x_1383_; 
v___x_1383_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1381_);
if (v___x_1383_ == 0)
{
lean_object* v___x_1384_; lean_object* v___y_1385_; uint8_t v___y_1386_; 
v___x_1384_ = l_Lean_LocalDecl_value(v_val_1381_, v___x_1378_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v___x_1384_, v___y_1366_);
v___y_1385_ = _res.v0;
v___y_1386_ = _res.v1;
}
if (v___y_1386_ == 0)
{
lean_object* v___x_1387_; lean_object* v_givenNames_1388_; lean_object* v_decls_1389_; lean_object* v_valueMap_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1401_; 
v___x_1387_ = lean_st_ref_take(v___y_1364_);
v_givenNames_1388_ = lean_ctor_get(v___x_1387_, 0);
v_decls_1389_ = lean_ctor_get(v___x_1387_, 1);
v_valueMap_1390_ = lean_ctor_get(v___x_1387_, 2);
v_isSharedCheck_1401_ = !lean_is_exclusive(v___x_1387_);
if (v_isSharedCheck_1401_ == 0)
{
v___x_1392_ = v___x_1387_;
v_isShared_1393_ = v_isSharedCheck_1401_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_valueMap_1390_);
lean_inc(v_decls_1389_);
lean_inc(v_givenNames_1388_);
lean_dec(v___x_1387_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1401_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1398_; 
v___x_1394_ = lean_box(0);
v___x_1395_ = l_Lean_LocalDecl_fvarId(v_val_1381_);
v___x_1396_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_1390_, v___y_1385_, v___x_1395_);
if (v_isShared_1393_ == 0)
{
lean_ctor_set(v___x_1392_, 2, v___x_1396_);
v___x_1398_ = v___x_1392_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1400_; 
v_reuseFailAlloc_1400_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1400_, 0, v_givenNames_1388_);
lean_ctor_set(v_reuseFailAlloc_1400_, 1, v_decls_1389_);
lean_ctor_set(v_reuseFailAlloc_1400_, 2, v___x_1396_);
v___x_1398_ = v_reuseFailAlloc_1400_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
lean_object* v___x_1399_; 
v___x_1399_ = lean_st_ref_put(v___y_1364_, v___x_1398_);
v_a_1371_ = v___x_1394_;
goto v___jp_1370_;
}
}
}
else
{
uint8_t v_tag_1402_; 
v_tag_1402_ = 1;
struct lean_results_1 _res = {v___y_1385_, v_tag_1402_};
return _res;
}
}
else
{
goto v___jp_1376_;
}
}
}
else
{
lean_object* v___x_1380_; 
v___x_1380_ = lean_box(0);
v_a_1371_ = v___x_1380_;
goto v___jp_1370_;
}
}
else
{
uint8_t v_tag_1403_; 
v_tag_1403_ = 0;
struct lean_results_1 _res = {v_b_1361_, v_tag_1403_};
return _res;
}
v___jp_1370_:
{
size_t v___x_1372_; size_t v___x_1373_; 
v___x_1372_ = ((size_t)1ULL);
v___x_1373_ = lean_usize_add(v_i_1359_, v___x_1372_);
v_i_1359_ = v___x_1373_;
v_b_1361_ = v_a_1371_;
goto _start;
}
v___jp_1376_:
{
lean_object* v___x_1377_; 
v___x_1377_ = lean_box(0);
v_a_1371_ = v___x_1377_;
goto v___jp_1370_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6___boxed(lean_object* v_as_1404_, lean_object* v_i_1405_, lean_object* v_stop_1406_, lean_object* v_b_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_){
_start:
{
size_t v_i_boxed_1416_; size_t v_stop_boxed_1417_; lean_object* v_res_1418_; 
v_i_boxed_1416_ = lean_unbox_usize(v_i_1405_);
lean_dec(v_i_1405_);
v_stop_boxed_1417_ = lean_unbox_usize(v_stop_1406_);
lean_dec(v_stop_1406_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(v_as_1404_, v_i_boxed_1416_, v_stop_boxed_1417_, v_b_1407_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_);
v_res_1418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1418_, 0, _res.v0);
}
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec(v___y_1412_);
lean_dec_ref(v___y_1411_);
lean_dec(v___y_1410_);
lean_dec(v___y_1409_);
lean_dec_ref(v___y_1408_);
lean_dec_ref(v_as_1404_);
return v_res_1418_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(lean_object* v_as_1419_, size_t v_i_1420_, size_t v_stop_1421_, lean_object* v_b_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_){
_start:
{
lean_object* v_a_1432_; uint8_t v___x_1439_; 
v___x_1439_ = lean_usize_dec_eq(v_i_1420_, v_stop_1421_);
if (v___x_1439_ == 0)
{
lean_object* v___x_1440_; 
v___x_1440_ = lean_array_uget_borrowed(v_as_1419_, v_i_1420_);
if (!lean_is_scalar(v___x_1440_))
{
lean_object* v_val_1442_; uint8_t v___x_1443_; 
v_val_1442_ = lean_ctor_get(v___x_1440_, 0);
v___x_1443_ = l_Lean_LocalDecl_isLet(v_val_1442_, v___x_1439_);
if (v___x_1443_ == 0)
{
goto v___jp_1437_;
}
else
{
uint8_t v___x_1444_; 
v___x_1444_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1442_);
if (v___x_1444_ == 0)
{
lean_object* v___x_1445_; lean_object* v___y_1446_; uint8_t v___y_1447_; 
v___x_1445_ = l_Lean_LocalDecl_value(v_val_1442_, v___x_1439_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v___x_1445_, v___y_1427_);
v___y_1446_ = _res.v0;
v___y_1447_ = _res.v1;
}
if (v___y_1447_ == 0)
{
lean_object* v___x_1448_; lean_object* v_givenNames_1449_; lean_object* v_decls_1450_; lean_object* v_valueMap_1451_; lean_object* v___x_1453_; uint8_t v_isShared_1454_; uint8_t v_isSharedCheck_1462_; 
v___x_1448_ = lean_st_ref_take(v___y_1425_);
v_givenNames_1449_ = lean_ctor_get(v___x_1448_, 0);
v_decls_1450_ = lean_ctor_get(v___x_1448_, 1);
v_valueMap_1451_ = lean_ctor_get(v___x_1448_, 2);
v_isSharedCheck_1462_ = !lean_is_exclusive(v___x_1448_);
if (v_isSharedCheck_1462_ == 0)
{
v___x_1453_ = v___x_1448_;
v_isShared_1454_ = v_isSharedCheck_1462_;
goto v_resetjp_1452_;
}
else
{
lean_inc(v_valueMap_1451_);
lean_inc(v_decls_1450_);
lean_inc(v_givenNames_1449_);
lean_dec(v___x_1448_);
v___x_1453_ = lean_box(0);
v_isShared_1454_ = v_isSharedCheck_1462_;
goto v_resetjp_1452_;
}
v_resetjp_1452_:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1459_; 
v___x_1455_ = lean_box(0);
v___x_1456_ = l_Lean_LocalDecl_fvarId(v_val_1442_);
v___x_1457_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_addDecl_spec__0___redArg(v_valueMap_1451_, v___y_1446_, v___x_1456_);
if (v_isShared_1454_ == 0)
{
lean_ctor_set(v___x_1453_, 2, v___x_1457_);
v___x_1459_ = v___x_1453_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v_givenNames_1449_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v_decls_1450_);
lean_ctor_set(v_reuseFailAlloc_1461_, 2, v___x_1457_);
v___x_1459_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
lean_object* v___x_1460_; 
v___x_1460_ = lean_st_ref_put(v___y_1425_, v___x_1459_);
v_a_1432_ = v___x_1455_;
goto v___jp_1431_;
}
}
}
else
{
uint8_t v_tag_1463_; 
v_tag_1463_ = 1;
struct lean_results_1 _res = {v___y_1446_, v_tag_1463_};
return _res;
}
}
else
{
goto v___jp_1437_;
}
}
}
else
{
lean_object* v___x_1441_; 
v___x_1441_ = lean_box(0);
v_a_1432_ = v___x_1441_;
goto v___jp_1431_;
}
}
else
{
uint8_t v_tag_1464_; 
v_tag_1464_ = 0;
struct lean_results_1 _res = {v_b_1422_, v_tag_1464_};
return _res;
}
v___jp_1431_:
{
size_t v___x_1433_; size_t v___x_1434_; 
v___x_1433_ = ((size_t)1ULL);
v___x_1434_ = lean_usize_add(v_i_1420_, v___x_1433_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3_spec__6(v_as_1419_, v___x_1434_, v_stop_1421_, v_a_1432_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
}
v___jp_1437_:
{
lean_object* v___x_1438_; 
v___x_1438_ = lean_box(0);
v_a_1432_ = v___x_1438_;
goto v___jp_1431_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3___boxed(lean_object* v_as_1465_, lean_object* v_i_1466_, lean_object* v_stop_1467_, lean_object* v_b_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_){
_start:
{
size_t v_i_boxed_1477_; size_t v_stop_boxed_1478_; lean_object* v_res_1479_; 
v_i_boxed_1477_ = lean_unbox_usize(v_i_1466_);
lean_dec(v_i_1466_);
v_stop_boxed_1478_ = lean_unbox_usize(v_stop_1467_);
lean_dec(v_stop_1467_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_as_1465_, v_i_boxed_1477_, v_stop_boxed_1478_, v_b_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
v_res_1479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1479_, 0, _res.v0);
}
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
lean_dec(v___y_1473_);
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1471_);
lean_dec(v___y_1470_);
lean_dec_ref(v___y_1469_);
lean_dec_ref(v_as_1465_);
return v_res_1479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(lean_object* v_x_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_){
_start:
{
if (lean_ptr_tag(v_x_1480_) == 0)
{
lean_object* v_cs_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; uint8_t v___x_1493_; 
v_cs_1489_ = lean_ctor_get(v_x_1480_, 0);
v___x_1490_ = lean_unsigned_to_nat(0u);
v___x_1491_ = lean_array_get_size(v_cs_1489_);
v___x_1492_ = lean_box(0);
v___x_1493_ = lean_nat_dec_lt(v___x_1490_, v___x_1491_);
if (v___x_1493_ == 0)
{
uint8_t v_tag_1494_; 
v_tag_1494_ = 0;
struct lean_results_1 _res = {v___x_1492_, v_tag_1494_};
return _res;
}
else
{
size_t v___x_1495_; size_t v___x_1496_; 
v___x_1495_ = ((size_t)0ULL);
v___x_1496_ = lean_usize_of_nat(v___x_1491_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_cs_1489_, v___x_1495_, v___x_1496_, v___x_1492_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_);
}
}
else
{
lean_object* v_vs_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; uint8_t v___x_1503_; 
v_vs_1499_ = lean_ctor_get(v_x_1480_, 0);
v___x_1500_ = lean_unsigned_to_nat(0u);
v___x_1501_ = lean_array_get_size(v_vs_1499_);
v___x_1502_ = lean_box(0);
v___x_1503_ = lean_nat_dec_lt(v___x_1500_, v___x_1501_);
if (v___x_1503_ == 0)
{
uint8_t v_tag_1504_; 
v_tag_1504_ = 0;
struct lean_results_1 _res = {v___x_1502_, v_tag_1504_};
return _res;
}
else
{
size_t v___x_1505_; size_t v___x_1506_; 
v___x_1505_ = ((size_t)0ULL);
v___x_1506_ = lean_usize_of_nat(v___x_1501_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_vs_1499_, v___x_1505_, v___x_1506_, v___x_1502_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(lean_object* v_as_1509_, size_t v_i_1510_, size_t v_stop_1511_, lean_object* v_b_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_){
_start:
{
uint8_t v___x_1521_; 
v___x_1521_ = lean_usize_dec_eq(v_i_1510_, v_stop_1511_);
if (v___x_1521_ == 0)
{
lean_object* v___x_1522_; lean_object* v___y_1523_; uint8_t v___y_1524_; 
v___x_1522_ = lean_array_uget_borrowed(v_as_1509_, v_i_1510_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v___x_1522_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_);
v___y_1523_ = _res.v0;
v___y_1524_ = _res.v1;
}
if (v___y_1524_ == 0)
{
size_t v___x_1525_; size_t v___x_1526_; 
v___x_1525_ = ((size_t)1ULL);
v___x_1526_ = lean_usize_add(v_i_1510_, v___x_1525_);
v_i_1510_ = v___x_1526_;
v_b_1512_ = v___y_1523_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1523_, v___y_1524_};
return _res;
}
}
else
{
uint8_t v_tag_1529_; 
v_tag_1529_ = 0;
struct lean_results_1 _res = {v_b_1512_, v_tag_1529_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_as_1530_, lean_object* v_i_1531_, lean_object* v_stop_1532_, lean_object* v_b_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_){
_start:
{
size_t v_i_boxed_1542_; size_t v_stop_boxed_1543_; lean_object* v_res_1544_; 
v_i_boxed_1542_ = lean_unbox_usize(v_i_1531_);
lean_dec(v_i_1531_);
v_stop_boxed_1543_ = lean_unbox_usize(v_stop_1532_);
lean_dec(v_stop_1532_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_as_1530_, v_i_boxed_1542_, v_stop_boxed_1543_, v_b_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_);
v_res_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1544_, 0, _res.v0);
}
lean_dec(v___y_1540_);
lean_dec_ref(v___y_1539_);
lean_dec(v___y_1538_);
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1536_);
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec_ref(v_as_1530_);
return v_res_1544_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3___boxed(lean_object* v_x_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_){
_start:
{
lean_object* v_res_1554_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v_x_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_, v___y_1552_);
v_res_1554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1554_, 0, _res.v0);
}
lean_dec(v___y_1552_);
lean_dec_ref(v___y_1551_);
lean_dec(v___y_1550_);
lean_dec_ref(v___y_1549_);
lean_dec(v___y_1548_);
lean_dec(v___y_1547_);
lean_dec_ref(v___y_1546_);
lean_dec_ref(v_x_1545_);
return v_res_1554_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(lean_object* v_t_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_){
_start:
{
lean_object* v_root_1564_; lean_object* v_tail_1565_; lean_object* v___y_1566_; uint8_t v___y_1567_; 
v_root_1564_ = lean_ctor_get(v_t_1555_, 0);
v_tail_1565_ = lean_ctor_get(v_t_1555_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__3(v_root_1564_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_);
v___y_1566_ = _res.v0;
v___y_1567_ = _res.v1;
}
if (v___y_1567_ == 0)
{
lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; uint8_t v___x_1571_; 
lean_dec(v___y_1566_);
v___x_1568_ = lean_unsigned_to_nat(0u);
v___x_1569_ = lean_array_get_size(v_tail_1565_);
v___x_1570_ = lean_box(0);
v___x_1571_ = lean_nat_dec_lt(v___x_1568_, v___x_1569_);
if (v___x_1571_ == 0)
{
uint8_t v_tag_1572_; 
v_tag_1572_ = 0;
struct lean_results_1 _res = {v___x_1570_, v_tag_1572_};
return _res;
}
else
{
size_t v___x_1573_; size_t v___x_1574_; 
v___x_1573_ = ((size_t)0ULL);
v___x_1574_ = lean_usize_of_nat(v___x_1569_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1565_, v___x_1573_, v___x_1574_, v___x_1570_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_);
}
}
else
{
struct lean_results_1 _res = {v___y_1566_, v___y_1567_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4___boxed(lean_object* v_t_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_){
_start:
{
lean_object* v_res_1586_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(v_t_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
v_res_1586_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1586_, 0, _res.v0);
}
lean_dec(v___y_1584_);
lean_dec_ref(v___y_1583_);
lean_dec(v___y_1582_);
lean_dec_ref(v___y_1581_);
lean_dec(v___y_1580_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec_ref(v_t_1577_);
return v_res_1586_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1587_; 
v___x_1587_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1587_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(lean_object* v_x_1588_, size_t v_x_1589_, size_t v_x_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
if (lean_ptr_tag(v_x_1588_) == 0)
{
lean_object* v_cs_1599_; lean_object* v___x_1600_; size_t v___x_1601_; lean_object* v_j_1602_; lean_object* v___x_1603_; size_t v___x_1604_; size_t v___x_1605_; size_t v___x_1606_; size_t v___x_1607_; size_t v___x_1608_; size_t v___x_1609_; lean_object* v___y_1610_; uint8_t v___y_1611_; 
v_cs_1599_ = lean_ctor_get(v_x_1588_, 0);
v___x_1600_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___closed__0);
v___x_1601_ = lean_usize_shift_right(v_x_1589_, v_x_1590_);
v_j_1602_ = lean_usize_to_nat(v___x_1601_);
v___x_1603_ = lean_array_get_borrowed(v___x_1600_, v_cs_1599_, v_j_1602_);
v___x_1604_ = ((size_t)1ULL);
v___x_1605_ = lean_usize_shift_left(v___x_1604_, v_x_1590_);
v___x_1606_ = lean_usize_sub(v___x_1605_, v___x_1604_);
v___x_1607_ = lean_usize_land(v_x_1589_, v___x_1606_);
v___x_1608_ = ((size_t)5ULL);
v___x_1609_ = lean_usize_sub(v_x_1590_, v___x_1608_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v___x_1603_, v___x_1607_, v___x_1609_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_);
v___y_1610_ = _res.v0;
v___y_1611_ = _res.v1;
}
if (v___y_1611_ == 0)
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; uint8_t v___x_1616_; 
lean_dec(v___y_1610_);
v___x_1612_ = lean_unsigned_to_nat(1u);
v___x_1613_ = lean_nat_add(v_j_1602_, v___x_1612_);
lean_dec(v_j_1602_);
v___x_1614_ = lean_array_get_size(v_cs_1599_);
v___x_1615_ = lean_box(0);
v___x_1616_ = lean_nat_dec_lt(v___x_1613_, v___x_1614_);
if (v___x_1616_ == 0)
{
uint8_t v_tag_1617_; 
lean_dec(v___x_1613_);
v_tag_1617_ = 0;
struct lean_results_1 _res = {v___x_1615_, v_tag_1617_};
return _res;
}
else
{
size_t v___x_1618_; size_t v___x_1619_; 
v___x_1618_ = lean_usize_of_nat(v___x_1613_);
lean_dec(v___x_1613_);
v___x_1619_ = lean_usize_of_nat(v___x_1614_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2_spec__4(v_cs_1599_, v___x_1618_, v___x_1619_, v___x_1615_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_);
}
}
else
{
lean_dec(v_j_1602_);
struct lean_results_1 _res = {v___y_1610_, v___y_1611_};
return _res;
}
}
else
{
lean_object* v_vs_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; uint8_t v___x_1626_; 
v_vs_1622_ = lean_ctor_get(v_x_1588_, 0);
v___x_1623_ = lean_usize_to_nat(v_x_1589_);
v___x_1624_ = lean_array_get_size(v_vs_1622_);
v___x_1625_ = lean_box(0);
v___x_1626_ = lean_nat_dec_lt(v___x_1623_, v___x_1624_);
if (v___x_1626_ == 0)
{
uint8_t v_tag_1627_; 
lean_dec(v___x_1623_);
v_tag_1627_ = 0;
struct lean_results_1 _res = {v___x_1625_, v_tag_1627_};
return _res;
}
else
{
size_t v___x_1628_; size_t v___x_1629_; 
v___x_1628_ = lean_usize_of_nat(v___x_1623_);
lean_dec(v___x_1623_);
v___x_1629_ = lean_usize_of_nat(v___x_1624_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_vs_1622_, v___x_1628_, v___x_1629_, v___x_1625_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2___boxed(lean_object* v_x_1632_, lean_object* v_x_1633_, lean_object* v_x_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_){
_start:
{
size_t v_x_7381__boxed_1643_; size_t v_x_7382__boxed_1644_; lean_object* v_res_1645_; 
v_x_7381__boxed_1643_ = lean_unbox_usize(v_x_1633_);
lean_dec(v_x_1633_);
v_x_7382__boxed_1644_ = lean_unbox_usize(v_x_1634_);
lean_dec(v_x_1634_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v_x_1632_, v_x_7381__boxed_1643_, v_x_7382__boxed_1644_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_);
v_res_1645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1645_, 0, _res.v0);
}
lean_dec(v___y_1641_);
lean_dec_ref(v___y_1640_);
lean_dec(v___y_1639_);
lean_dec_ref(v___y_1638_);
lean_dec(v___y_1637_);
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
lean_dec_ref(v_x_1632_);
return v_res_1645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(lean_object* v_t_1646_, lean_object* v_start_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_){
_start:
{
lean_object* v___x_1656_; uint8_t v___x_1657_; 
v___x_1656_ = lean_unsigned_to_nat(0u);
v___x_1657_ = lean_nat_dec_eq(v_start_1647_, v___x_1656_);
if (v___x_1657_ == 0)
{
lean_object* v_root_1658_; lean_object* v_tail_1659_; size_t v_shift_1660_; lean_object* v_tailOff_1661_; uint8_t v___x_1662_; 
v_root_1658_ = lean_ctor_get(v_t_1646_, 0);
v_tail_1659_ = lean_ctor_get(v_t_1646_, 1);
v_shift_1660_ = lean_ctor_get_usize(v_t_1646_, 4);
v_tailOff_1661_ = lean_ctor_get(v_t_1646_, 3);
v___x_1662_ = lean_nat_dec_le(v_tailOff_1661_, v_start_1647_);
if (v___x_1662_ == 0)
{
size_t v___x_1663_; lean_object* v___y_1664_; uint8_t v___y_1665_; 
v___x_1663_ = lean_usize_of_nat(v_start_1647_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__2(v_root_1658_, v___x_1663_, v_shift_1660_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_);
v___y_1664_ = _res.v0;
v___y_1665_ = _res.v1;
}
if (v___y_1665_ == 0)
{
lean_object* v___x_1666_; lean_object* v___x_1667_; uint8_t v___x_1668_; 
lean_dec(v___y_1664_);
v___x_1666_ = lean_array_get_size(v_tail_1659_);
v___x_1667_ = lean_box(0);
v___x_1668_ = lean_nat_dec_lt(v___x_1656_, v___x_1666_);
if (v___x_1668_ == 0)
{
uint8_t v_tag_1669_; 
v_tag_1669_ = 0;
struct lean_results_1 _res = {v___x_1667_, v_tag_1669_};
return _res;
}
else
{
size_t v___x_1670_; size_t v___x_1671_; 
v___x_1670_ = ((size_t)0ULL);
v___x_1671_ = lean_usize_of_nat(v___x_1666_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1659_, v___x_1670_, v___x_1671_, v___x_1667_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_);
}
}
else
{
struct lean_results_1 _res = {v___y_1664_, v___y_1665_};
return _res;
}
}
else
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; uint8_t v___x_1677_; 
v___x_1674_ = lean_nat_sub(v_start_1647_, v_tailOff_1661_);
v___x_1675_ = lean_array_get_size(v_tail_1659_);
v___x_1676_ = lean_box(0);
v___x_1677_ = lean_nat_dec_lt(v___x_1674_, v___x_1675_);
if (v___x_1677_ == 0)
{
uint8_t v_tag_1678_; 
lean_dec(v___x_1674_);
v_tag_1678_ = 0;
struct lean_results_1 _res = {v___x_1676_, v_tag_1678_};
return _res;
}
else
{
size_t v___x_1679_; size_t v___x_1680_; 
v___x_1679_ = lean_usize_of_nat(v___x_1674_);
lean_dec(v___x_1674_);
v___x_1680_ = lean_usize_of_nat(v___x_1675_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__3(v_tail_1659_, v___x_1679_, v___x_1680_, v___x_1676_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_);
}
}
}
else
{
return l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1_spec__4(v_t_1646_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1___boxed(lean_object* v_t_1685_, lean_object* v_start_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
lean_object* v_res_1695_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(v_t_1685_, v_start_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
v_res_1695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1695_, 0, _res.v0);
}
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
lean_dec(v___y_1689_);
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v_start_1686_);
lean_dec_ref(v_t_1685_);
return v_res_1695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(lean_object* v_lctx_1696_, lean_object* v_start_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_){
_start:
{
lean_object* v_decls_1706_; 
v_decls_1706_ = lean_ctor_get(v_lctx_1696_, 1);
return l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1_spec__1(v_decls_1706_, v_start_1697_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_);
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1___boxed(lean_object* v_lctx_1709_, lean_object* v_start_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_){
_start:
{
lean_object* v_res_1719_; 
{
struct lean_results_1 _res = l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(v_lctx_1709_, v_start_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_);
v_res_1719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1719_, 0, _res.v0);
}
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
lean_dec(v___y_1713_);
lean_dec(v___y_1712_);
lean_dec_ref(v___y_1711_);
lean_dec(v_start_1710_);
lean_dec_ref(v_lctx_1709_);
return v_res_1719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_initializeValueMap(lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_){
_start:
{
lean_object* v_lctx_1728_; lean_object* v___x_1729_; 
v_lctx_1728_ = lean_ctor_get(v_a_1723_, 2);
v___x_1729_ = lean_unsigned_to_nat(0u);
return l_Lean_LocalContext_forM___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__1(v_lctx_1728_, v___x_1729_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_initializeValueMap___boxed(lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_){
_start:
{
lean_object* v_res_1740_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_initializeValueMap(v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_, v_a_1737_, v_a_1738_);
v_res_1740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1740_, 0, _res.v0);
}
lean_dec(v_a_1738_);
lean_dec_ref(v_a_1737_);
lean_dec(v_a_1736_);
lean_dec_ref(v_a_1735_);
lean_dec(v_a_1734_);
lean_dec(v_a_1733_);
lean_dec_ref(v_a_1732_);
return v_res_1740_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_ExtractLets_containsLet(lean_object* v_e_1742_){
_start:
{
lean_object* v___f_1743_; lean_object* v___x_1744_; 
v___f_1743_ = ((lean_object*)(l_Lean_Meta_ExtractLets_containsLet___closed__0));
v___x_1744_ = lean_find_expr(v___f_1743_, v_e_1742_);
if (!lean_is_scalar(v___x_1744_))
{
uint8_t v___x_1746_; 
lean_dec_ref_known(v___x_1744_, 1);
v___x_1746_ = 1;
return v___x_1746_;
}
else
{
uint8_t v___x_1745_; 
v___x_1745_ = 0;
return v___x_1745_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_containsLet___boxed(lean_object* v_e_1747_){
_start:
{
uint8_t v_res_1748_; lean_object* v_r_1749_; 
v_res_1748_ = l_Lean_Meta_ExtractLets_containsLet(v_e_1747_);
lean_dec_ref(v_e_1747_);
v_r_1749_ = lean_box(v_res_1748_);
return v_r_1749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0(lean_object* v_k_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v_b_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_){
_start:
{
lean_object* v___x_1760_; 
lean_inc(v___y_1758_);
lean_inc_ref(v___y_1757_);
lean_inc(v___y_1756_);
lean_inc_ref(v___y_1755_);
lean_inc(v___y_1753_);
lean_inc(v___y_1752_);
lean_inc_ref(v___y_1751_);
v___x_1760_ = lean_apply_9(v_k_1750_, v_b_1754_, v___y_1751_, v___y_1752_, v___y_1753_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1760_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1760_);
lean_dec_ref(v___x_1760_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed(lean_object* v_k_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v_b_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
lean_object* v_res_1771_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0(v_k_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v_b_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_);
v_res_1771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1771_, 0, _res.v0);
}
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
lean_dec(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec(v___y_1764_);
lean_dec(v___y_1763_);
lean_dec_ref(v___y_1762_);
return v_res_1771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(lean_object* v_name_1772_, uint8_t v_bi_1773_, lean_object* v_type_1774_, lean_object* v_k_1775_, uint8_t v_kind_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_){
_start:
{
lean_object* v___f_1785_; lean_object* v___y_1786_; uint8_t v___y_1787_; 
lean_inc(v___y_1779_);
lean_inc(v___y_1778_);
lean_inc_ref(v___y_1777_);
v___f_1785_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1785_, 0, v_k_1775_);
lean_closure_set(v___f_1785_, 1, v___y_1777_);
lean_closure_set(v___f_1785_, 2, v___y_1778_);
lean_closure_set(v___f_1785_, 3, v___y_1779_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1772_, v_bi_1773_, v_type_1774_, v___f_1785_, v_kind_1776_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_);
v___y_1786_ = _res.v0;
v___y_1787_ = _res.v1;
}
if (v___y_1787_ == 0)
{
struct lean_results_1 _res = {v___y_1786_, v___y_1787_};
return _res;
}
else
{
uint8_t v_tag_1788_; 
v_tag_1788_ = 1;
struct lean_results_1 _res = {v___y_1786_, v_tag_1788_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___boxed(lean_object* v_name_1789_, lean_object* v_bi_1790_, lean_object* v_type_1791_, lean_object* v_k_1792_, lean_object* v_kind_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_){
_start:
{
uint8_t v_bi_boxed_1802_; uint8_t v_kind_boxed_1803_; lean_object* v_res_1804_; 
v_bi_boxed_1802_ = lean_unbox(v_bi_1790_);
v_kind_boxed_1803_ = lean_unbox(v_kind_1793_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_name_1789_, v_bi_boxed_1802_, v_type_1791_, v_k_1792_, v_kind_boxed_1803_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_);
v_res_1804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1804_, 0, _res.v0);
}
lean_dec(v___y_1800_);
lean_dec_ref(v___y_1799_);
lean_dec(v___y_1798_);
lean_dec_ref(v___y_1797_);
lean_dec(v___y_1796_);
lean_dec(v___y_1795_);
lean_dec_ref(v___y_1794_);
return v_res_1804_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0(lean_object* v_00_u03b1_1805_, lean_object* v_name_1806_, uint8_t v_bi_1807_, lean_object* v_type_1808_, lean_object* v_k_1809_, uint8_t v_kind_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_name_1806_, v_bi_1807_, v_type_1808_, v_k_1809_, v_kind_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___boxed(lean_object* v_00_u03b1_1821_, lean_object* v_name_1822_, lean_object* v_bi_1823_, lean_object* v_type_1824_, lean_object* v_k_1825_, lean_object* v_kind_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_){
_start:
{
uint8_t v_bi_boxed_1835_; uint8_t v_kind_boxed_1836_; lean_object* v_res_1837_; 
v_bi_boxed_1835_ = lean_unbox(v_bi_1823_);
v_kind_boxed_1836_ = lean_unbox(v_kind_1826_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0(v_00_u03b1_1821_, v_name_1822_, v_bi_boxed_1835_, v_type_1824_, v_k_1825_, v_kind_boxed_1836_, v___y_1827_, v___y_1828_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
v_res_1837_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1837_, 0, _res.v0);
}
lean_dec(v___y_1833_);
lean_dec_ref(v___y_1832_);
lean_dec(v___y_1831_);
lean_dec_ref(v___y_1830_);
lean_dec(v___y_1829_);
lean_dec(v___y_1828_);
lean_dec_ref(v___y_1827_);
return v_res_1837_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extractCore___lam__4(uint8_t v_types_1838_, lean_object* v_e_1839_, lean_object* v___f_1840_, lean_object* v_____r_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_){
_start:
{
if (v_types_1838_ == 0)
{
lean_object* v___y_1850_; uint8_t v___y_1851_; 
lean_inc_ref(v_e_1839_);
{
struct lean_results_1 _res = l_Lean_Meta_isType(v_e_1839_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_);
v___y_1850_ = _res.v0;
v___y_1851_ = _res.v1;
}
if (v___y_1851_ == 0)
{
uint8_t v___x_1852_; 
v___x_1852_ = lean_unbox(v___y_1850_);
lean_dec(v___y_1850_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1853_; lean_object* v___x_1854_; 
lean_dec_ref(v_e_1839_);
v___x_1853_ = lean_box(0);
lean_inc(v___y_1848_);
lean_inc_ref(v___y_1847_);
lean_inc(v___y_1846_);
lean_inc_ref(v___y_1845_);
lean_inc(v___y_1844_);
lean_inc(v___y_1843_);
lean_inc_ref(v___y_1842_);
v___x_1854_ = lean_apply_9(v___f_1840_, v___x_1853_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1854_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1854_);
lean_dec_ref(v___x_1854_);
return _res;
}
else
{
uint8_t v_tag_1855_; 
lean_dec_ref(v___f_1840_);
v_tag_1855_ = 0;
struct lean_results_1 _res = {v_e_1839_, v_tag_1855_};
return _res;
}
}
else
{
uint8_t v_tag_1856_; 
lean_dec_ref(v___f_1840_);
lean_dec_ref(v_e_1839_);
v_tag_1856_ = 1;
struct lean_results_1 _res = {v___y_1850_, v_tag_1856_};
return _res;
}
}
else
{
lean_object* v___x_1857_; lean_object* v___x_1858_; 
lean_dec_ref(v_e_1839_);
v___x_1857_ = lean_box(0);
lean_inc(v___y_1848_);
lean_inc_ref(v___y_1847_);
lean_inc(v___y_1846_);
lean_inc_ref(v___y_1845_);
lean_inc(v___y_1844_);
lean_inc(v___y_1843_);
lean_inc_ref(v___y_1842_);
v___x_1858_ = lean_apply_9(v___f_1840_, v___x_1857_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1858_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1858_);
lean_dec_ref(v___x_1858_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__4___boxed(lean_object* v_types_1859_, lean_object* v_e_1860_, lean_object* v___f_1861_, lean_object* v_____r_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_){
_start:
{
uint8_t v_types_boxed_1871_; lean_object* v_res_1872_; 
v_types_boxed_1871_ = lean_unbox(v_types_1859_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore___lam__4(v_types_boxed_1871_, v_e_1860_, v___f_1861_, v_____r_1862_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_);
v_res_1872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1872_, 0, _res.v0);
}
lean_dec(v___y_1869_);
lean_dec_ref(v___y_1868_);
lean_dec(v___y_1867_);
lean_dec_ref(v___y_1866_);
lean_dec(v___y_1865_);
lean_dec(v___y_1864_);
lean_dec_ref(v___y_1863_);
return v_res_1872_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0(uint8_t v___y_1873_, uint8_t v___y_1874_){
_start:
{
if (v___y_1874_ == 0)
{
if (v___y_1873_ == 0)
{
uint8_t v___x_1875_; 
v___x_1875_ = 1;
return v___x_1875_;
}
else
{
return v___y_1874_;
}
}
else
{
return v___y_1873_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0___boxed(lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
uint8_t v___y_37380__boxed_1878_; uint8_t v___y_37381__boxed_1879_; uint8_t v_res_1880_; lean_object* v_r_1881_; 
v___y_37380__boxed_1878_ = lean_unbox(v___y_1876_);
v___y_37381__boxed_1879_ = lean_unbox(v___y_1877_);
v_res_1880_ = l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0(v___y_37380__boxed_1878_, v___y_37381__boxed_1879_);
v_r_1881_ = lean_box(v_res_1880_);
return v_r_1881_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1882_; 
v___x_1882_ = l_instMonadEIO___redArg();
return v___x_1882_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(lean_object* v_msg_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_){
_start:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v_toApplicative_1902_; lean_object* v___x_1904_; uint8_t v_isShared_1905_; uint8_t v_isSharedCheck_1973_; 
v___x_1899_ = lean_box(0);
v___x_1900_ = lean_obj_once(&l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0, &l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0_once, _init_l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__0);
v___x_1901_ = l_StateRefT_x27_instMonad___redArg(v___x_1900_);
v_toApplicative_1902_ = lean_ctor_get(v___x_1901_, 0);
v_isSharedCheck_1973_ = !lean_is_exclusive(v___x_1901_);
if (v_isSharedCheck_1973_ == 0)
{
lean_object* v_unused_1974_; 
v_unused_1974_ = lean_ctor_get(v___x_1901_, 1);
lean_dec(v_unused_1974_);
v___x_1904_ = v___x_1901_;
v_isShared_1905_ = v_isSharedCheck_1973_;
goto v_resetjp_1903_;
}
else
{
lean_inc(v_toApplicative_1902_);
lean_dec(v___x_1901_);
v___x_1904_ = lean_box(0);
v_isShared_1905_ = v_isSharedCheck_1973_;
goto v_resetjp_1903_;
}
v_resetjp_1903_:
{
lean_object* v_toFunctor_1906_; lean_object* v_toSeq_1907_; lean_object* v_toSeqLeft_1908_; lean_object* v_toSeqRight_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1971_; 
v_toFunctor_1906_ = lean_ctor_get(v_toApplicative_1902_, 0);
v_toSeq_1907_ = lean_ctor_get(v_toApplicative_1902_, 2);
v_toSeqLeft_1908_ = lean_ctor_get(v_toApplicative_1902_, 3);
v_toSeqRight_1909_ = lean_ctor_get(v_toApplicative_1902_, 4);
v_isSharedCheck_1971_ = !lean_is_exclusive(v_toApplicative_1902_);
if (v_isSharedCheck_1971_ == 0)
{
lean_object* v_unused_1972_; 
v_unused_1972_ = lean_ctor_get(v_toApplicative_1902_, 1);
lean_dec(v_unused_1972_);
v___x_1911_ = v_toApplicative_1902_;
v_isShared_1912_ = v_isSharedCheck_1971_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_toSeqRight_1909_);
lean_inc(v_toSeqLeft_1908_);
lean_inc(v_toSeq_1907_);
lean_inc(v_toFunctor_1906_);
lean_dec(v_toApplicative_1902_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1971_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v___f_1913_; lean_object* v___f_1914_; lean_object* v___f_1915_; lean_object* v___f_1916_; lean_object* v___x_1917_; lean_object* v___f_1918_; lean_object* v___f_1919_; lean_object* v___f_1920_; lean_object* v___x_1922_; 
v___f_1913_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__1));
v___f_1914_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__2));
lean_inc_ref(v_toFunctor_1906_);
v___f_1915_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1915_, 0, v_toFunctor_1906_);
v___f_1916_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1916_, 0, v_toFunctor_1906_);
v___x_1917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1917_, 0, v___f_1915_);
lean_ctor_set(v___x_1917_, 1, v___f_1916_);
v___f_1918_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1918_, 0, v_toSeqRight_1909_);
v___f_1919_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1919_, 0, v_toSeqLeft_1908_);
v___f_1920_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1920_, 0, v_toSeq_1907_);
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 4, v___f_1918_);
lean_ctor_set(v___x_1911_, 3, v___f_1919_);
lean_ctor_set(v___x_1911_, 2, v___f_1920_);
lean_ctor_set(v___x_1911_, 1, v___f_1913_);
lean_ctor_set(v___x_1911_, 0, v___x_1917_);
v___x_1922_ = v___x_1911_;
goto v_reusejp_1921_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v___x_1917_);
lean_ctor_set(v_reuseFailAlloc_1970_, 1, v___f_1913_);
lean_ctor_set(v_reuseFailAlloc_1970_, 2, v___f_1920_);
lean_ctor_set(v_reuseFailAlloc_1970_, 3, v___f_1919_);
lean_ctor_set(v_reuseFailAlloc_1970_, 4, v___f_1918_);
v___x_1922_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1921_;
}
v_reusejp_1921_:
{
lean_object* v___x_1924_; 
if (v_isShared_1905_ == 0)
{
lean_ctor_set(v___x_1904_, 1, v___f_1914_);
lean_ctor_set(v___x_1904_, 0, v___x_1922_);
v___x_1924_ = v___x_1904_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1969_; 
v_reuseFailAlloc_1969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1969_, 0, v___x_1922_);
lean_ctor_set(v_reuseFailAlloc_1969_, 1, v___f_1914_);
v___x_1924_ = v_reuseFailAlloc_1969_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
lean_object* v___x_1925_; lean_object* v_toApplicative_1926_; lean_object* v___x_1928_; uint8_t v_isShared_1929_; uint8_t v_isSharedCheck_1967_; 
v___x_1925_ = l_StateRefT_x27_instMonad___redArg(v___x_1924_);
v_toApplicative_1926_ = lean_ctor_get(v___x_1925_, 0);
v_isSharedCheck_1967_ = !lean_is_exclusive(v___x_1925_);
if (v_isSharedCheck_1967_ == 0)
{
lean_object* v_unused_1968_; 
v_unused_1968_ = lean_ctor_get(v___x_1925_, 1);
lean_dec(v_unused_1968_);
v___x_1928_ = v___x_1925_;
v_isShared_1929_ = v_isSharedCheck_1967_;
goto v_resetjp_1927_;
}
else
{
lean_inc(v_toApplicative_1926_);
lean_dec(v___x_1925_);
v___x_1928_ = lean_box(0);
v_isShared_1929_ = v_isSharedCheck_1967_;
goto v_resetjp_1927_;
}
v_resetjp_1927_:
{
lean_object* v_toFunctor_1930_; lean_object* v_toSeq_1931_; lean_object* v_toSeqLeft_1932_; lean_object* v_toSeqRight_1933_; lean_object* v___x_1935_; uint8_t v_isShared_1936_; uint8_t v_isSharedCheck_1965_; 
v_toFunctor_1930_ = lean_ctor_get(v_toApplicative_1926_, 0);
v_toSeq_1931_ = lean_ctor_get(v_toApplicative_1926_, 2);
v_toSeqLeft_1932_ = lean_ctor_get(v_toApplicative_1926_, 3);
v_toSeqRight_1933_ = lean_ctor_get(v_toApplicative_1926_, 4);
v_isSharedCheck_1965_ = !lean_is_exclusive(v_toApplicative_1926_);
if (v_isSharedCheck_1965_ == 0)
{
lean_object* v_unused_1966_; 
v_unused_1966_ = lean_ctor_get(v_toApplicative_1926_, 1);
lean_dec(v_unused_1966_);
v___x_1935_ = v_toApplicative_1926_;
v_isShared_1936_ = v_isSharedCheck_1965_;
goto v_resetjp_1934_;
}
else
{
lean_inc(v_toSeqRight_1933_);
lean_inc(v_toSeqLeft_1932_);
lean_inc(v_toSeq_1931_);
lean_inc(v_toFunctor_1930_);
lean_dec(v_toApplicative_1926_);
v___x_1935_ = lean_box(0);
v_isShared_1936_ = v_isSharedCheck_1965_;
goto v_resetjp_1934_;
}
v_resetjp_1934_:
{
lean_object* v___f_1937_; lean_object* v___f_1938_; lean_object* v___x_1939_; lean_object* v___f_1940_; lean_object* v___f_1941_; lean_object* v___x_1942_; lean_object* v___f_1943_; lean_object* v___f_1944_; lean_object* v___f_1945_; lean_object* v___f_1946_; lean_object* v___f_1947_; lean_object* v___x_1948_; lean_object* v___f_1949_; lean_object* v___f_1950_; lean_object* v___f_1951_; lean_object* v___x_1953_; 
v___f_1937_ = lean_alloc_closure((void*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___lam__0___boxed), 2, 0);
v___f_1938_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1938_, 0, v___f_1937_);
v___x_1939_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__3));
v___f_1940_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_1940_, 0, v___f_1938_);
lean_closure_set(v___f_1940_, 1, v___x_1939_);
v___f_1941_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__4));
v___x_1942_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__5));
v___f_1943_ = lean_alloc_closure((void*)(l_instHashableProd___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1943_, 0, v___f_1941_);
lean_closure_set(v___f_1943_, 1, v___x_1942_);
v___f_1944_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__6));
v___f_1945_ = ((lean_object*)(l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___closed__7));
lean_inc_ref(v_toFunctor_1930_);
v___f_1946_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1946_, 0, v_toFunctor_1930_);
v___f_1947_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1947_, 0, v_toFunctor_1930_);
v___x_1948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1948_, 0, v___f_1946_);
lean_ctor_set(v___x_1948_, 1, v___f_1947_);
v___f_1949_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1949_, 0, v_toSeqRight_1933_);
v___f_1950_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1950_, 0, v_toSeqLeft_1932_);
v___f_1951_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1951_, 0, v_toSeq_1931_);
if (v_isShared_1936_ == 0)
{
lean_ctor_set(v___x_1935_, 4, v___f_1949_);
lean_ctor_set(v___x_1935_, 3, v___f_1950_);
lean_ctor_set(v___x_1935_, 2, v___f_1951_);
lean_ctor_set(v___x_1935_, 1, v___f_1944_);
lean_ctor_set(v___x_1935_, 0, v___x_1948_);
v___x_1953_ = v___x_1935_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1964_; 
v_reuseFailAlloc_1964_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1964_, 0, v___x_1948_);
lean_ctor_set(v_reuseFailAlloc_1964_, 1, v___f_1944_);
lean_ctor_set(v_reuseFailAlloc_1964_, 2, v___f_1951_);
lean_ctor_set(v_reuseFailAlloc_1964_, 3, v___f_1950_);
lean_ctor_set(v_reuseFailAlloc_1964_, 4, v___f_1949_);
v___x_1953_ = v_reuseFailAlloc_1964_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
lean_object* v___x_1955_; 
if (v_isShared_1929_ == 0)
{
lean_ctor_set(v___x_1928_, 1, v___f_1945_);
lean_ctor_set(v___x_1928_, 0, v___x_1953_);
v___x_1955_ = v___x_1928_;
goto v_reusejp_1954_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v___x_1953_);
lean_ctor_set(v_reuseFailAlloc_1963_, 1, v___f_1945_);
v___x_1955_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1954_;
}
v_reusejp_1954_:
{
lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___f_1960_; lean_object* v___x_34642__overap_1961_; lean_object* v___x_1962_; 
v___x_1956_ = l_StateRefT_x27_instMonad___redArg(v___x_1955_);
v___x_1957_ = l_Lean_MonadCacheT_instMonad___redArg(v___x_1899_, v___f_1940_, v___f_1943_, v___x_1956_);
v___x_1958_ = l_Lean_instInhabitedExpr;
v___x_1959_ = l_instInhabitedOfMonad___redArg(v___x_1957_, v___x_1958_);
v___f_1960_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1960_, 0, v___x_1959_);
v___x_34642__overap_1961_ = lean_panic_fn_borrowed(v___f_1960_, v_msg_1890_);
lean_dec_ref(v___f_1960_);
lean_inc(v___y_1897_);
lean_inc_ref(v___y_1896_);
lean_inc(v___y_1895_);
lean_inc_ref(v___y_1894_);
lean_inc(v___y_1893_);
lean_inc(v___y_1892_);
lean_inc_ref(v___y_1891_);
v___x_1962_ = lean_apply_8(v___x_34642__overap_1961_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_, v___y_1896_, v___y_1897_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1962_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1962_);
lean_dec_ref(v___x_1962_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4___boxed(lean_object* v_msg_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_){
_start:
{
lean_object* v_res_1984_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(v_msg_1975_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_);
v_res_1984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1984_, 0, _res.v0);
}
lean_dec(v___y_1982_);
lean_dec_ref(v___y_1981_);
lean_dec(v___y_1980_);
lean_dec_ref(v___y_1979_);
lean_dec(v___y_1978_);
lean_dec(v___y_1977_);
lean_dec_ref(v___y_1976_);
return v_res_1984_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0(lean_object* v_binderType_1985_, lean_object* v_binderName_1986_, uint8_t v_binderInfo_1987_, lean_object* v_body_1988_, lean_object* v_e_1989_, lean_object* v_t_1990_, lean_object* v_b_1991_){
_start:
{
size_t v___x_1992_; size_t v___x_1993_; uint8_t v___x_1994_; 
v___x_1992_ = lean_ptr_addr(v_binderType_1985_);
v___x_1993_ = lean_ptr_addr(v_t_1990_);
v___x_1994_ = lean_usize_dec_eq(v___x_1992_, v___x_1993_);
if (v___x_1994_ == 0)
{
lean_object* v___x_1995_; 
v___x_1995_ = l_Lean_Expr_lam___override(v_binderName_1986_, v_t_1990_, v_b_1991_, v_binderInfo_1987_);
return v___x_1995_;
}
else
{
size_t v___x_1996_; size_t v___x_1997_; uint8_t v___x_1998_; 
v___x_1996_ = lean_ptr_addr(v_body_1988_);
v___x_1997_ = lean_ptr_addr(v_b_1991_);
v___x_1998_ = lean_usize_dec_eq(v___x_1996_, v___x_1997_);
if (v___x_1998_ == 0)
{
lean_object* v___x_1999_; 
v___x_1999_ = l_Lean_Expr_lam___override(v_binderName_1986_, v_t_1990_, v_b_1991_, v_binderInfo_1987_);
return v___x_1999_;
}
else
{
uint8_t v___x_2000_; 
v___x_2000_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1987_, v_binderInfo_1987_);
if (v___x_2000_ == 0)
{
lean_object* v___x_2001_; 
v___x_2001_ = l_Lean_Expr_lam___override(v_binderName_1986_, v_t_1990_, v_b_1991_, v_binderInfo_1987_);
return v___x_2001_;
}
else
{
lean_dec_ref(v_b_1991_);
lean_dec_ref(v_t_1990_);
lean_dec(v_binderName_1986_);
lean_inc_ref(v_e_1989_);
return v_e_1989_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__0___boxed(lean_object* v_binderType_2002_, lean_object* v_binderName_2003_, lean_object* v_binderInfo_2004_, lean_object* v_body_2005_, lean_object* v_e_2006_, lean_object* v_t_2007_, lean_object* v_b_2008_){
_start:
{
uint8_t v_binderInfo_37568__boxed_2009_; lean_object* v_res_2010_; 
v_binderInfo_37568__boxed_2009_ = lean_unbox(v_binderInfo_2004_);
v_res_2010_ = l_Lean_Meta_ExtractLets_extractCore___lam__0(v_binderType_2002_, v_binderName_2003_, v_binderInfo_37568__boxed_2009_, v_body_2005_, v_e_2006_, v_t_2007_, v_b_2008_);
lean_dec_ref(v_e_2006_);
lean_dec_ref(v_body_2005_);
lean_dec_ref(v_binderType_2002_);
return v_res_2010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1(lean_object* v_binderType_2011_, lean_object* v_binderName_2012_, uint8_t v_binderInfo_2013_, lean_object* v_body_2014_, lean_object* v_e_2015_, lean_object* v_t_2016_, lean_object* v_b_2017_){
_start:
{
size_t v___x_2018_; size_t v___x_2019_; uint8_t v___x_2020_; 
v___x_2018_ = lean_ptr_addr(v_binderType_2011_);
v___x_2019_ = lean_ptr_addr(v_t_2016_);
v___x_2020_ = lean_usize_dec_eq(v___x_2018_, v___x_2019_);
if (v___x_2020_ == 0)
{
lean_object* v___x_2021_; 
v___x_2021_ = l_Lean_Expr_forallE___override(v_binderName_2012_, v_t_2016_, v_b_2017_, v_binderInfo_2013_);
return v___x_2021_;
}
else
{
size_t v___x_2022_; size_t v___x_2023_; uint8_t v___x_2024_; 
v___x_2022_ = lean_ptr_addr(v_body_2014_);
v___x_2023_ = lean_ptr_addr(v_b_2017_);
v___x_2024_ = lean_usize_dec_eq(v___x_2022_, v___x_2023_);
if (v___x_2024_ == 0)
{
lean_object* v___x_2025_; 
v___x_2025_ = l_Lean_Expr_forallE___override(v_binderName_2012_, v_t_2016_, v_b_2017_, v_binderInfo_2013_);
return v___x_2025_;
}
else
{
uint8_t v___x_2026_; 
v___x_2026_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2013_, v_binderInfo_2013_);
if (v___x_2026_ == 0)
{
lean_object* v___x_2027_; 
v___x_2027_ = l_Lean_Expr_forallE___override(v_binderName_2012_, v_t_2016_, v_b_2017_, v_binderInfo_2013_);
return v___x_2027_;
}
else
{
lean_dec_ref(v_b_2017_);
lean_dec_ref(v_t_2016_);
lean_dec(v_binderName_2012_);
lean_inc_ref(v_e_2015_);
return v_e_2015_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__1___boxed(lean_object* v_binderType_2028_, lean_object* v_binderName_2029_, lean_object* v_binderInfo_2030_, lean_object* v_body_2031_, lean_object* v_e_2032_, lean_object* v_t_2033_, lean_object* v_b_2034_){
_start:
{
uint8_t v_binderInfo_37600__boxed_2035_; lean_object* v_res_2036_; 
v_binderInfo_37600__boxed_2035_ = lean_unbox(v_binderInfo_2030_);
v_res_2036_ = l_Lean_Meta_ExtractLets_extractCore___lam__1(v_binderType_2028_, v_binderName_2029_, v_binderInfo_37600__boxed_2035_, v_body_2031_, v_e_2032_, v_t_2033_, v_b_2034_);
lean_dec_ref(v_e_2032_);
lean_dec_ref(v_body_2031_);
lean_dec_ref(v_binderType_2028_);
return v_res_2036_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(lean_object* v_name_2037_, lean_object* v_type_2038_, lean_object* v_val_2039_, lean_object* v_k_2040_, uint8_t v_nondep_2041_, uint8_t v_kind_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_){
_start:
{
lean_object* v___f_2051_; lean_object* v___y_2052_; uint8_t v___y_2053_; 
lean_inc(v___y_2045_);
lean_inc(v___y_2044_);
lean_inc_ref(v___y_2043_);
v___f_2051_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_2051_, 0, v_k_2040_);
lean_closure_set(v___f_2051_, 1, v___y_2043_);
lean_closure_set(v___f_2051_, 2, v___y_2044_);
lean_closure_set(v___f_2051_, 3, v___y_2045_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_2037_, v_type_2038_, v_val_2039_, v___f_2051_, v_nondep_2041_, v_kind_2042_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_);
v___y_2052_ = _res.v0;
v___y_2053_ = _res.v1;
}
if (v___y_2053_ == 0)
{
struct lean_results_1 _res = {v___y_2052_, v___y_2053_};
return _res;
}
else
{
uint8_t v_tag_2054_; 
v_tag_2054_ = 1;
struct lean_results_1 _res = {v___y_2052_, v_tag_2054_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg___boxed(lean_object* v_name_2055_, lean_object* v_type_2056_, lean_object* v_val_2057_, lean_object* v_k_2058_, lean_object* v_nondep_2059_, lean_object* v_kind_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_){
_start:
{
uint8_t v_nondep_boxed_2069_; uint8_t v_kind_boxed_2070_; lean_object* v_res_2071_; 
v_nondep_boxed_2069_ = lean_unbox(v_nondep_2059_);
v_kind_boxed_2070_ = lean_unbox(v_kind_2060_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v_name_2055_, v_type_2056_, v_val_2057_, v_k_2058_, v_nondep_boxed_2069_, v_kind_boxed_2070_, v___y_2061_, v___y_2062_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_);
v_res_2071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2071_, 0, _res.v0);
}
lean_dec(v___y_2067_);
lean_dec_ref(v___y_2066_);
lean_dec(v___y_2065_);
lean_dec_ref(v___y_2064_);
lean_dec(v___y_2063_);
lean_dec(v___y_2062_);
lean_dec_ref(v___y_2061_);
return v_res_2071_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(lean_object* v_msg_2072_){
_start:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; 
v___x_2073_ = l_Lean_instInhabitedExpr;
v___x_2074_ = lean_panic_fn_borrowed(v___x_2073_, v_msg_2072_);
return v___x_2074_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(lean_object* v_a_2075_, lean_object* v_x_2076_){
_start:
{
if (!lean_is_scalar(v_x_2076_))
{
lean_object* v_key_2078_; lean_object* v_value_2079_; lean_object* v_tail_2080_; uint8_t v___x_2081_; 
v_key_2078_ = lean_ctor_get(v_x_2076_, 0);
v_value_2079_ = lean_ctor_get(v_x_2076_, 1);
v_tail_2080_ = lean_ctor_get(v_x_2076_, 2);
v___x_2081_ = l_Lean_ExprStructEq_beq(v_key_2078_, v_a_2075_);
if (v___x_2081_ == 0)
{
v_x_2076_ = v_tail_2080_;
goto _start;
}
else
{
lean_object* v___x_2083_; 
lean_inc(v_value_2079_);
v___x_2083_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2083_, 0, v_value_2079_);
return v___x_2083_;
}
}
else
{
lean_object* v___x_2077_; 
v___x_2077_ = lean_box(0);
return v___x_2077_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg___boxed(lean_object* v_a_2084_, lean_object* v_x_2085_){
_start:
{
lean_object* v_res_2086_; 
v_res_2086_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_2084_, v_x_2085_);
lean_dec(v_x_2085_);
lean_dec_ref(v_a_2084_);
return v_res_2086_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(lean_object* v_m_2087_, lean_object* v_a_2088_){
_start:
{
lean_object* v_buckets_2089_; lean_object* v___x_2090_; uint64_t v___x_2091_; uint64_t v___x_2092_; uint64_t v___x_2093_; uint64_t v_fold_2094_; uint64_t v___x_2095_; uint64_t v___x_2096_; uint64_t v___x_2097_; size_t v___x_2098_; size_t v___x_2099_; size_t v___x_2100_; size_t v___x_2101_; size_t v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; 
v_buckets_2089_ = lean_ctor_get(v_m_2087_, 1);
v___x_2090_ = lean_array_get_size(v_buckets_2089_);
v___x_2091_ = l_Lean_ExprStructEq_hash(v_a_2088_);
v___x_2092_ = 32ULL;
v___x_2093_ = lean_uint64_shift_right(v___x_2091_, v___x_2092_);
v_fold_2094_ = lean_uint64_xor(v___x_2091_, v___x_2093_);
v___x_2095_ = 16ULL;
v___x_2096_ = lean_uint64_shift_right(v_fold_2094_, v___x_2095_);
v___x_2097_ = lean_uint64_xor(v_fold_2094_, v___x_2096_);
v___x_2098_ = lean_uint64_to_usize(v___x_2097_);
v___x_2099_ = lean_usize_of_nat(v___x_2090_);
v___x_2100_ = ((size_t)1ULL);
v___x_2101_ = lean_usize_sub(v___x_2099_, v___x_2100_);
v___x_2102_ = lean_usize_land(v___x_2098_, v___x_2101_);
v___x_2103_ = lean_array_uget_borrowed(v_buckets_2089_, v___x_2102_);
v___x_2104_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_2088_, v___x_2103_);
return v___x_2104_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg___boxed(lean_object* v_m_2105_, lean_object* v_a_2106_){
_start:
{
lean_object* v_res_2107_; 
v_res_2107_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_m_2105_, v_a_2106_);
lean_dec_ref(v_a_2106_);
lean_dec_ref(v_m_2105_);
return v_res_2107_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(lean_object* v_a_2108_, lean_object* v_x_2109_){
_start:
{
if (!lean_is_scalar(v_x_2109_))
{
lean_object* v_key_2111_; lean_object* v_tail_2112_; lean_object* v_fst_2113_; lean_object* v_snd_2114_; lean_object* v_fst_2115_; lean_object* v_snd_2116_; uint8_t v___x_2120_; 
v_key_2111_ = lean_ctor_get(v_x_2109_, 0);
v_tail_2112_ = lean_ctor_get(v_x_2109_, 2);
v_fst_2113_ = lean_ctor_get(v_key_2111_, 0);
v_snd_2114_ = lean_ctor_get(v_key_2111_, 1);
v_fst_2115_ = lean_ctor_get(v_a_2108_, 0);
v_snd_2116_ = lean_ctor_get(v_a_2108_, 1);
v___x_2120_ = lean_unbox(v_fst_2115_);
if (v___x_2120_ == 0)
{
uint8_t v___x_2121_; 
v___x_2121_ = lean_unbox(v_fst_2113_);
if (v___x_2121_ == 0)
{
goto v___jp_2117_;
}
else
{
v_x_2109_ = v_tail_2112_;
goto _start;
}
}
else
{
uint8_t v___x_2123_; 
v___x_2123_ = lean_unbox(v_fst_2113_);
if (v___x_2123_ == 0)
{
v_x_2109_ = v_tail_2112_;
goto _start;
}
else
{
goto v___jp_2117_;
}
}
v___jp_2117_:
{
uint8_t v___x_2118_; 
v___x_2118_ = l_Lean_ExprStructEq_beq(v_snd_2114_, v_snd_2116_);
if (v___x_2118_ == 0)
{
v_x_2109_ = v_tail_2112_;
goto _start;
}
else
{
return v___x_2118_;
}
}
}
else
{
uint8_t v___x_2110_; 
v___x_2110_ = 0;
return v___x_2110_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg___boxed(lean_object* v_a_2125_, lean_object* v_x_2126_){
_start:
{
uint8_t v_res_2127_; lean_object* v_r_2128_; 
v_res_2127_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_2125_, v_x_2126_);
lean_dec(v_x_2126_);
lean_dec_ref(v_a_2125_);
v_r_2128_ = lean_box(v_res_2127_);
return v_r_2128_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(lean_object* v_a_2129_, lean_object* v_b_2130_, lean_object* v_x_2131_){
_start:
{
if (!lean_is_scalar(v_x_2131_))
{
lean_object* v_key_2132_; lean_object* v_value_2133_; lean_object* v_tail_2134_; lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2153_; 
v_key_2132_ = lean_ctor_get(v_x_2131_, 0);
v_value_2133_ = lean_ctor_get(v_x_2131_, 1);
v_tail_2134_ = lean_ctor_get(v_x_2131_, 2);
v_isSharedCheck_2153_ = !lean_is_exclusive(v_x_2131_);
if (v_isSharedCheck_2153_ == 0)
{
v___x_2136_ = v_x_2131_;
v_isShared_2137_ = v_isSharedCheck_2153_;
goto v_resetjp_2135_;
}
else
{
lean_inc(v_tail_2134_);
lean_inc(v_value_2133_);
lean_inc(v_key_2132_);
lean_dec(v_x_2131_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2153_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v_fst_2143_; lean_object* v_snd_2144_; lean_object* v_fst_2145_; lean_object* v_snd_2146_; uint8_t v___x_2150_; 
v_fst_2143_ = lean_ctor_get(v_key_2132_, 0);
v_snd_2144_ = lean_ctor_get(v_key_2132_, 1);
v_fst_2145_ = lean_ctor_get(v_a_2129_, 0);
v_snd_2146_ = lean_ctor_get(v_a_2129_, 1);
v___x_2150_ = lean_unbox(v_fst_2145_);
if (v___x_2150_ == 0)
{
uint8_t v___x_2151_; 
v___x_2151_ = lean_unbox(v_fst_2143_);
if (v___x_2151_ == 0)
{
goto v___jp_2147_;
}
else
{
goto v___jp_2138_;
}
}
else
{
uint8_t v___x_2152_; 
v___x_2152_ = lean_unbox(v_fst_2143_);
if (v___x_2152_ == 0)
{
goto v___jp_2138_;
}
else
{
goto v___jp_2147_;
}
}
v___jp_2138_:
{
lean_object* v___x_2139_; lean_object* v___x_2141_; 
v___x_2139_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_2129_, v_b_2130_, v_tail_2134_);
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 2, v___x_2139_);
v___x_2141_ = v___x_2136_;
goto v_reusejp_2140_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v_key_2132_);
lean_ctor_set(v_reuseFailAlloc_2142_, 1, v_value_2133_);
lean_ctor_set(v_reuseFailAlloc_2142_, 2, v___x_2139_);
v___x_2141_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2140_;
}
v_reusejp_2140_:
{
return v___x_2141_;
}
}
v___jp_2147_:
{
uint8_t v___x_2148_; 
v___x_2148_ = l_Lean_ExprStructEq_beq(v_snd_2144_, v_snd_2146_);
if (v___x_2148_ == 0)
{
goto v___jp_2138_;
}
else
{
lean_object* v___x_2149_; 
lean_del_object(v___x_2136_);
lean_dec(v_value_2133_);
lean_dec(v_key_2132_);
v___x_2149_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2149_, 0, v_a_2129_);
lean_ctor_set(v___x_2149_, 1, v_b_2130_);
lean_ctor_set(v___x_2149_, 2, v_tail_2134_);
return v___x_2149_;
}
}
}
}
else
{
lean_dec(v_b_2130_);
lean_dec_ref(v_a_2129_);
return v_x_2131_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(lean_object* v_x_2154_, lean_object* v_x_2155_){
_start:
{
if (!lean_is_scalar(v_x_2155_))
{
lean_object* v_key_2156_; lean_object* v_value_2157_; lean_object* v_tail_2158_; lean_object* v___x_2160_; uint8_t v_isShared_2161_; uint8_t v_isSharedCheck_2189_; 
v_key_2156_ = lean_ctor_get(v_x_2155_, 0);
v_value_2157_ = lean_ctor_get(v_x_2155_, 1);
v_tail_2158_ = lean_ctor_get(v_x_2155_, 2);
v_isSharedCheck_2189_ = !lean_is_exclusive(v_x_2155_);
if (v_isSharedCheck_2189_ == 0)
{
v___x_2160_ = v_x_2155_;
v_isShared_2161_ = v_isSharedCheck_2189_;
goto v_resetjp_2159_;
}
else
{
lean_inc(v_tail_2158_);
lean_inc(v_value_2157_);
lean_inc(v_key_2156_);
lean_dec(v_x_2155_);
v___x_2160_ = lean_box(0);
v_isShared_2161_ = v_isSharedCheck_2189_;
goto v_resetjp_2159_;
}
v_resetjp_2159_:
{
lean_object* v_fst_2162_; lean_object* v_snd_2163_; lean_object* v___x_2164_; uint64_t v___y_2166_; uint8_t v___x_2186_; 
v_fst_2162_ = lean_ctor_get(v_key_2156_, 0);
v_snd_2163_ = lean_ctor_get(v_key_2156_, 1);
v___x_2164_ = lean_array_get_size(v_x_2154_);
v___x_2186_ = lean_unbox(v_fst_2162_);
if (v___x_2186_ == 0)
{
uint64_t v___x_2187_; 
v___x_2187_ = 13ULL;
v___y_2166_ = v___x_2187_;
goto v___jp_2165_;
}
else
{
uint64_t v___x_2188_; 
v___x_2188_ = 11ULL;
v___y_2166_ = v___x_2188_;
goto v___jp_2165_;
}
v___jp_2165_:
{
uint64_t v___x_2167_; uint64_t v___x_2168_; uint64_t v___x_2169_; uint64_t v___x_2170_; uint64_t v_fold_2171_; uint64_t v___x_2172_; uint64_t v___x_2173_; uint64_t v___x_2174_; size_t v___x_2175_; size_t v___x_2176_; size_t v___x_2177_; size_t v___x_2178_; size_t v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2182_; 
v___x_2167_ = l_Lean_ExprStructEq_hash(v_snd_2163_);
v___x_2168_ = lean_uint64_mix_hash(v___y_2166_, v___x_2167_);
v___x_2169_ = 32ULL;
v___x_2170_ = lean_uint64_shift_right(v___x_2168_, v___x_2169_);
v_fold_2171_ = lean_uint64_xor(v___x_2168_, v___x_2170_);
v___x_2172_ = 16ULL;
v___x_2173_ = lean_uint64_shift_right(v_fold_2171_, v___x_2172_);
v___x_2174_ = lean_uint64_xor(v_fold_2171_, v___x_2173_);
v___x_2175_ = lean_uint64_to_usize(v___x_2174_);
v___x_2176_ = lean_usize_of_nat(v___x_2164_);
v___x_2177_ = ((size_t)1ULL);
v___x_2178_ = lean_usize_sub(v___x_2176_, v___x_2177_);
v___x_2179_ = lean_usize_land(v___x_2175_, v___x_2178_);
v___x_2180_ = lean_array_uget_borrowed(v_x_2154_, v___x_2179_);
lean_inc(v___x_2180_);
if (v_isShared_2161_ == 0)
{
lean_ctor_set(v___x_2160_, 2, v___x_2180_);
v___x_2182_ = v___x_2160_;
goto v_reusejp_2181_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v_key_2156_);
lean_ctor_set(v_reuseFailAlloc_2185_, 1, v_value_2157_);
lean_ctor_set(v_reuseFailAlloc_2185_, 2, v___x_2180_);
v___x_2182_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2181_;
}
v_reusejp_2181_:
{
lean_object* v___x_2183_; 
v___x_2183_ = lean_array_uset(v_x_2154_, v___x_2179_, v___x_2182_);
v_x_2154_ = v___x_2183_;
v_x_2155_ = v_tail_2158_;
goto _start;
}
}
}
}
else
{
return v_x_2154_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(lean_object* v_i_2190_, lean_object* v_source_2191_, lean_object* v_target_2192_){
_start:
{
lean_object* v___x_2193_; uint8_t v___x_2194_; 
v___x_2193_ = lean_array_get_size(v_source_2191_);
v___x_2194_ = lean_nat_dec_lt(v_i_2190_, v___x_2193_);
if (v___x_2194_ == 0)
{
lean_dec_ref(v_source_2191_);
lean_dec(v_i_2190_);
return v_target_2192_;
}
else
{
lean_object* v_xs_2195_; lean_object* v_es_2196_; lean_object* v___x_2197_; lean_object* v_source_2198_; lean_object* v_target_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; 
v_xs_2195_ = lean_ensure_exclusive_array(v_source_2191_);
v_es_2196_ = lean_array_fget_borrowed(v_xs_2195_, v_i_2190_);
v___x_2197_ = lean_box(0);
v_source_2198_ = lean_array_fset_exclusive_no_dec(v_xs_2195_, v_i_2190_, v___x_2197_);
v_target_2199_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(v_target_2192_, v_es_2196_);
v___x_2200_ = lean_unsigned_to_nat(1u);
v___x_2201_ = lean_nat_add(v_i_2190_, v___x_2200_);
lean_dec(v_i_2190_);
v_i_2190_ = v___x_2201_;
v_source_2191_ = v_source_2198_;
v_target_2192_ = v_target_2199_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(lean_object* v_data_2203_){
_start:
{
lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v_nbuckets_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; 
v___x_2204_ = lean_array_get_size(v_data_2203_);
v___x_2205_ = lean_unsigned_to_nat(2u);
v_nbuckets_2206_ = lean_nat_mul(v___x_2204_, v___x_2205_);
v___x_2207_ = lean_unsigned_to_nat(0u);
v___x_2208_ = lean_box(0);
v___x_2209_ = lean_mk_array(v_nbuckets_2206_, v___x_2208_);
v___x_2210_ = lean_array_propagate_mark(v_data_2203_, v___x_2209_);
v___x_2211_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(v___x_2207_, v_data_2203_, v___x_2210_);
return v___x_2211_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(lean_object* v_m_2212_, lean_object* v_a_2213_, lean_object* v_b_2214_){
_start:
{
lean_object* v_size_2215_; lean_object* v_buckets_2216_; lean_object* v___x_2218_; uint8_t v_isShared_2219_; uint8_t v_isSharedCheck_2267_; 
v_size_2215_ = lean_ctor_get(v_m_2212_, 0);
v_buckets_2216_ = lean_ctor_get(v_m_2212_, 1);
v_isSharedCheck_2267_ = !lean_is_exclusive(v_m_2212_);
if (v_isSharedCheck_2267_ == 0)
{
v___x_2218_ = v_m_2212_;
v_isShared_2219_ = v_isSharedCheck_2267_;
goto v_resetjp_2217_;
}
else
{
lean_inc(v_buckets_2216_);
lean_inc(v_size_2215_);
lean_dec(v_m_2212_);
v___x_2218_ = lean_box(0);
v_isShared_2219_ = v_isSharedCheck_2267_;
goto v_resetjp_2217_;
}
v_resetjp_2217_:
{
lean_object* v_fst_2220_; lean_object* v_snd_2221_; lean_object* v___x_2222_; uint64_t v___y_2224_; uint8_t v___x_2264_; 
v_fst_2220_ = lean_ctor_get(v_a_2213_, 0);
v_snd_2221_ = lean_ctor_get(v_a_2213_, 1);
v___x_2222_ = lean_array_get_size(v_buckets_2216_);
v___x_2264_ = lean_unbox(v_fst_2220_);
if (v___x_2264_ == 0)
{
uint64_t v___x_2265_; 
v___x_2265_ = 13ULL;
v___y_2224_ = v___x_2265_;
goto v___jp_2223_;
}
else
{
uint64_t v___x_2266_; 
v___x_2266_ = 11ULL;
v___y_2224_ = v___x_2266_;
goto v___jp_2223_;
}
v___jp_2223_:
{
uint64_t v___x_2225_; uint64_t v___x_2226_; uint64_t v___x_2227_; uint64_t v___x_2228_; uint64_t v_fold_2229_; uint64_t v___x_2230_; uint64_t v___x_2231_; uint64_t v___x_2232_; size_t v___x_2233_; size_t v___x_2234_; size_t v___x_2235_; size_t v___x_2236_; size_t v___x_2237_; lean_object* v_bkt_2238_; uint8_t v___x_2239_; 
v___x_2225_ = l_Lean_ExprStructEq_hash(v_snd_2221_);
v___x_2226_ = lean_uint64_mix_hash(v___y_2224_, v___x_2225_);
v___x_2227_ = 32ULL;
v___x_2228_ = lean_uint64_shift_right(v___x_2226_, v___x_2227_);
v_fold_2229_ = lean_uint64_xor(v___x_2226_, v___x_2228_);
v___x_2230_ = 16ULL;
v___x_2231_ = lean_uint64_shift_right(v_fold_2229_, v___x_2230_);
v___x_2232_ = lean_uint64_xor(v_fold_2229_, v___x_2231_);
v___x_2233_ = lean_uint64_to_usize(v___x_2232_);
v___x_2234_ = lean_usize_of_nat(v___x_2222_);
v___x_2235_ = ((size_t)1ULL);
v___x_2236_ = lean_usize_sub(v___x_2234_, v___x_2235_);
v___x_2237_ = lean_usize_land(v___x_2233_, v___x_2236_);
v_bkt_2238_ = lean_array_uget_borrowed(v_buckets_2216_, v___x_2237_);
v___x_2239_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_2213_, v_bkt_2238_);
if (v___x_2239_ == 0)
{
lean_object* v___x_2240_; lean_object* v_size_x27_2241_; lean_object* v___x_2242_; lean_object* v_buckets_x27_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; uint8_t v___x_2249_; 
v___x_2240_ = lean_unsigned_to_nat(1u);
v_size_x27_2241_ = lean_nat_add(v_size_2215_, v___x_2240_);
lean_dec(v_size_2215_);
lean_inc(v_bkt_2238_);
v___x_2242_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2242_, 0, v_a_2213_);
lean_ctor_set(v___x_2242_, 1, v_b_2214_);
lean_ctor_set(v___x_2242_, 2, v_bkt_2238_);
v_buckets_x27_2243_ = lean_array_uset(v_buckets_2216_, v___x_2237_, v___x_2242_);
v___x_2244_ = lean_unsigned_to_nat(4u);
v___x_2245_ = lean_nat_mul(v_size_x27_2241_, v___x_2244_);
v___x_2246_ = lean_unsigned_to_nat(3u);
v___x_2247_ = lean_nat_div(v___x_2245_, v___x_2246_);
lean_dec(v___x_2245_);
v___x_2248_ = lean_array_get_size(v_buckets_x27_2243_);
v___x_2249_ = lean_nat_dec_le(v___x_2247_, v___x_2248_);
lean_dec(v___x_2247_);
if (v___x_2249_ == 0)
{
lean_object* v_val_2250_; lean_object* v___x_2252_; 
v_val_2250_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(v_buckets_x27_2243_);
if (v_isShared_2219_ == 0)
{
lean_ctor_set(v___x_2218_, 1, v_val_2250_);
lean_ctor_set(v___x_2218_, 0, v_size_x27_2241_);
v___x_2252_ = v___x_2218_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v_size_x27_2241_);
lean_ctor_set(v_reuseFailAlloc_2253_, 1, v_val_2250_);
v___x_2252_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2251_;
}
v_reusejp_2251_:
{
return v___x_2252_;
}
}
else
{
lean_object* v___x_2255_; 
if (v_isShared_2219_ == 0)
{
lean_ctor_set(v___x_2218_, 1, v_buckets_x27_2243_);
lean_ctor_set(v___x_2218_, 0, v_size_x27_2241_);
v___x_2255_ = v___x_2218_;
goto v_reusejp_2254_;
}
else
{
lean_object* v_reuseFailAlloc_2256_; 
v_reuseFailAlloc_2256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2256_, 0, v_size_x27_2241_);
lean_ctor_set(v_reuseFailAlloc_2256_, 1, v_buckets_x27_2243_);
v___x_2255_ = v_reuseFailAlloc_2256_;
goto v_reusejp_2254_;
}
v_reusejp_2254_:
{
return v___x_2255_;
}
}
}
else
{
lean_object* v___x_2257_; lean_object* v_buckets_x27_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2262_; 
lean_inc(v_bkt_2238_);
v___x_2257_ = lean_box(0);
v_buckets_x27_2258_ = lean_array_uset(v_buckets_2216_, v___x_2237_, v___x_2257_);
v___x_2259_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_2213_, v_b_2214_, v_bkt_2238_);
v___x_2260_ = lean_array_uset(v_buckets_x27_2258_, v___x_2237_, v___x_2259_);
if (v_isShared_2219_ == 0)
{
lean_ctor_set(v___x_2218_, 1, v___x_2260_);
v___x_2262_ = v___x_2218_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v_size_2215_);
lean_ctor_set(v_reuseFailAlloc_2263_, 1, v___x_2260_);
v___x_2262_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
return v___x_2262_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(lean_object* v_a_2268_, lean_object* v_x_2269_){
_start:
{
if (!lean_is_scalar(v_x_2269_))
{
lean_object* v_key_2271_; lean_object* v_value_2272_; lean_object* v_tail_2273_; lean_object* v_fst_2274_; lean_object* v_snd_2275_; lean_object* v_fst_2276_; lean_object* v_snd_2277_; uint8_t v___x_2282_; 
v_key_2271_ = lean_ctor_get(v_x_2269_, 0);
v_value_2272_ = lean_ctor_get(v_x_2269_, 1);
v_tail_2273_ = lean_ctor_get(v_x_2269_, 2);
v_fst_2274_ = lean_ctor_get(v_key_2271_, 0);
v_snd_2275_ = lean_ctor_get(v_key_2271_, 1);
v_fst_2276_ = lean_ctor_get(v_a_2268_, 0);
v_snd_2277_ = lean_ctor_get(v_a_2268_, 1);
v___x_2282_ = lean_unbox(v_fst_2276_);
if (v___x_2282_ == 0)
{
uint8_t v___x_2283_; 
v___x_2283_ = lean_unbox(v_fst_2274_);
if (v___x_2283_ == 0)
{
goto v___jp_2278_;
}
else
{
v_x_2269_ = v_tail_2273_;
goto _start;
}
}
else
{
uint8_t v___x_2285_; 
v___x_2285_ = lean_unbox(v_fst_2274_);
if (v___x_2285_ == 0)
{
v_x_2269_ = v_tail_2273_;
goto _start;
}
else
{
goto v___jp_2278_;
}
}
v___jp_2278_:
{
uint8_t v___x_2279_; 
v___x_2279_ = l_Lean_ExprStructEq_beq(v_snd_2275_, v_snd_2277_);
if (v___x_2279_ == 0)
{
v_x_2269_ = v_tail_2273_;
goto _start;
}
else
{
lean_object* v___x_2281_; 
lean_inc(v_value_2272_);
v___x_2281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2281_, 0, v_value_2272_);
return v___x_2281_;
}
}
}
else
{
lean_object* v___x_2270_; 
v___x_2270_ = lean_box(0);
return v___x_2270_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg___boxed(lean_object* v_a_2287_, lean_object* v_x_2288_){
_start:
{
lean_object* v_res_2289_; 
v_res_2289_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_2287_, v_x_2288_);
lean_dec(v_x_2288_);
lean_dec_ref(v_a_2287_);
return v_res_2289_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(lean_object* v_m_2290_, lean_object* v_a_2291_){
_start:
{
lean_object* v_buckets_2292_; lean_object* v_fst_2293_; lean_object* v_snd_2294_; lean_object* v___x_2295_; uint64_t v___y_2297_; uint8_t v___x_2313_; 
v_buckets_2292_ = lean_ctor_get(v_m_2290_, 1);
v_fst_2293_ = lean_ctor_get(v_a_2291_, 0);
v_snd_2294_ = lean_ctor_get(v_a_2291_, 1);
v___x_2295_ = lean_array_get_size(v_buckets_2292_);
v___x_2313_ = lean_unbox(v_fst_2293_);
if (v___x_2313_ == 0)
{
uint64_t v___x_2314_; 
v___x_2314_ = 13ULL;
v___y_2297_ = v___x_2314_;
goto v___jp_2296_;
}
else
{
uint64_t v___x_2315_; 
v___x_2315_ = 11ULL;
v___y_2297_ = v___x_2315_;
goto v___jp_2296_;
}
v___jp_2296_:
{
uint64_t v___x_2298_; uint64_t v___x_2299_; uint64_t v___x_2300_; uint64_t v___x_2301_; uint64_t v_fold_2302_; uint64_t v___x_2303_; uint64_t v___x_2304_; uint64_t v___x_2305_; size_t v___x_2306_; size_t v___x_2307_; size_t v___x_2308_; size_t v___x_2309_; size_t v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2298_ = l_Lean_ExprStructEq_hash(v_snd_2294_);
v___x_2299_ = lean_uint64_mix_hash(v___y_2297_, v___x_2298_);
v___x_2300_ = 32ULL;
v___x_2301_ = lean_uint64_shift_right(v___x_2299_, v___x_2300_);
v_fold_2302_ = lean_uint64_xor(v___x_2299_, v___x_2301_);
v___x_2303_ = 16ULL;
v___x_2304_ = lean_uint64_shift_right(v_fold_2302_, v___x_2303_);
v___x_2305_ = lean_uint64_xor(v_fold_2302_, v___x_2304_);
v___x_2306_ = lean_uint64_to_usize(v___x_2305_);
v___x_2307_ = lean_usize_of_nat(v___x_2295_);
v___x_2308_ = ((size_t)1ULL);
v___x_2309_ = lean_usize_sub(v___x_2307_, v___x_2308_);
v___x_2310_ = lean_usize_land(v___x_2306_, v___x_2309_);
v___x_2311_ = lean_array_uget_borrowed(v_buckets_2292_, v___x_2310_);
v___x_2312_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_2291_, v___x_2311_);
return v___x_2312_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg___boxed(lean_object* v_m_2316_, lean_object* v_a_2317_){
_start:
{
lean_object* v_res_2318_; 
v_res_2318_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v_m_2316_, v_a_2317_);
lean_dec_ref(v_a_2317_);
lean_dec_ref(v_m_2316_);
return v_res_2318_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(lean_object* v_upperBound_2319_, lean_object* v_fst_2320_, lean_object* v_fvars_2321_, lean_object* v_a_2322_, lean_object* v_b_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_){
_start:
{
lean_object* v_a_2333_; uint8_t v___x_2338_; 
v___x_2338_ = lean_nat_dec_lt(v_a_2322_, v_upperBound_2319_);
if (v___x_2338_ == 0)
{
uint8_t v_tag_2339_; 
lean_dec(v_a_2322_);
lean_dec(v_fvars_2321_);
v_tag_2339_ = 0;
struct lean_results_1 _res = {v_b_2323_, v_tag_2339_};
return _res;
}
else
{
lean_object* v___x_2340_; lean_object* v___x_2341_; uint8_t v_binderInfo_2342_; uint8_t v___x_2343_; 
v___x_2340_ = l_Lean_Meta_instInhabitedExprParamInfo_default;
v___x_2341_ = lean_array_get_borrowed(v___x_2340_, v_fst_2320_, v_a_2322_);
v_binderInfo_2342_ = lean_ctor_get_uint8(v___x_2341_, sizeof(void*)*2);
v___x_2343_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_2342_);
if (v___x_2343_ == 0)
{
v_a_2333_ = v_b_2323_;
goto v___jp_2332_;
}
else
{
lean_object* v___x_2344_; uint8_t v___x_2345_; lean_object* v___x_2346_; lean_object* v___y_2347_; uint8_t v___y_2348_; 
v___x_2344_ = l_Lean_instInhabitedExpr;
v___x_2345_ = 0;
v___x_2346_ = lean_array_get_borrowed(v___x_2344_, v_b_2323_, v_a_2322_);
lean_inc(v___x_2346_);
lean_inc(v_fvars_2321_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2321_, v___x_2346_, v___x_2345_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_);
v___y_2347_ = _res.v0;
v___y_2348_ = _res.v1;
}
if (v___y_2348_ == 0)
{
lean_object* v___x_2349_; 
v___x_2349_ = lean_array_set(v_b_2323_, v_a_2322_, v___y_2347_);
v_a_2333_ = v___x_2349_;
goto v___jp_2332_;
}
else
{
uint8_t v_tag_2350_; 
lean_dec_ref(v_b_2323_);
lean_dec(v_a_2322_);
lean_dec(v_fvars_2321_);
v_tag_2350_ = 1;
struct lean_results_1 _res = {v___y_2347_, v_tag_2350_};
return _res;
}
}
}
v___jp_2332_:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; 
v___x_2334_ = lean_unsigned_to_nat(1u);
v___x_2335_ = lean_nat_add(v_a_2322_, v___x_2334_);
lean_dec(v_a_2322_);
v_a_2322_ = v___x_2335_;
v_b_2323_ = v_a_2333_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(lean_object* v_fvars_2351_, size_t v_sz_2352_, size_t v_i_2353_, lean_object* v_bs_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_){
_start:
{
uint8_t v___x_2363_; 
v___x_2363_ = lean_usize_dec_lt(v_i_2353_, v_sz_2352_);
if (v___x_2363_ == 0)
{
uint8_t v_tag_2364_; 
lean_dec(v_fvars_2351_);
v_tag_2364_ = 0;
struct lean_results_1 _res = {v_bs_2354_, v_tag_2364_};
return _res;
}
else
{
uint8_t v___x_2365_; lean_object* v_v_2366_; lean_object* v___x_2367_; lean_object* v_bs_x27_2368_; lean_object* v___y_2369_; uint8_t v___y_2370_; 
v___x_2365_ = 0;
v_v_2366_ = lean_array_uget(v_bs_2354_, v_i_2353_);
v___x_2367_ = lean_unsigned_to_nat(0u);
v_bs_x27_2368_ = lean_array_uset(v_bs_2354_, v_i_2353_, v___x_2367_);
lean_inc(v_fvars_2351_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2351_, v_v_2366_, v___x_2365_, v___y_2355_, v___y_2356_, v___y_2357_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_);
v___y_2369_ = _res.v0;
v___y_2370_ = _res.v1;
}
if (v___y_2370_ == 0)
{
size_t v___x_2371_; size_t v___x_2372_; lean_object* v___x_2373_; 
v___x_2371_ = ((size_t)1ULL);
v___x_2372_ = lean_usize_add(v_i_2353_, v___x_2371_);
v___x_2373_ = lean_array_uset(v_bs_x27_2368_, v_i_2353_, v___y_2369_);
v_i_2353_ = v___x_2372_;
v_bs_2354_ = v___x_2373_;
goto _start;
}
else
{
uint8_t v_tag_2376_; 
lean_dec_ref(v_bs_x27_2368_);
lean_dec(v_fvars_2351_);
v_tag_2376_ = 1;
struct lean_results_1 _res = {v___y_2369_, v_tag_2376_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp(lean_object* v_fvars_2377_, lean_object* v_f_2378_, lean_object* v_args_2379_, lean_object* v_a_2380_, lean_object* v_a_2381_, lean_object* v_a_2382_, lean_object* v_a_2383_, lean_object* v_a_2384_, lean_object* v_a_2385_, lean_object* v_a_2386_){
_start:
{
uint8_t v___x_2388_; lean_object* v___y_2389_; uint8_t v___y_2390_; 
v___x_2388_ = 0;
lean_inc_ref(v_f_2378_);
lean_inc(v_fvars_2377_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2377_, v_f_2378_, v___x_2388_, v_a_2380_, v_a_2381_, v_a_2382_, v_a_2383_, v_a_2384_, v_a_2385_, v_a_2386_);
v___y_2389_ = _res.v0;
v___y_2390_ = _res.v1;
}
if (v___y_2390_ == 0)
{
uint8_t v_implicits_2391_; 
v_implicits_2391_ = lean_ctor_get_uint8(v_a_2380_, 2);
if (v_implicits_2391_ == 0)
{
lean_object* v___x_2392_; 
v___x_2392_ = lean_infer_type(v_f_2378_, v_a_2383_, v_a_2384_, v_a_2385_, v_a_2386_);
if (lean_ptr_tag(v___x_2392_) == 0)
{
lean_object* v_a_2393_; lean_object* v___y_2394_; uint8_t v___y_2395_; 
v_a_2393_ = lean_ctor_get(v___x_2392_, 0);
lean_inc(v_a_2393_);
lean_dec_ref_known(v___x_2392_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForallWithParamInfos(v_a_2393_, v_args_2379_, v___x_2388_, v_a_2383_, v_a_2384_, v_a_2385_, v_a_2386_);
v___y_2394_ = _res.v0;
v___y_2395_ = _res.v1;
}
if (v___y_2395_ == 0)
{
lean_object* v_fst_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___y_2399_; uint8_t v___y_2400_; 
v_fst_2396_ = lean_ctor_get(v___y_2394_, 0);
lean_inc(v_fst_2396_);
lean_dec(v___y_2394_);
v___x_2397_ = lean_array_get_size(v_args_2379_);
v___x_2398_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(v___x_2397_, v_fst_2396_, v_fvars_2377_, v___x_2398_, v_args_2379_, v_a_2380_, v_a_2381_, v_a_2382_, v_a_2383_, v_a_2384_, v_a_2385_, v_a_2386_);
v___y_2399_ = _res.v0;
v___y_2400_ = _res.v1;
}
lean_dec(v_fst_2396_);
if (v___y_2400_ == 0)
{
lean_object* v___x_2401_; uint8_t v_tag_2402_; 
v___x_2401_ = l_Lean_mkAppN(v___y_2389_, v___y_2399_);
lean_dec(v___y_2399_);
v_tag_2402_ = 0;
struct lean_results_1 _res = {v___x_2401_, v_tag_2402_};
return _res;
}
else
{
uint8_t v_tag_2403_; 
lean_dec(v___y_2389_);
v_tag_2403_ = 1;
struct lean_results_1 _res = {v___y_2399_, v_tag_2403_};
return _res;
}
}
else
{
uint8_t v_tag_2404_; 
lean_dec(v___y_2389_);
lean_dec_ref(v_args_2379_);
lean_dec(v_fvars_2377_);
v_tag_2404_ = 1;
struct lean_results_1 _res = {v___y_2394_, v_tag_2404_};
return _res;
}
}
else
{
lean_dec(v___y_2389_);
lean_dec_ref(v_args_2379_);
lean_dec(v_fvars_2377_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2392_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2392_);
lean_dec_ref(v___x_2392_);
return _res;
}
}
else
{
size_t v_sz_2405_; size_t v___x_2406_; lean_object* v___y_2407_; uint8_t v___y_2408_; 
lean_dec_ref(v_f_2378_);
v_sz_2405_ = lean_array_size(v_args_2379_);
v___x_2406_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(v_fvars_2377_, v_sz_2405_, v___x_2406_, v_args_2379_, v_a_2380_, v_a_2381_, v_a_2382_, v_a_2383_, v_a_2384_, v_a_2385_, v_a_2386_);
v___y_2407_ = _res.v0;
v___y_2408_ = _res.v1;
}
if (v___y_2408_ == 0)
{
lean_object* v___x_2409_; uint8_t v_tag_2410_; 
v___x_2409_ = l_Lean_mkAppN(v___y_2389_, v___y_2407_);
lean_dec(v___y_2407_);
v_tag_2410_ = 0;
struct lean_results_1 _res = {v___x_2409_, v_tag_2410_};
return _res;
}
else
{
uint8_t v_tag_2411_; 
lean_dec(v___y_2389_);
v_tag_2411_ = 1;
struct lean_results_1 _res = {v___y_2407_, v_tag_2411_};
return _res;
}
}
}
else
{
lean_dec_ref(v_args_2379_);
lean_dec_ref(v_f_2378_);
lean_dec(v_fvars_2377_);
struct lean_results_1 _res = {v___y_2389_, v___y_2390_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp___boxed(lean_object* v_fvars_2412_, lean_object* v_f_2413_, lean_object* v_args_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_, lean_object* v_a_2421_, lean_object* v_a_2422_){
_start:
{
lean_object* v_res_2423_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp(v_fvars_2412_, v_f_2413_, v_args_2414_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_, v_a_2419_, v_a_2420_, v_a_2421_);
v_res_2423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2423_, 0, _res.v0);
}
lean_dec(v_a_2421_);
lean_dec_ref(v_a_2420_);
lean_dec(v_a_2419_);
lean_dec_ref(v_a_2418_);
lean_dec(v_a_2417_);
lean_dec(v_a_2416_);
lean_dec_ref(v_a_2415_);
return v_res_2423_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0(lean_object* v_fvars_2426_, lean_object* v_b_2427_, uint8_t v___x_2428_, lean_object* v_mk_2429_, lean_object* v_a_2430_, lean_object* v_x_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_){
_start:
{
lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___y_2442_; uint8_t v___y_2443_; 
lean_inc_ref(v_x_2431_);
v___x_2440_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2440_, 0, v_x_2431_);
lean_ctor_set(v___x_2440_, 1, v_fvars_2426_);
v___x_2441_ = lean_expr_instantiate1(v_b_2427_, v_x_2431_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore(v___x_2440_, v___x_2441_, v___x_2428_, v___y_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_, v___y_2438_);
v___y_2442_ = _res.v0;
v___y_2443_ = _res.v1;
}
if (v___y_2443_ == 0)
{
uint8_t v_lift_2444_; 
v_lift_2444_ = lean_ctor_get_uint8(v___y_2432_, 10);
if (v_lift_2444_ == 0)
{
lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; uint8_t v_tag_2450_; 
v___x_2445_ = lean_unsigned_to_nat(1u);
v___x_2446_ = lean_mk_empty_array_with_capacity(v___x_2445_);
v___x_2447_ = lean_array_push(v___x_2446_, v_x_2431_);
v___x_2448_ = lean_expr_abstract(v___y_2442_, v___x_2447_);
lean_dec_ref(v___x_2447_);
lean_dec(v___y_2442_);
v___x_2449_ = lean_apply_2(v_mk_2429_, v_a_2430_, v___x_2448_);
v_tag_2450_ = 0;
struct lean_results_1 _res = {v___x_2449_, v_tag_2450_};
return _res;
}
else
{
lean_object* v___x_2451_; lean_object* v___y_2452_; uint8_t v___y_2453_; 
v___x_2451_ = l_Lean_Expr_fvarId_x21(v_x_2431_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_flushDecls(v___x_2451_, v___y_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_, v___y_2438_);
v___y_2452_ = _res.v0;
v___y_2453_ = _res.v1;
}
if (v___y_2453_ == 0)
{
lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; uint8_t v_tag_2460_; 
v___x_2454_ = l_Lean_Meta_ExtractLets_mkLetDecls(v___y_2452_, v___y_2442_);
lean_dec(v___y_2452_);
v___x_2455_ = lean_unsigned_to_nat(1u);
v___x_2456_ = lean_mk_empty_array_with_capacity(v___x_2455_);
v___x_2457_ = lean_array_push(v___x_2456_, v_x_2431_);
v___x_2458_ = lean_expr_abstract(v___x_2454_, v___x_2457_);
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2454_);
v___x_2459_ = lean_apply_2(v_mk_2429_, v_a_2430_, v___x_2458_);
v_tag_2460_ = 0;
struct lean_results_1 _res = {v___x_2459_, v_tag_2460_};
return _res;
}
else
{
uint8_t v_tag_2461_; 
lean_dec(v___y_2442_);
lean_dec_ref(v_x_2431_);
lean_dec_ref(v_a_2430_);
lean_dec_ref(v_mk_2429_);
v_tag_2461_ = 1;
struct lean_results_1 _res = {v___y_2452_, v_tag_2461_};
return _res;
}
}
}
else
{
lean_dec_ref(v_x_2431_);
lean_dec_ref(v_a_2430_);
lean_dec_ref(v_mk_2429_);
struct lean_results_1 _res = {v___y_2442_, v___y_2443_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0___boxed(lean_object* v_fvars_2462_, lean_object* v_b_2463_, lean_object* v___x_2464_, lean_object* v_mk_2465_, lean_object* v_a_2466_, lean_object* v_x_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_){
_start:
{
uint8_t v___x_38275__boxed_2476_; lean_object* v_res_2477_; 
v___x_38275__boxed_2476_ = lean_unbox(v___x_2464_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0(v_fvars_2462_, v_b_2463_, v___x_38275__boxed_2476_, v_mk_2465_, v_a_2466_, v_x_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_);
v_res_2477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2477_, 0, _res.v0);
}
lean_dec(v___y_2474_);
lean_dec_ref(v___y_2473_);
lean_dec(v___y_2472_);
lean_dec_ref(v___y_2471_);
lean_dec(v___y_2470_);
lean_dec(v___y_2469_);
lean_dec_ref(v___y_2468_);
lean_dec_ref(v_b_2463_);
return v_res_2477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder(lean_object* v_fvars_2478_, lean_object* v_n_2479_, lean_object* v_t_2480_, lean_object* v_b_2481_, uint8_t v_i_2482_, lean_object* v_mk_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_, lean_object* v_a_2490_){
_start:
{
uint8_t v___x_2492_; lean_object* v___y_2493_; uint8_t v___y_2494_; 
v___x_2492_ = 0;
lean_inc(v_fvars_2478_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2478_, v_t_2480_, v___x_2492_, v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_, v_a_2488_, v_a_2489_, v_a_2490_);
v___y_2493_ = _res.v0;
v___y_2494_ = _res.v1;
}
if (v___y_2494_ == 0)
{
uint8_t v_underBinder_2495_; 
v_underBinder_2495_ = lean_ctor_get_uint8(v_a_2484_, 4);
if (v_underBinder_2495_ == 0)
{
lean_object* v___x_2496_; uint8_t v_tag_2497_; 
lean_dec(v_n_2479_);
lean_dec(v_fvars_2478_);
v___x_2496_ = lean_apply_2(v_mk_2483_, v___y_2493_, v_b_2481_);
v_tag_2497_ = 0;
struct lean_results_1 _res = {v___x_2496_, v_tag_2497_};
return _res;
}
else
{
lean_object* v___x_2498_; lean_object* v___f_2499_; uint8_t v___x_2500_; 
v___x_2498_ = lean_box(v___x_2492_);
lean_inc(v___y_2493_);
v___f_2499_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___lam__0___boxed), 14, 5);
lean_closure_set(v___f_2499_, 0, v_fvars_2478_);
lean_closure_set(v___f_2499_, 1, v_b_2481_);
lean_closure_set(v___f_2499_, 2, v___x_2498_);
lean_closure_set(v___f_2499_, 3, v_mk_2483_);
lean_closure_set(v___f_2499_, 4, v___y_2493_);
v___x_2500_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder_spec__0___redArg(v_n_2479_, v_i_2482_, v___y_2493_, v___f_2499_, v___x_2500_, v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_, v_a_2488_, v_a_2489_, v_a_2490_);
}
}
else
{
lean_dec_ref(v_mk_2483_);
lean_dec_ref(v_b_2481_);
lean_dec(v_n_2479_);
lean_dec(v_fvars_2478_);
struct lean_results_1 _res = {v___y_2493_, v___y_2494_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed(lean_object* v_fvars_2503_, lean_object* v_n_2504_, lean_object* v_t_2505_, lean_object* v_b_2506_, lean_object* v_i_2507_, lean_object* v_mk_2508_, lean_object* v_a_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_){
_start:
{
uint8_t v_i_boxed_2517_; lean_object* v_res_2518_; 
v_i_boxed_2517_ = lean_unbox(v_i_2507_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder(v_fvars_2503_, v_n_2504_, v_t_2505_, v_b_2506_, v_i_boxed_2517_, v_mk_2508_, v_a_2509_, v_a_2510_, v_a_2511_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
v_res_2518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2518_, 0, _res.v0);
}
lean_dec(v_a_2515_);
lean_dec_ref(v_a_2514_);
lean_dec(v_a_2513_);
lean_dec_ref(v_a_2512_);
lean_dec(v_a_2511_);
lean_dec(v_a_2510_);
lean_dec_ref(v_a_2509_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___boxed(lean_object* v_fvars_2519_, lean_object* v_e_2520_, lean_object* v_topLevel_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_){
_start:
{
uint8_t v_topLevel_boxed_2530_; lean_object* v_res_2531_; 
v_topLevel_boxed_2530_ = lean_unbox(v_topLevel_2521_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2519_, v_e_2520_, v_topLevel_boxed_2530_, v_a_2522_, v_a_2523_, v_a_2524_, v_a_2525_, v_a_2526_, v_a_2527_, v_a_2528_);
v_res_2531_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2531_, 0, _res.v0);
}
lean_dec(v_a_2528_);
lean_dec_ref(v_a_2527_);
lean_dec(v_a_2526_);
lean_dec_ref(v_a_2525_);
lean_dec(v_a_2524_);
lean_dec(v_a_2523_);
lean_dec_ref(v_a_2522_);
return v_res_2531_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; 
v___x_2535_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__2));
v___x_2536_ = lean_unsigned_to_nat(27u);
v___x_2537_ = lean_unsigned_to_nat(2085u);
v___x_2538_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__1));
v___x_2539_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__0));
v___x_2540_ = l_mkPanicMessageWithDecl(v___x_2539_, v___x_2538_, v___x_2537_, v___x_2536_, v___x_2535_);
return v___x_2540_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0(uint8_t v_fst_2541_, lean_object* v_fvars_2542_, lean_object* v_b_2543_, uint8_t v___x_2544_, lean_object* v_e_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, uint8_t v_isLet_2548_, uint8_t v_topLevel_2549_, lean_object* v_x_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_){
_start:
{
if (v_fst_2541_ == 0)
{
lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___y_2561_; uint8_t v___y_2562_; 
lean_inc_ref(v_x_2550_);
v___x_2559_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2559_, 0, v_x_2550_);
lean_ctor_set(v___x_2559_, 1, v_fvars_2542_);
v___x_2560_ = lean_expr_instantiate1(v_b_2543_, v_x_2550_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore(v___x_2559_, v___x_2560_, v___x_2544_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_, v___y_2557_);
v___y_2561_ = _res.v0;
v___y_2562_ = _res.v1;
}
if (v___y_2562_ == 0)
{
if (lean_ptr_tag(v_e_2545_) == 8)
{
lean_object* v_declName_2563_; lean_object* v_type_2564_; lean_object* v_value_2565_; lean_object* v_body_2566_; uint8_t v_nondep_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; size_t v___x_2572_; size_t v___x_2573_; uint8_t v___x_2574_; 
v_declName_2563_ = lean_ctor_get(v_e_2545_, 0);
v_type_2564_ = lean_ctor_get(v_e_2545_, 1);
v_value_2565_ = lean_ctor_get(v_e_2545_, 2);
v_body_2566_ = lean_ctor_get(v_e_2545_, 3);
v_nondep_2567_ = lean_ctor_get_uint8(v_e_2545_, sizeof(void*)*4 + 8);
v___x_2568_ = lean_unsigned_to_nat(1u);
v___x_2569_ = lean_mk_empty_array_with_capacity(v___x_2568_);
v___x_2570_ = lean_array_push(v___x_2569_, v_x_2550_);
v___x_2571_ = lean_expr_abstract(v___y_2561_, v___x_2570_);
lean_dec_ref(v___x_2570_);
lean_dec(v___y_2561_);
v___x_2572_ = lean_ptr_addr(v_type_2564_);
v___x_2573_ = lean_ptr_addr(v_a_2546_);
v___x_2574_ = lean_usize_dec_eq(v___x_2572_, v___x_2573_);
if (v___x_2574_ == 0)
{
lean_object* v___x_2575_; uint8_t v_tag_2576_; 
lean_inc(v_declName_2563_);
lean_dec_ref_known(v_e_2545_, 4);
v___x_2575_ = l_Lean_Expr_letE___override(v_declName_2563_, v_a_2546_, v_a_2547_, v___x_2571_, v_nondep_2567_);
v_tag_2576_ = 0;
struct lean_results_1 _res = {v___x_2575_, v_tag_2576_};
return _res;
}
else
{
size_t v___x_2577_; size_t v___x_2578_; uint8_t v___x_2579_; 
v___x_2577_ = lean_ptr_addr(v_value_2565_);
v___x_2578_ = lean_ptr_addr(v_a_2547_);
v___x_2579_ = lean_usize_dec_eq(v___x_2577_, v___x_2578_);
if (v___x_2579_ == 0)
{
lean_object* v___x_2580_; uint8_t v_tag_2581_; 
lean_inc(v_declName_2563_);
lean_dec_ref_known(v_e_2545_, 4);
v___x_2580_ = l_Lean_Expr_letE___override(v_declName_2563_, v_a_2546_, v_a_2547_, v___x_2571_, v_nondep_2567_);
v_tag_2581_ = 0;
struct lean_results_1 _res = {v___x_2580_, v_tag_2581_};
return _res;
}
else
{
size_t v___x_2582_; size_t v___x_2583_; uint8_t v___x_2584_; 
v___x_2582_ = lean_ptr_addr(v_body_2566_);
v___x_2583_ = lean_ptr_addr(v___x_2571_);
v___x_2584_ = lean_usize_dec_eq(v___x_2582_, v___x_2583_);
if (v___x_2584_ == 0)
{
lean_object* v___x_2585_; uint8_t v_tag_2586_; 
lean_inc(v_declName_2563_);
lean_dec_ref_known(v_e_2545_, 4);
v___x_2585_ = l_Lean_Expr_letE___override(v_declName_2563_, v_a_2546_, v_a_2547_, v___x_2571_, v_nondep_2567_);
v_tag_2586_ = 0;
struct lean_results_1 _res = {v___x_2585_, v_tag_2586_};
return _res;
}
else
{
uint8_t v_tag_2587_; 
lean_dec_ref(v___x_2571_);
lean_dec_ref(v_a_2547_);
lean_dec_ref(v_a_2546_);
v_tag_2587_ = 0;
struct lean_results_1 _res = {v_e_2545_, v_tag_2587_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2588_; lean_object* v___x_2589_; uint8_t v_tag_2590_; 
lean_dec(v___y_2561_);
lean_dec_ref(v_x_2550_);
lean_dec_ref(v_a_2547_);
lean_dec_ref(v_a_2546_);
lean_dec_ref(v_e_2545_);
v___x_2588_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3);
v___x_2589_ = l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(v___x_2588_);
v_tag_2590_ = 0;
struct lean_results_1 _res = {v___x_2589_, v_tag_2590_};
return _res;
}
}
else
{
lean_dec_ref(v_x_2550_);
lean_dec_ref(v_a_2547_);
lean_dec_ref(v_a_2546_);
lean_dec_ref(v_e_2545_);
struct lean_results_1 _res = {v___y_2561_, v___y_2562_};
return _res;
}
}
else
{
lean_object* v___x_2591_; lean_object* v___y_2592_; uint8_t v___y_2593_; 
lean_dec_ref(v_a_2547_);
lean_dec_ref(v_a_2546_);
lean_dec_ref(v_e_2545_);
v___x_2591_ = l_Lean_Expr_fvarId_x21(v_x_2550_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_2591_, v___y_2554_, v___y_2556_, v___y_2557_);
v___y_2592_ = _res.v0;
v___y_2593_ = _res.v1;
}
if (v___y_2593_ == 0)
{
lean_object* v___y_2594_; uint8_t v___y_2595_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_addDecl___redArg(v___y_2592_, v_isLet_2548_, v___y_2551_, v___y_2553_);
v___y_2594_ = _res.v0;
v___y_2595_ = _res.v1;
}
if (v___y_2595_ == 0)
{
lean_object* v___x_2596_; 
lean_dec(v___y_2594_);
v___x_2596_ = lean_expr_instantiate1(v_b_2543_, v_x_2550_);
lean_dec_ref(v_x_2550_);
return l_Lean_Meta_ExtractLets_extractCore(v_fvars_2542_, v___x_2596_, v_topLevel_2549_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_, v___y_2557_);
}
else
{
uint8_t v_tag_2599_; 
lean_dec_ref(v_x_2550_);
lean_dec(v_fvars_2542_);
v_tag_2599_ = 1;
struct lean_results_1 _res = {v___y_2594_, v_tag_2599_};
return _res;
}
}
else
{
uint8_t v_tag_2600_; 
lean_dec_ref(v_x_2550_);
lean_dec(v_fvars_2542_);
v_tag_2600_ = 1;
struct lean_results_1 _res = {v___y_2592_, v_tag_2600_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___boxed(lean_object** _args){
lean_object* v_fst_2601_ = _args[0];
lean_object* v_fvars_2602_ = _args[1];
lean_object* v_b_2603_ = _args[2];
lean_object* v___x_2604_ = _args[3];
lean_object* v_e_2605_ = _args[4];
lean_object* v_a_2606_ = _args[5];
lean_object* v_a_2607_ = _args[6];
lean_object* v_isLet_2608_ = _args[7];
lean_object* v_topLevel_2609_ = _args[8];
lean_object* v_x_2610_ = _args[9];
lean_object* v___y_2611_ = _args[10];
lean_object* v___y_2612_ = _args[11];
lean_object* v___y_2613_ = _args[12];
lean_object* v___y_2614_ = _args[13];
lean_object* v___y_2615_ = _args[14];
lean_object* v___y_2616_ = _args[15];
lean_object* v___y_2617_ = _args[16];
lean_object* v___y_2618_ = _args[17];
_start:
{
uint8_t v_fst_38417__boxed_2619_; uint8_t v___x_38418__boxed_2620_; uint8_t v_isLet_boxed_2621_; uint8_t v_topLevel_boxed_2622_; lean_object* v_res_2623_; 
v_fst_38417__boxed_2619_ = lean_unbox(v_fst_2601_);
v___x_38418__boxed_2620_ = lean_unbox(v___x_2604_);
v_isLet_boxed_2621_ = lean_unbox(v_isLet_2608_);
v_topLevel_boxed_2622_ = lean_unbox(v_topLevel_2609_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0(v_fst_38417__boxed_2619_, v_fvars_2602_, v_b_2603_, v___x_38418__boxed_2620_, v_e_2605_, v_a_2606_, v_a_2607_, v_isLet_boxed_2621_, v_topLevel_boxed_2622_, v_x_2610_, v___y_2611_, v___y_2612_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_, v___y_2617_);
v_res_2623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2623_, 0, _res.v0);
}
lean_dec(v___y_2617_);
lean_dec_ref(v___y_2616_);
lean_dec(v___y_2615_);
lean_dec_ref(v___y_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec_ref(v___y_2611_);
lean_dec_ref(v_b_2603_);
return v_res_2623_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(lean_object* v_fvars_2624_, lean_object* v_e_2625_, uint8_t v_isLet_2626_, lean_object* v_n_2627_, lean_object* v_t_2628_, lean_object* v_v_2629_, lean_object* v_b_2630_, uint8_t v_topLevel_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_){
_start:
{
lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v___y_2646_; lean_object* v___y_2647_; lean_object* v___y_2648_; uint8_t v___x_2655_; lean_object* v___y_2656_; uint8_t v___y_2657_; 
v___x_2655_ = 0;
lean_inc(v_fvars_2624_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2624_, v_t_2628_, v___x_2655_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_);
v___y_2656_ = _res.v0;
v___y_2657_ = _res.v1;
}
if (v___y_2657_ == 0)
{
lean_object* v___y_2658_; uint8_t v___y_2659_; 
lean_inc(v_fvars_2624_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2624_, v_v_2629_, v___x_2655_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_);
v___y_2658_ = _res.v0;
v___y_2659_ = _res.v1;
}
if (v___y_2659_ == 0)
{
lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v___y_2689_; lean_object* v___y_2690_; lean_object* v___y_2691_; lean_object* v___y_2692_; lean_object* v___y_2693_; lean_object* v___y_2694_; uint8_t v_descend_2698_; uint8_t v_underBinder_2699_; uint8_t v_usedOnly_2700_; uint8_t v_merge_2701_; uint8_t v_lift_2702_; lean_object* v___y_2704_; lean_object* v___y_2705_; lean_object* v___y_2706_; lean_object* v___y_2707_; lean_object* v___y_2708_; lean_object* v___y_2709_; lean_object* v___y_2710_; lean_object* v___y_2711_; lean_object* v___y_2712_; uint8_t v___y_2714_; lean_object* v___y_2715_; lean_object* v___y_2716_; lean_object* v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v___y_2720_; lean_object* v___y_2721_; uint8_t v___y_2733_; 
v_descend_2698_ = lean_ctor_get_uint8(v_a_2632_, 3);
v_underBinder_2699_ = lean_ctor_get_uint8(v_a_2632_, 4);
v_usedOnly_2700_ = lean_ctor_get_uint8(v_a_2632_, 5);
v_merge_2701_ = lean_ctor_get_uint8(v_a_2632_, 6);
v_lift_2702_ = lean_ctor_get_uint8(v_a_2632_, 10);
if (v_usedOnly_2700_ == 0)
{
v___y_2733_ = v___x_2655_;
goto v___jp_2732_;
}
else
{
uint8_t v___x_2743_; 
v___x_2743_ = l_Lean_Expr_hasLooseBVars(v_b_2630_);
if (v___x_2743_ == 0)
{
lean_dec(v___y_2658_);
lean_dec(v___y_2656_);
lean_dec(v_n_2627_);
lean_dec_ref(v_e_2625_);
return l_Lean_Meta_ExtractLets_extractCore(v_fvars_2624_, v_b_2630_, v_topLevel_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_);
}
else
{
v___y_2733_ = v___x_2655_;
goto v___jp_2732_;
}
}
v___jp_2660_:
{
if (lean_ptr_tag(v_e_2625_) == 8)
{
lean_object* v_declName_2661_; lean_object* v_type_2662_; lean_object* v_value_2663_; lean_object* v_body_2664_; uint8_t v_nondep_2665_; size_t v___x_2666_; size_t v___x_2667_; uint8_t v___x_2668_; 
v_declName_2661_ = lean_ctor_get(v_e_2625_, 0);
v_type_2662_ = lean_ctor_get(v_e_2625_, 1);
v_value_2663_ = lean_ctor_get(v_e_2625_, 2);
v_body_2664_ = lean_ctor_get(v_e_2625_, 3);
v_nondep_2665_ = lean_ctor_get_uint8(v_e_2625_, sizeof(void*)*4 + 8);
v___x_2666_ = lean_ptr_addr(v_type_2662_);
v___x_2667_ = lean_ptr_addr(v___y_2656_);
v___x_2668_ = lean_usize_dec_eq(v___x_2666_, v___x_2667_);
if (v___x_2668_ == 0)
{
lean_object* v___x_2669_; uint8_t v_tag_2670_; 
lean_inc(v_declName_2661_);
lean_dec_ref_known(v_e_2625_, 4);
v___x_2669_ = l_Lean_Expr_letE___override(v_declName_2661_, v___y_2656_, v___y_2658_, v_b_2630_, v_nondep_2665_);
v_tag_2670_ = 0;
struct lean_results_1 _res = {v___x_2669_, v_tag_2670_};
return _res;
}
else
{
size_t v___x_2671_; size_t v___x_2672_; uint8_t v___x_2673_; 
v___x_2671_ = lean_ptr_addr(v_value_2663_);
v___x_2672_ = lean_ptr_addr(v___y_2658_);
v___x_2673_ = lean_usize_dec_eq(v___x_2671_, v___x_2672_);
if (v___x_2673_ == 0)
{
lean_object* v___x_2674_; uint8_t v_tag_2675_; 
lean_inc(v_declName_2661_);
lean_dec_ref_known(v_e_2625_, 4);
v___x_2674_ = l_Lean_Expr_letE___override(v_declName_2661_, v___y_2656_, v___y_2658_, v_b_2630_, v_nondep_2665_);
v_tag_2675_ = 0;
struct lean_results_1 _res = {v___x_2674_, v_tag_2675_};
return _res;
}
else
{
size_t v___x_2676_; size_t v___x_2677_; uint8_t v___x_2678_; 
v___x_2676_ = lean_ptr_addr(v_body_2664_);
v___x_2677_ = lean_ptr_addr(v_b_2630_);
v___x_2678_ = lean_usize_dec_eq(v___x_2676_, v___x_2677_);
if (v___x_2678_ == 0)
{
lean_object* v___x_2679_; uint8_t v_tag_2680_; 
lean_inc(v_declName_2661_);
lean_dec_ref_known(v_e_2625_, 4);
v___x_2679_ = l_Lean_Expr_letE___override(v_declName_2661_, v___y_2656_, v___y_2658_, v_b_2630_, v_nondep_2665_);
v_tag_2680_ = 0;
struct lean_results_1 _res = {v___x_2679_, v_tag_2680_};
return _res;
}
else
{
uint8_t v_tag_2681_; 
lean_dec(v___y_2658_);
lean_dec(v___y_2656_);
lean_dec_ref(v_b_2630_);
v_tag_2681_ = 0;
struct lean_results_1 _res = {v_e_2625_, v_tag_2681_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2682_; lean_object* v___x_2683_; uint8_t v_tag_2684_; 
lean_dec(v___y_2658_);
lean_dec(v___y_2656_);
lean_dec_ref(v_b_2630_);
lean_dec_ref(v_e_2625_);
v___x_2682_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___closed__3);
v___x_2683_ = l_panic___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__9(v___x_2682_);
v_tag_2684_ = 0;
struct lean_results_1 _res = {v___x_2683_, v_tag_2684_};
return _res;
}
}
v___jp_2685_:
{
uint8_t v___x_2695_; 
v___x_2695_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v___y_2687_, v___y_2656_, v___y_2658_, v___y_2694_, v___x_2655_, v___x_2695_, v___y_2692_, v___y_2690_, v___y_2686_, v___y_2691_, v___y_2693_, v___y_2689_, v___y_2688_);
}
v___jp_2703_:
{
if (v_underBinder_2699_ == 0)
{
lean_dec_ref(v___y_2712_);
lean_dec(v___y_2704_);
goto v___jp_2660_;
}
else
{
if (v_descend_2698_ == 0)
{
lean_dec_ref(v___y_2712_);
lean_dec(v___y_2704_);
goto v___jp_2660_;
}
else
{
lean_dec_ref(v_b_2630_);
lean_dec_ref(v_e_2625_);
v___y_2686_ = v___y_2705_;
v___y_2687_ = v___y_2704_;
v___y_2688_ = v___y_2706_;
v___y_2689_ = v___y_2707_;
v___y_2690_ = v___y_2708_;
v___y_2691_ = v___y_2709_;
v___y_2692_ = v___y_2710_;
v___y_2693_ = v___y_2711_;
v___y_2694_ = v___y_2712_;
goto v___jp_2685_;
}
}
}
v___jp_2713_:
{
lean_object* v___y_2722_; uint8_t v___y_2723_; 
lean_inc(v_fvars_2624_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_isExtractableLet___redArg(v_fvars_2624_, v_n_2627_, v___y_2656_, v___y_2658_, v___y_2715_, v___y_2717_, v___y_2720_, v___y_2721_);
v___y_2722_ = _res.v0;
v___y_2723_ = _res.v1;
}
if (v___y_2723_ == 0)
{
lean_object* v_fst_2724_; lean_object* v_snd_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___f_2729_; uint8_t v___x_2730_; 
v_fst_2724_ = lean_ctor_get(v___y_2722_, 0);
lean_inc_n(v_fst_2724_, 2);
v_snd_2725_ = lean_ctor_get(v___y_2722_, 1);
lean_inc(v_snd_2725_);
lean_dec(v___y_2722_);
v___x_2726_ = lean_box(v___x_2655_);
v___x_2727_ = lean_box(v_isLet_2626_);
v___x_2728_ = lean_box(v_topLevel_2631_);
lean_inc(v___y_2658_);
lean_inc(v___y_2656_);
lean_inc_ref(v_e_2625_);
lean_inc_ref(v_b_2630_);
v___f_2729_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___lam__0___boxed), 18, 9);
lean_closure_set(v___f_2729_, 0, v_fst_2724_);
lean_closure_set(v___f_2729_, 1, v_fvars_2624_);
lean_closure_set(v___f_2729_, 2, v_b_2630_);
lean_closure_set(v___f_2729_, 3, v___x_2726_);
lean_closure_set(v___f_2729_, 4, v_e_2625_);
lean_closure_set(v___f_2729_, 5, v___y_2656_);
lean_closure_set(v___f_2729_, 6, v___y_2658_);
lean_closure_set(v___f_2729_, 7, v___x_2727_);
lean_closure_set(v___f_2729_, 8, v___x_2728_);
v___x_2730_ = lean_unbox(v_fst_2724_);
lean_dec(v_fst_2724_);
if (v___x_2730_ == 0)
{
v___y_2704_ = v_snd_2725_;
v___y_2705_ = v___y_2717_;
v___y_2706_ = v___y_2721_;
v___y_2707_ = v___y_2720_;
v___y_2708_ = v___y_2716_;
v___y_2709_ = v___y_2718_;
v___y_2710_ = v___y_2715_;
v___y_2711_ = v___y_2719_;
v___y_2712_ = v___f_2729_;
goto v___jp_2703_;
}
else
{
if (v___y_2714_ == 0)
{
lean_dec_ref(v_b_2630_);
lean_dec_ref(v_e_2625_);
v___y_2686_ = v___y_2717_;
v___y_2687_ = v_snd_2725_;
v___y_2688_ = v___y_2721_;
v___y_2689_ = v___y_2720_;
v___y_2690_ = v___y_2716_;
v___y_2691_ = v___y_2718_;
v___y_2692_ = v___y_2715_;
v___y_2693_ = v___y_2719_;
v___y_2694_ = v___f_2729_;
goto v___jp_2685_;
}
else
{
v___y_2704_ = v_snd_2725_;
v___y_2705_ = v___y_2717_;
v___y_2706_ = v___y_2721_;
v___y_2707_ = v___y_2720_;
v___y_2708_ = v___y_2716_;
v___y_2709_ = v___y_2718_;
v___y_2710_ = v___y_2715_;
v___y_2711_ = v___y_2719_;
v___y_2712_ = v___f_2729_;
goto v___jp_2703_;
}
}
}
else
{
uint8_t v_tag_2731_; 
lean_dec(v___y_2658_);
lean_dec(v___y_2656_);
lean_dec_ref(v_b_2630_);
lean_dec_ref(v_e_2625_);
lean_dec(v_fvars_2624_);
v_tag_2731_ = 1;
struct lean_results_1 _res = {v___y_2722_, v_tag_2731_};
return _res;
}
}
v___jp_2732_:
{
if (v_merge_2701_ == 0)
{
v___y_2714_ = v___y_2733_;
v___y_2715_ = v_a_2632_;
v___y_2716_ = v_a_2633_;
v___y_2717_ = v_a_2634_;
v___y_2718_ = v_a_2635_;
v___y_2719_ = v_a_2636_;
v___y_2720_ = v_a_2637_;
v___y_2721_ = v_a_2638_;
goto v___jp_2713_;
}
else
{
lean_object* v___x_2734_; lean_object* v_valueMap_2735_; lean_object* v___x_2736_; 
v___x_2734_ = lean_st_ref_get(v_a_2634_);
v_valueMap_2735_ = lean_ctor_get(v___x_2734_, 2);
lean_inc_ref(v_valueMap_2735_);
lean_dec(v___x_2734_);
v___x_2736_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_valueMap_2735_, v___y_2658_);
lean_dec_ref(v_valueMap_2735_);
if (lean_obj_tag(v___x_2736_) == 1)
{
lean_dec(v___y_2658_);
lean_dec(v___y_2656_);
lean_dec(v_n_2627_);
lean_dec_ref(v_e_2625_);
if (v_isLet_2626_ == 0)
{
lean_object* v_val_2737_; 
v_val_2737_ = lean_ctor_get(v___x_2736_, 0);
lean_inc(v_val_2737_);
lean_dec_ref_known(v___x_2736_, 1);
v___y_2641_ = v_val_2737_;
v___y_2642_ = v_a_2632_;
v___y_2643_ = v_a_2633_;
v___y_2644_ = v_a_2634_;
v___y_2645_ = v_a_2635_;
v___y_2646_ = v_a_2636_;
v___y_2647_ = v_a_2637_;
v___y_2648_ = v_a_2638_;
goto v___jp_2640_;
}
else
{
if (v_lift_2702_ == 0)
{
lean_object* v_val_2738_; 
v_val_2738_ = lean_ctor_get(v___x_2736_, 0);
lean_inc(v_val_2738_);
lean_dec_ref_known(v___x_2736_, 1);
v___y_2641_ = v_val_2738_;
v___y_2642_ = v_a_2632_;
v___y_2643_ = v_a_2633_;
v___y_2644_ = v_a_2634_;
v___y_2645_ = v_a_2635_;
v___y_2646_ = v_a_2636_;
v___y_2647_ = v_a_2637_;
v___y_2648_ = v_a_2638_;
goto v___jp_2640_;
}
else
{
lean_object* v_val_2739_; lean_object* v___y_2740_; uint8_t v___y_2741_; 
v_val_2739_ = lean_ctor_get(v___x_2736_, 0);
lean_inc(v_val_2739_);
lean_dec_ref_known(v___x_2736_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_ensureIsLet___redArg(v_val_2739_, v_a_2634_);
v___y_2740_ = _res.v0;
v___y_2741_ = _res.v1;
}
if (v___y_2741_ == 0)
{
lean_dec(v___y_2740_);
v___y_2641_ = v_val_2739_;
v___y_2642_ = v_a_2632_;
v___y_2643_ = v_a_2633_;
v___y_2644_ = v_a_2634_;
v___y_2645_ = v_a_2635_;
v___y_2646_ = v_a_2636_;
v___y_2647_ = v_a_2637_;
v___y_2648_ = v_a_2638_;
goto v___jp_2640_;
}
else
{
uint8_t v_tag_2742_; 
lean_dec(v_val_2739_);
lean_dec_ref(v_b_2630_);
lean_dec(v_fvars_2624_);
v_tag_2742_ = 1;
struct lean_results_1 _res = {v___y_2740_, v_tag_2742_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_2736_);
v___y_2714_ = v___y_2733_;
v___y_2715_ = v_a_2632_;
v___y_2716_ = v_a_2633_;
v___y_2717_ = v_a_2634_;
v___y_2718_ = v_a_2635_;
v___y_2719_ = v_a_2636_;
v___y_2720_ = v_a_2637_;
v___y_2721_ = v_a_2638_;
goto v___jp_2713_;
}
}
}
}
else
{
lean_dec(v___y_2656_);
lean_dec_ref(v_b_2630_);
lean_dec(v_n_2627_);
lean_dec_ref(v_e_2625_);
lean_dec(v_fvars_2624_);
struct lean_results_1 _res = {v___y_2658_, v___y_2659_};
return _res;
}
}
else
{
lean_dec_ref(v_b_2630_);
lean_dec_ref(v_v_2629_);
lean_dec(v_n_2627_);
lean_dec_ref(v_e_2625_);
lean_dec(v_fvars_2624_);
struct lean_results_1 _res = {v___y_2656_, v___y_2657_};
return _res;
}
v___jp_2640_:
{
lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___y_2653_; uint8_t v___y_2654_; 
lean_inc(v___y_2641_);
v___x_2649_ = l_Lean_Expr_fvar___override(v___y_2641_);
v___x_2650_ = lean_expr_instantiate1(v_b_2630_, v___x_2649_);
lean_dec_ref(v___x_2649_);
lean_dec_ref(v_b_2630_);
v___x_2651_ = lean_box(v_topLevel_2631_);
v___x_2652_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___boxed), 11, 3);
lean_closure_set(v___x_2652_, 0, v_fvars_2624_);
lean_closure_set(v___x_2652_, 1, v___x_2650_);
lean_closure_set(v___x_2652_, 2, v___x_2651_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_withDeclInContext___redArg(v___y_2641_, v___x_2652_, v___y_2642_, v___y_2643_, v___y_2644_, v___y_2645_, v___y_2646_, v___y_2647_, v___y_2648_);
v___y_2653_ = _res.v0;
v___y_2654_ = _res.v1;
}
lean_dec(v___y_2641_);
struct lean_results_1 _res = {v___y_2653_, v___y_2654_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__2___boxed(lean_object* v_fvars_2746_, lean_object* v_struct_2747_, lean_object* v___y_2748_, lean_object* v_typeName_2749_, lean_object* v_idx_2750_, lean_object* v_e_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_){
_start:
{
uint8_t v___y_38198__boxed_2760_; lean_object* v_res_2761_; 
v___y_38198__boxed_2760_ = lean_unbox(v___y_2748_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore___lam__2(v_fvars_2746_, v_struct_2747_, v___y_38198__boxed_2760_, v_typeName_2749_, v_idx_2750_, v_e_2751_, v___y_2752_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_, v___y_2758_);
v_res_2761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2761_, 0, _res.v0);
}
lean_dec(v___y_2758_);
lean_dec_ref(v___y_2757_);
lean_dec(v___y_2756_);
lean_dec_ref(v___y_2755_);
lean_dec(v___y_2754_);
lean_dec(v___y_2753_);
lean_dec_ref(v___y_2752_);
return v_res_2761_;
}
}
static lean_object* _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4(void){
_start:
{
lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; 
v___x_2765_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__3));
v___x_2766_ = lean_unsigned_to_nat(75u);
v___x_2767_ = lean_unsigned_to_nat(229u);
v___x_2768_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__2));
v___x_2769_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__1));
v___x_2770_ = l_mkPanicMessageWithDecl(v___x_2769_, v___x_2768_, v___x_2767_, v___x_2766_, v___x_2765_);
return v___x_2770_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extractCore___lam__3(uint8_t v_descend_2771_, lean_object* v_e_2772_, lean_object* v_fvars_2773_, uint8_t v___x_2774_, uint8_t v_topLevel_2775_, uint8_t v___y_2776_, lean_object* v_____r_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_){
_start:
{
lean_object* v_k_2787_; 
switch(lean_ptr_tag(v_e_2772_))
{
case 5:
{
lean_object* v___x_2790_; lean_object* v___y_2792_; uint8_t v___x_2794_; 
v___x_2790_ = l_Lean_Expr_getAppFn(v_e_2772_);
v___x_2794_ = l_Lean_Expr_isApp(v_e_2772_);
if (v___x_2794_ == 0)
{
lean_object* v___x_2795_; 
v___x_2795_ = ((lean_object*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__0));
v___y_2792_ = v___x_2795_;
goto v___jp_2791_;
}
else
{
lean_object* v___x_2796_; lean_object* v___x_2797_; 
v___x_2796_ = l_Lean_Expr_getAppNumArgs(v_e_2772_);
v___x_2797_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2796_, v_e_2772_);
lean_dec(v___x_2796_);
v___y_2792_ = v___x_2797_;
goto v___jp_2791_;
}
v___jp_2791_:
{
lean_object* v___x_2793_; 
v___x_2793_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp___boxed), 11, 3);
lean_closure_set(v___x_2793_, 0, v_fvars_2773_);
lean_closure_set(v___x_2793_, 1, v___x_2790_);
lean_closure_set(v___x_2793_, 2, v___y_2792_);
v_k_2787_ = v___x_2793_;
goto v___jp_2786_;
}
}
case 6:
{
lean_object* v_binderName_2798_; lean_object* v_binderType_2799_; lean_object* v_body_2800_; uint8_t v_binderInfo_2801_; lean_object* v___x_2802_; lean_object* v___f_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; 
v_binderName_2798_ = lean_ctor_get(v_e_2772_, 0);
v_binderType_2799_ = lean_ctor_get(v_e_2772_, 1);
v_body_2800_ = lean_ctor_get(v_e_2772_, 2);
v_binderInfo_2801_ = lean_ctor_get_uint8(v_e_2772_, sizeof(void*)*3 + 8);
v___x_2802_ = lean_box(v_binderInfo_2801_);
lean_inc_ref(v_e_2772_);
lean_inc_ref_n(v_body_2800_, 2);
lean_inc_n(v_binderName_2798_, 2);
lean_inc_ref_n(v_binderType_2799_, 2);
v___f_2803_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__0___boxed), 7, 5);
lean_closure_set(v___f_2803_, 0, v_binderType_2799_);
lean_closure_set(v___f_2803_, 1, v_binderName_2798_);
lean_closure_set(v___f_2803_, 2, v___x_2802_);
lean_closure_set(v___f_2803_, 3, v_body_2800_);
lean_closure_set(v___f_2803_, 4, v_e_2772_);
v___x_2804_ = lean_box(v_binderInfo_2801_);
v___x_2805_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed), 14, 6);
lean_closure_set(v___x_2805_, 0, v_fvars_2773_);
lean_closure_set(v___x_2805_, 1, v_binderName_2798_);
lean_closure_set(v___x_2805_, 2, v_binderType_2799_);
lean_closure_set(v___x_2805_, 3, v_body_2800_);
lean_closure_set(v___x_2805_, 4, v___x_2804_);
lean_closure_set(v___x_2805_, 5, v___f_2803_);
v_k_2787_ = v___x_2805_;
goto v___jp_2786_;
}
case 7:
{
lean_object* v_binderName_2806_; lean_object* v_binderType_2807_; lean_object* v_body_2808_; uint8_t v_binderInfo_2809_; lean_object* v___x_2810_; lean_object* v___f_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; 
v_binderName_2806_ = lean_ctor_get(v_e_2772_, 0);
v_binderType_2807_ = lean_ctor_get(v_e_2772_, 1);
v_body_2808_ = lean_ctor_get(v_e_2772_, 2);
v_binderInfo_2809_ = lean_ctor_get_uint8(v_e_2772_, sizeof(void*)*3 + 8);
v___x_2810_ = lean_box(v_binderInfo_2809_);
lean_inc_ref(v_e_2772_);
lean_inc_ref_n(v_body_2808_, 2);
lean_inc_n(v_binderName_2806_, 2);
lean_inc_ref_n(v_binderType_2807_, 2);
v___f_2811_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__1___boxed), 7, 5);
lean_closure_set(v___f_2811_, 0, v_binderType_2807_);
lean_closure_set(v___f_2811_, 1, v_binderName_2806_);
lean_closure_set(v___f_2811_, 2, v___x_2810_);
lean_closure_set(v___f_2811_, 3, v_body_2808_);
lean_closure_set(v___f_2811_, 4, v_e_2772_);
v___x_2812_ = lean_box(v_binderInfo_2809_);
v___x_2813_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractBinder___boxed), 14, 6);
lean_closure_set(v___x_2813_, 0, v_fvars_2773_);
lean_closure_set(v___x_2813_, 1, v_binderName_2806_);
lean_closure_set(v___x_2813_, 2, v_binderType_2807_);
lean_closure_set(v___x_2813_, 3, v_body_2808_);
lean_closure_set(v___x_2813_, 4, v___x_2812_);
lean_closure_set(v___x_2813_, 5, v___f_2811_);
v_k_2787_ = v___x_2813_;
goto v___jp_2786_;
}
case 8:
{
uint8_t v_nondep_2814_; 
v_nondep_2814_ = lean_ctor_get_uint8(v_e_2772_, sizeof(void*)*4 + 8);
if (v_nondep_2814_ == 0)
{
lean_object* v_declName_2815_; lean_object* v_type_2816_; lean_object* v_value_2817_; lean_object* v_body_2818_; 
v_declName_2815_ = lean_ctor_get(v_e_2772_, 0);
lean_inc(v_declName_2815_);
v_type_2816_ = lean_ctor_get(v_e_2772_, 1);
lean_inc_ref(v_type_2816_);
v_value_2817_ = lean_ctor_get(v_e_2772_, 2);
lean_inc_ref(v_value_2817_);
v_body_2818_ = lean_ctor_get(v_e_2772_, 3);
lean_inc_ref(v_body_2818_);
return l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_2773_, v_e_2772_, v___x_2774_, v_declName_2815_, v_type_2816_, v_value_2817_, v_body_2818_, v_topLevel_2775_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
else
{
lean_object* v_declName_2821_; lean_object* v_type_2822_; lean_object* v_value_2823_; lean_object* v_body_2824_; 
v_declName_2821_ = lean_ctor_get(v_e_2772_, 0);
lean_inc(v_declName_2821_);
v_type_2822_ = lean_ctor_get(v_e_2772_, 1);
lean_inc_ref(v_type_2822_);
v_value_2823_ = lean_ctor_get(v_e_2772_, 2);
lean_inc_ref(v_value_2823_);
v_body_2824_ = lean_ctor_get(v_e_2772_, 3);
lean_inc_ref(v_body_2824_);
return l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_2773_, v_e_2772_, v___y_2776_, v_declName_2821_, v_type_2822_, v_value_2823_, v_body_2824_, v_topLevel_2775_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
}
case 10:
{
lean_object* v_data_2827_; lean_object* v_expr_2828_; lean_object* v___y_2829_; uint8_t v___y_2830_; 
v_data_2827_ = lean_ctor_get(v_e_2772_, 0);
v_expr_2828_ = lean_ctor_get(v_e_2772_, 1);
lean_inc_ref(v_expr_2828_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2773_, v_expr_2828_, v_topLevel_2775_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
v___y_2829_ = _res.v0;
v___y_2830_ = _res.v1;
}
if (v___y_2830_ == 0)
{
size_t v___x_2831_; size_t v___x_2832_; uint8_t v___x_2833_; 
v___x_2831_ = lean_ptr_addr(v_expr_2828_);
v___x_2832_ = lean_ptr_addr(v___y_2829_);
v___x_2833_ = lean_usize_dec_eq(v___x_2831_, v___x_2832_);
if (v___x_2833_ == 0)
{
lean_object* v___x_2834_; uint8_t v_tag_2835_; 
lean_inc(v_data_2827_);
lean_dec_ref_known(v_e_2772_, 2);
v___x_2834_ = l_Lean_Expr_mdata___override(v_data_2827_, v___y_2829_);
v_tag_2835_ = 0;
struct lean_results_1 _res = {v___x_2834_, v_tag_2835_};
return _res;
}
else
{
uint8_t v_tag_2836_; 
lean_dec(v___y_2829_);
v_tag_2836_ = 0;
struct lean_results_1 _res = {v_e_2772_, v_tag_2836_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2772_, 2);
struct lean_results_1 _res = {v___y_2829_, v___y_2830_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_2837_; lean_object* v_idx_2838_; lean_object* v_struct_2839_; lean_object* v___x_2840_; lean_object* v___f_2841_; 
v_typeName_2837_ = lean_ctor_get(v_e_2772_, 0);
v_idx_2838_ = lean_ctor_get(v_e_2772_, 1);
v_struct_2839_ = lean_ctor_get(v_e_2772_, 2);
v___x_2840_ = lean_box(v___y_2776_);
lean_inc_ref(v_e_2772_);
lean_inc(v_idx_2838_);
lean_inc(v_typeName_2837_);
lean_inc_ref(v_struct_2839_);
v___f_2841_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__2___boxed), 14, 6);
lean_closure_set(v___f_2841_, 0, v_fvars_2773_);
lean_closure_set(v___f_2841_, 1, v_struct_2839_);
lean_closure_set(v___f_2841_, 2, v___x_2840_);
lean_closure_set(v___f_2841_, 3, v_typeName_2837_);
lean_closure_set(v___f_2841_, 4, v_idx_2838_);
lean_closure_set(v___f_2841_, 5, v_e_2772_);
v_k_2787_ = v___f_2841_;
goto v___jp_2786_;
}
default: 
{
lean_object* v___x_2842_; 
lean_dec(v_fvars_2773_);
lean_dec_ref(v_e_2772_);
v___x_2842_ = lean_obj_once(&l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4, &l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4_once, _init_l_Lean_Meta_ExtractLets_extractCore___lam__3___closed__4);
return l_panic___at___00Lean_Meta_ExtractLets_extractCore_spec__4(v___x_2842_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
}
v___jp_2786_:
{
if (v_descend_2771_ == 0)
{
uint8_t v_tag_2788_; 
lean_dec_ref(v_k_2787_);
v_tag_2788_ = 0;
struct lean_results_1 _res = {v_e_2772_, v_tag_2788_};
return _res;
}
else
{
lean_object* v___x_2789_; 
lean_dec_ref(v_e_2772_);
lean_inc(v___y_2784_);
lean_inc_ref(v___y_2783_);
lean_inc(v___y_2782_);
lean_inc_ref(v___y_2781_);
lean_inc(v___y_2780_);
lean_inc(v___y_2779_);
lean_inc_ref(v___y_2778_);
v___x_2789_ = lean_apply_8(v_k_2787_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2789_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2789_);
lean_dec_ref(v___x_2789_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractCore___lam__3___boxed(lean_object* v_descend_2845_, lean_object* v_e_2846_, lean_object* v_fvars_2847_, lean_object* v___x_2848_, lean_object* v_topLevel_2849_, lean_object* v___y_2850_, lean_object* v_____r_2851_, lean_object* v___y_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_){
_start:
{
uint8_t v_descend_boxed_2860_; uint8_t v___x_38342__boxed_2861_; uint8_t v_topLevel_boxed_2862_; uint8_t v___y_38343__boxed_2863_; lean_object* v_res_2864_; 
v_descend_boxed_2860_ = lean_unbox(v_descend_2845_);
v___x_38342__boxed_2861_ = lean_unbox(v___x_2848_);
v_topLevel_boxed_2862_ = lean_unbox(v_topLevel_2849_);
v___y_38343__boxed_2863_ = lean_unbox(v___y_2850_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore___lam__3(v_descend_boxed_2860_, v_e_2846_, v_fvars_2847_, v___x_38342__boxed_2861_, v_topLevel_boxed_2862_, v___y_38343__boxed_2863_, v_____r_2851_, v___y_2852_, v___y_2853_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_);
v_res_2864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2864_, 0, _res.v0);
}
lean_dec(v___y_2858_);
lean_dec_ref(v___y_2857_);
lean_dec(v___y_2856_);
lean_dec_ref(v___y_2855_);
lean_dec(v___y_2854_);
lean_dec(v___y_2853_);
lean_dec_ref(v___y_2852_);
return v_res_2864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extractCore(lean_object* v_fvars_2865_, lean_object* v_e_2866_, uint8_t v_topLevel_2867_, lean_object* v_a_2868_, lean_object* v_a_2869_, lean_object* v_a_2870_, lean_object* v_a_2871_, lean_object* v_a_2872_, lean_object* v_a_2873_, lean_object* v_a_2874_){
_start:
{
lean_object* v___y_2877_; lean_object* v_a_2878_; lean_object* v___y_2884_; lean_object* v___y_2885_; lean_object* v___y_2888_; lean_object* v___y_2889_; uint8_t v___x_2892_; 
v___x_2892_ = l_Lean_Expr_isAtomic(v_e_2866_);
if (v___x_2892_ == 0)
{
uint8_t v_proofs_2893_; uint8_t v_types_2894_; uint8_t v_descend_2895_; lean_object* v___y_2897_; lean_object* v___y_2898_; uint8_t v___y_2908_; 
v_proofs_2893_ = lean_ctor_get_uint8(v_a_2868_, 0);
v_types_2894_ = lean_ctor_get_uint8(v_a_2868_, 1);
v_descend_2895_ = lean_ctor_get_uint8(v_a_2868_, 3);
if (v_descend_2895_ == 0)
{
if (v_topLevel_2867_ == 0)
{
uint8_t v_tag_2925_; 
lean_dec(v_fvars_2865_);
v_tag_2925_ = 0;
struct lean_results_1 _res = {v_e_2866_, v_tag_2925_};
return _res;
}
else
{
v___y_2908_ = v___x_2892_;
goto v___jp_2907_;
}
}
else
{
v___y_2908_ = v___x_2892_;
goto v___jp_2907_;
}
v___jp_2896_:
{
if (v_proofs_2893_ == 0)
{
lean_object* v___y_2899_; uint8_t v___y_2900_; 
lean_inc_ref(v_e_2866_);
{
struct lean_results_1 _res = l_Lean_Meta_isProof(v_e_2866_, v_a_2871_, v_a_2872_, v_a_2873_, v_a_2874_);
v___y_2899_ = _res.v0;
v___y_2900_ = _res.v1;
}
if (v___y_2900_ == 0)
{
uint8_t v___x_2901_; 
v___x_2901_ = lean_unbox(v___y_2899_);
lean_dec(v___y_2899_);
if (v___x_2901_ == 0)
{
lean_object* v___x_2902_; lean_object* v___x_2903_; 
lean_dec_ref(v_e_2866_);
v___x_2902_ = lean_box(0);
lean_inc(v_a_2874_);
lean_inc_ref(v_a_2873_);
lean_inc(v_a_2872_);
lean_inc_ref(v_a_2871_);
lean_inc(v_a_2870_);
lean_inc(v_a_2869_);
lean_inc_ref(v_a_2868_);
v___x_2903_ = lean_apply_9(v___y_2897_, v___x_2902_, v_a_2868_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_, v_a_2874_, lean_box(0));
v___y_2884_ = v___y_2898_;
v___y_2885_ = v___x_2903_;
goto v___jp_2883_;
}
else
{
lean_dec_ref(v___y_2897_);
v___y_2877_ = v___y_2898_;
v_a_2878_ = v_e_2866_;
goto v___jp_2876_;
}
}
else
{
uint8_t v_tag_2904_; 
lean_dec_ref(v___y_2898_);
lean_dec_ref(v___y_2897_);
lean_dec_ref(v_e_2866_);
v_tag_2904_ = 1;
struct lean_results_1 _res = {v___y_2899_, v_tag_2904_};
return _res;
}
}
else
{
lean_object* v___x_2905_; lean_object* v___x_2906_; 
lean_dec_ref(v_e_2866_);
v___x_2905_ = lean_box(0);
lean_inc(v_a_2874_);
lean_inc_ref(v_a_2873_);
lean_inc(v_a_2872_);
lean_inc_ref(v_a_2871_);
lean_inc(v_a_2870_);
lean_inc(v_a_2869_);
lean_inc_ref(v_a_2868_);
v___x_2906_ = lean_apply_9(v___y_2897_, v___x_2905_, v_a_2868_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_, v_a_2874_, lean_box(0));
v___y_2884_ = v___y_2898_;
v___y_2885_ = v___x_2906_;
goto v___jp_2883_;
}
}
v___jp_2907_:
{
lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; 
v___x_2909_ = lean_box(v_topLevel_2867_);
lean_inc_ref(v_e_2866_);
v___x_2910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2910_, 0, v___x_2909_);
lean_ctor_set(v___x_2910_, 1, v_e_2866_);
v___x_2911_ = lean_st_ref_get(v_a_2869_);
v___x_2912_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v___x_2911_, v___x_2910_);
lean_dec(v___x_2911_);
if (!lean_is_scalar(v___x_2912_))
{
lean_object* v_val_2923_; uint8_t v_tag_2924_; 
lean_dec_ref_known(v___x_2910_, 2);
lean_dec_ref(v_e_2866_);
lean_dec(v_fvars_2865_);
v_val_2923_ = lean_ctor_get(v___x_2912_, 0);
lean_inc(v_val_2923_);
lean_dec_ref_known(v___x_2912_, 1);
v_tag_2924_ = 0;
struct lean_results_1 _res = {v_val_2923_, v_tag_2924_};
return _res;
}
else
{
uint8_t v___x_2913_; 
v___x_2913_ = l_Lean_Meta_ExtractLets_containsLet(v_e_2866_);
if (v___x_2913_ == 0)
{
lean_dec(v_fvars_2865_);
v___y_2877_ = v___x_2910_;
v_a_2878_ = v_e_2866_;
goto v___jp_2876_;
}
else
{
lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___f_2918_; lean_object* v___x_2919_; lean_object* v___f_2920_; 
v___x_2914_ = lean_box(v_descend_2895_);
v___x_2915_ = lean_box(v___x_2913_);
v___x_2916_ = lean_box(v_topLevel_2867_);
v___x_2917_ = lean_box(v___y_2908_);
lean_inc_ref_n(v_e_2866_, 2);
v___f_2918_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__3___boxed), 15, 6);
lean_closure_set(v___f_2918_, 0, v___x_2914_);
lean_closure_set(v___f_2918_, 1, v_e_2866_);
lean_closure_set(v___f_2918_, 2, v_fvars_2865_);
lean_closure_set(v___f_2918_, 3, v___x_2915_);
lean_closure_set(v___f_2918_, 4, v___x_2916_);
lean_closure_set(v___f_2918_, 5, v___x_2917_);
v___x_2919_ = lean_box(v_types_2894_);
lean_inc_ref(v___f_2918_);
v___f_2920_ = lean_alloc_closure((void*)(l_Lean_Meta_ExtractLets_extractCore___lam__4___boxed), 12, 3);
lean_closure_set(v___f_2920_, 0, v___x_2919_);
lean_closure_set(v___f_2920_, 1, v_e_2866_);
lean_closure_set(v___f_2920_, 2, v___f_2918_);
if (v_topLevel_2867_ == 0)
{
lean_dec_ref(v___f_2918_);
v___y_2897_ = v___f_2920_;
v___y_2898_ = v___x_2910_;
goto v___jp_2896_;
}
else
{
uint8_t v___x_2921_; 
v___x_2921_ = l_Lean_Expr_isLet(v_e_2866_);
if (v___x_2921_ == 0)
{
uint8_t v___x_2922_; 
v___x_2922_ = l_Lean_Expr_isMData(v_e_2866_);
if (v___x_2922_ == 0)
{
lean_dec_ref(v___f_2918_);
v___y_2897_ = v___f_2920_;
v___y_2898_ = v___x_2910_;
goto v___jp_2896_;
}
else
{
lean_dec_ref(v___f_2920_);
lean_dec_ref(v_e_2866_);
v___y_2888_ = v___x_2910_;
v___y_2889_ = v___f_2918_;
goto v___jp_2887_;
}
}
else
{
lean_dec_ref(v___f_2920_);
lean_dec_ref(v_e_2866_);
v___y_2888_ = v___x_2910_;
v___y_2889_ = v___f_2918_;
goto v___jp_2887_;
}
}
}
}
}
}
else
{
uint8_t v_tag_2926_; 
lean_dec(v_fvars_2865_);
v_tag_2926_ = 0;
struct lean_results_1 _res = {v_e_2866_, v_tag_2926_};
return _res;
}
v___jp_2876_:
{
lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; uint8_t v_tag_2882_; 
v___x_2879_ = lean_st_ref_take(v_a_2869_);
lean_inc_ref(v_a_2878_);
v___x_2880_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(v___x_2879_, v___y_2877_, v_a_2878_);
v___x_2881_ = lean_st_ref_put(v_a_2869_, v___x_2880_);
v_tag_2882_ = 0;
struct lean_results_1 _res = {v_a_2878_, v_tag_2882_};
return _res;
}
v___jp_2883_:
{
if (lean_ptr_tag(v___y_2885_) == 0)
{
lean_object* v_a_2886_; 
v_a_2886_ = lean_ctor_get(v___y_2885_, 0);
lean_inc(v_a_2886_);
lean_dec_ref_known(v___y_2885_, 1);
v___y_2877_ = v___y_2884_;
v_a_2878_ = v_a_2886_;
goto v___jp_2876_;
}
else
{
lean_dec_ref(v___y_2884_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2885_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2885_);
lean_dec_ref(v___y_2885_);
return _res;
}
}
v___jp_2887_:
{
lean_object* v___x_2890_; lean_object* v___x_2891_; 
v___x_2890_ = lean_box(0);
lean_inc(v_a_2874_);
lean_inc_ref(v_a_2873_);
lean_inc(v_a_2872_);
lean_inc_ref(v_a_2871_);
lean_inc(v_a_2870_);
lean_inc(v_a_2869_);
lean_inc_ref(v_a_2868_);
v___x_2891_ = lean_apply_9(v___y_2889_, v___x_2890_, v_a_2868_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_, v_a_2874_, lean_box(0));
v___y_2884_ = v___y_2888_;
v___y_2885_ = v___x_2891_;
goto v___jp_2883_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extractCore___lam__2(lean_object* v_fvars_2927_, lean_object* v_struct_2928_, uint8_t v___y_2929_, lean_object* v_typeName_2930_, lean_object* v_idx_2931_, lean_object* v_e_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_){
_start:
{
lean_object* v___y_2941_; uint8_t v___y_2942_; 
lean_inc_ref(v_struct_2928_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractCore(v_fvars_2927_, v_struct_2928_, v___y_2929_, v___y_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
v___y_2941_ = _res.v0;
v___y_2942_ = _res.v1;
}
if (v___y_2942_ == 0)
{
size_t v___x_2943_; size_t v___x_2944_; uint8_t v___x_2945_; 
v___x_2943_ = lean_ptr_addr(v_struct_2928_);
lean_dec_ref(v_struct_2928_);
v___x_2944_ = lean_ptr_addr(v___y_2941_);
v___x_2945_ = lean_usize_dec_eq(v___x_2943_, v___x_2944_);
if (v___x_2945_ == 0)
{
lean_object* v___x_2946_; uint8_t v_tag_2947_; 
lean_dec_ref(v_e_2932_);
v___x_2946_ = l_Lean_Expr_proj___override(v_typeName_2930_, v_idx_2931_, v___y_2941_);
v_tag_2947_ = 0;
struct lean_results_1 _res = {v___x_2946_, v_tag_2947_};
return _res;
}
else
{
uint8_t v_tag_2948_; 
lean_dec(v___y_2941_);
lean_dec(v_idx_2931_);
lean_dec(v_typeName_2930_);
v_tag_2948_ = 0;
struct lean_results_1 _res = {v_e_2932_, v_tag_2948_};
return _res;
}
}
else
{
lean_dec_ref(v_e_2932_);
lean_dec(v_idx_2931_);
lean_dec(v_typeName_2930_);
lean_dec_ref(v_struct_2928_);
struct lean_results_1 _res = {v___y_2941_, v___y_2942_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7___boxed(lean_object* v_fvars_2949_, lean_object* v_sz_2950_, lean_object* v_i_2951_, lean_object* v_bs_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_){
_start:
{
size_t v_sz_boxed_2961_; size_t v_i_boxed_2962_; lean_object* v_res_2963_; 
v_sz_boxed_2961_ = lean_unbox_usize(v_sz_2950_);
lean_dec(v_sz_2950_);
v_i_boxed_2962_ = lean_unbox_usize(v_i_2951_);
lean_dec(v_i_2951_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__7(v_fvars_2949_, v_sz_boxed_2961_, v_i_boxed_2962_, v_bs_2952_, v___y_2953_, v___y_2954_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_, v___y_2959_);
v_res_2963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2963_, 0, _res.v0);
}
lean_dec(v___y_2959_);
lean_dec_ref(v___y_2958_);
lean_dec(v___y_2957_);
lean_dec_ref(v___y_2956_);
lean_dec(v___y_2955_);
lean_dec(v___y_2954_);
lean_dec_ref(v___y_2953_);
return v_res_2963_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg___boxed(lean_object* v_upperBound_2964_, lean_object* v_fst_2965_, lean_object* v_fvars_2966_, lean_object* v_a_2967_, lean_object* v_b_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_){
_start:
{
lean_object* v_res_2977_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(v_upperBound_2964_, v_fst_2965_, v_fvars_2966_, v_a_2967_, v_b_2968_, v___y_2969_, v___y_2970_, v___y_2971_, v___y_2972_, v___y_2973_, v___y_2974_, v___y_2975_);
v_res_2977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2977_, 0, _res.v0);
}
lean_dec(v___y_2975_);
lean_dec_ref(v___y_2974_);
lean_dec(v___y_2973_);
lean_dec_ref(v___y_2972_);
lean_dec(v___y_2971_);
lean_dec(v___y_2970_);
lean_dec_ref(v___y_2969_);
lean_dec_ref(v_fst_2965_);
lean_dec(v_upperBound_2964_);
return v_res_2977_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike___boxed(lean_object* v_fvars_2978_, lean_object* v_e_2979_, lean_object* v_isLet_2980_, lean_object* v_n_2981_, lean_object* v_t_2982_, lean_object* v_v_2983_, lean_object* v_b_2984_, lean_object* v_topLevel_2985_, lean_object* v_a_2986_, lean_object* v_a_2987_, lean_object* v_a_2988_, lean_object* v_a_2989_, lean_object* v_a_2990_, lean_object* v_a_2991_, lean_object* v_a_2992_, lean_object* v_a_2993_){
_start:
{
uint8_t v_isLet_boxed_2994_; uint8_t v_topLevel_boxed_2995_; lean_object* v_res_2996_; 
v_isLet_boxed_2994_ = lean_unbox(v_isLet_2980_);
v_topLevel_boxed_2995_ = lean_unbox(v_topLevel_2985_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike(v_fvars_2978_, v_e_2979_, v_isLet_boxed_2994_, v_n_2981_, v_t_2982_, v_v_2983_, v_b_2984_, v_topLevel_boxed_2995_, v_a_2986_, v_a_2987_, v_a_2988_, v_a_2989_, v_a_2990_, v_a_2991_, v_a_2992_);
v_res_2996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2996_, 0, _res.v0);
}
lean_dec(v_a_2992_);
lean_dec_ref(v_a_2991_);
lean_dec(v_a_2990_);
lean_dec_ref(v_a_2989_);
lean_dec(v_a_2988_);
lean_dec(v_a_2987_);
lean_dec_ref(v_a_2986_);
return v_res_2996_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10(lean_object* v_00_u03b1_2997_, lean_object* v_name_2998_, lean_object* v_type_2999_, lean_object* v_val_3000_, lean_object* v_k_3001_, uint8_t v_nondep_3002_, uint8_t v_kind_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___redArg(v_name_2998_, v_type_2999_, v_val_3000_, v_k_3001_, v_nondep_3002_, v_kind_3003_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10___boxed(lean_object* v_00_u03b1_3014_, lean_object* v_name_3015_, lean_object* v_type_3016_, lean_object* v_val_3017_, lean_object* v_k_3018_, lean_object* v_nondep_3019_, lean_object* v_kind_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_){
_start:
{
uint8_t v_nondep_boxed_3029_; uint8_t v_kind_boxed_3030_; lean_object* v_res_3031_; 
v_nondep_boxed_3029_ = lean_unbox(v_nondep_3019_);
v_kind_boxed_3030_ = lean_unbox(v_kind_3020_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__10(v_00_u03b1_3014_, v_name_3015_, v_type_3016_, v_val_3017_, v_k_3018_, v_nondep_boxed_3029_, v_kind_boxed_3030_, v___y_3021_, v___y_3022_, v___y_3023_, v___y_3024_, v___y_3025_, v___y_3026_, v___y_3027_);
v_res_3031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3031_, 0, _res.v0);
}
lean_dec(v___y_3027_);
lean_dec_ref(v___y_3026_);
lean_dec(v___y_3025_);
lean_dec_ref(v___y_3024_);
lean_dec(v___y_3023_);
lean_dec(v___y_3022_);
lean_dec_ref(v___y_3021_);
return v_res_3031_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2(lean_object* v_00_u03b2_3032_, lean_object* v_m_3033_, lean_object* v_a_3034_, lean_object* v_b_3035_){
_start:
{
lean_object* v___x_3036_; 
v___x_3036_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2___redArg(v_m_3033_, v_a_3034_, v_b_3035_);
return v___x_3036_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3(lean_object* v_00_u03b2_3037_, lean_object* v_m_3038_, lean_object* v_a_3039_){
_start:
{
lean_object* v___x_3040_; 
v___x_3040_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___redArg(v_m_3038_, v_a_3039_);
return v___x_3040_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3___boxed(lean_object* v_00_u03b2_3041_, lean_object* v_m_3042_, lean_object* v_a_3043_){
_start:
{
lean_object* v_res_3044_; 
v_res_3044_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3(v_00_u03b2_3041_, v_m_3042_, v_a_3043_);
lean_dec_ref(v_a_3043_);
lean_dec_ref(v_m_3042_);
return v_res_3044_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6(lean_object* v_upperBound_3045_, lean_object* v_fst_3046_, lean_object* v_fvars_3047_, lean_object* v_inst_3048_, lean_object* v_R_3049_, lean_object* v_a_3050_, lean_object* v_b_3051_, lean_object* v_c_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___redArg(v_upperBound_3045_, v_fst_3046_, v_fvars_3047_, v_a_3050_, v_b_3051_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6___boxed(lean_object* v_upperBound_3063_, lean_object* v_fst_3064_, lean_object* v_fvars_3065_, lean_object* v_inst_3066_, lean_object* v_R_3067_, lean_object* v_a_3068_, lean_object* v_b_3069_, lean_object* v_c_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_, lean_object* v___y_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_){
_start:
{
lean_object* v_res_3079_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractApp_spec__6(v_upperBound_3063_, v_fst_3064_, v_fvars_3065_, v_inst_3066_, v_R_3067_, v_a_3068_, v_b_3069_, v_c_3070_, v___y_3071_, v___y_3072_, v___y_3073_, v___y_3074_, v___y_3075_, v___y_3076_, v___y_3077_);
v_res_3079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3079_, 0, _res.v0);
}
lean_dec(v___y_3077_);
lean_dec_ref(v___y_3076_);
lean_dec(v___y_3075_);
lean_dec_ref(v___y_3074_);
lean_dec(v___y_3073_);
lean_dec(v___y_3072_);
lean_dec_ref(v___y_3071_);
lean_dec_ref(v_fst_3064_);
lean_dec(v_upperBound_3063_);
return v_res_3079_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11(lean_object* v_00_u03b2_3080_, lean_object* v_m_3081_, lean_object* v_a_3082_){
_start:
{
lean_object* v___x_3083_; 
v___x_3083_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___redArg(v_m_3081_, v_a_3082_);
return v___x_3083_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11___boxed(lean_object* v_00_u03b2_3084_, lean_object* v_m_3085_, lean_object* v_a_3086_){
_start:
{
lean_object* v_res_3087_; 
v_res_3087_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11(v_00_u03b2_3084_, v_m_3085_, v_a_3086_);
lean_dec_ref(v_a_3086_);
lean_dec_ref(v_m_3085_);
return v_res_3087_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2(lean_object* v_00_u03b2_3088_, lean_object* v_a_3089_, lean_object* v_x_3090_){
_start:
{
uint8_t v___x_3091_; 
v___x_3091_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___redArg(v_a_3089_, v_x_3090_);
return v___x_3091_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2___boxed(lean_object* v_00_u03b2_3092_, lean_object* v_a_3093_, lean_object* v_x_3094_){
_start:
{
uint8_t v_res_3095_; lean_object* v_r_3096_; 
v_res_3095_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__2(v_00_u03b2_3092_, v_a_3093_, v_x_3094_);
lean_dec(v_x_3094_);
lean_dec_ref(v_a_3093_);
v_r_3096_ = lean_box(v_res_3095_);
return v_r_3096_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3(lean_object* v_00_u03b2_3097_, lean_object* v_data_3098_){
_start:
{
lean_object* v___x_3099_; 
v___x_3099_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3___redArg(v_data_3098_);
return v___x_3099_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4(lean_object* v_00_u03b2_3100_, lean_object* v_a_3101_, lean_object* v_b_3102_, lean_object* v_x_3103_){
_start:
{
lean_object* v___x_3104_; 
v___x_3104_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__4___redArg(v_a_3101_, v_b_3102_, v_x_3103_);
return v___x_3104_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6(lean_object* v_00_u03b2_3105_, lean_object* v_a_3106_, lean_object* v_x_3107_){
_start:
{
lean_object* v___x_3108_; 
v___x_3108_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___redArg(v_a_3106_, v_x_3107_);
return v___x_3108_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6___boxed(lean_object* v_00_u03b2_3109_, lean_object* v_a_3110_, lean_object* v_x_3111_){
_start:
{
lean_object* v_res_3112_; 
v_res_3112_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_ExtractLets_extractCore_spec__3_spec__6(v_00_u03b2_3109_, v_a_3110_, v_x_3111_);
lean_dec(v_x_3111_);
lean_dec_ref(v_a_3110_);
return v_res_3112_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15(lean_object* v_00_u03b2_3113_, lean_object* v_a_3114_, lean_object* v_x_3115_){
_start:
{
lean_object* v___x_3116_; 
v___x_3116_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___redArg(v_a_3114_, v_x_3115_);
return v___x_3116_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15___boxed(lean_object* v_00_u03b2_3117_, lean_object* v_a_3118_, lean_object* v_x_3119_){
_start:
{
lean_object* v_res_3120_; 
v_res_3120_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_ExtractLets_extractCore_extractLetLike_spec__11_spec__15(v_00_u03b2_3117_, v_a_3118_, v_x_3119_);
lean_dec(v_x_3119_);
lean_dec_ref(v_a_3118_);
return v_res_3120_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9(lean_object* v_00_u03b2_3121_, lean_object* v_i_3122_, lean_object* v_source_3123_, lean_object* v_target_3124_){
_start:
{
lean_object* v___x_3125_; 
v___x_3125_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9___redArg(v_i_3122_, v_source_3123_, v_target_3124_);
return v___x_3125_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14(lean_object* v_00_u03b2_3126_, lean_object* v_x_3127_, lean_object* v_x_3128_){
_start:
{
lean_object* v___x_3129_; 
v___x_3129_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_ExtractLets_extractCore_spec__2_spec__3_spec__9_spec__14___redArg(v_x_3127_, v_x_3128_);
return v___x_3129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extractTopLevel(lean_object* v_e_3130_, lean_object* v_a_3131_, lean_object* v_a_3132_, lean_object* v_a_3133_, lean_object* v_a_3134_, lean_object* v_a_3135_, lean_object* v_a_3136_, lean_object* v_a_3137_){
_start:
{
lean_object* v___y_3139_; uint8_t v___y_3140_; lean_object* v___x_3141_; uint8_t v___x_3142_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_ExtractLets_initializeValueMap_spec__0___redArg(v_e_3130_, v_a_3135_);
v___y_3139_ = _res.v0;
v___y_3140_ = _res.v1;
}
v___x_3141_ = lean_box(0);
v___x_3142_ = 1;
return l_Lean_Meta_ExtractLets_extractCore(v___x_3141_, v___y_3139_, v___x_3142_, v_a_3131_, v_a_3132_, v_a_3133_, v_a_3134_, v_a_3135_, v_a_3136_, v_a_3137_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extractTopLevel___boxed(lean_object* v_e_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_, lean_object* v_a_3150_, lean_object* v_a_3151_, lean_object* v_a_3152_, lean_object* v_a_3153_){
_start:
{
lean_object* v_res_3154_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractTopLevel(v_e_3145_, v_a_3146_, v_a_3147_, v_a_3148_, v_a_3149_, v_a_3150_, v_a_3151_, v_a_3152_);
v_res_3154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3154_, 0, _res.v0);
}
lean_dec(v_a_3152_);
lean_dec_ref(v_a_3151_);
lean_dec(v_a_3150_);
lean_dec_ref(v_a_3149_);
lean_dec(v_a_3148_);
lean_dec(v_a_3147_);
lean_dec_ref(v_a_3146_);
return v_res_3154_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(size_t v_sz_3155_, size_t v_i_3156_, lean_object* v_bs_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_){
_start:
{
uint8_t v___x_3166_; 
v___x_3166_ = lean_usize_dec_lt(v_i_3156_, v_sz_3155_);
if (v___x_3166_ == 0)
{
uint8_t v_tag_3167_; 
v_tag_3167_ = 0;
struct lean_results_1 _res = {v_bs_3157_, v_tag_3167_};
return _res;
}
else
{
lean_object* v_v_3168_; lean_object* v___x_3169_; lean_object* v_bs_x27_3170_; lean_object* v___y_3171_; uint8_t v___y_3172_; 
v_v_3168_ = lean_array_uget(v_bs_3157_, v_i_3156_);
v___x_3169_ = lean_unsigned_to_nat(0u);
v_bs_x27_3170_ = lean_array_uset(v_bs_3157_, v_i_3156_, v___x_3169_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extractTopLevel(v_v_3168_, v___y_3158_, v___y_3159_, v___y_3160_, v___y_3161_, v___y_3162_, v___y_3163_, v___y_3164_);
v___y_3171_ = _res.v0;
v___y_3172_ = _res.v1;
}
if (v___y_3172_ == 0)
{
size_t v___x_3173_; size_t v___x_3174_; lean_object* v___x_3175_; 
v___x_3173_ = ((size_t)1ULL);
v___x_3174_ = lean_usize_add(v_i_3156_, v___x_3173_);
v___x_3175_ = lean_array_uset(v_bs_x27_3170_, v_i_3156_, v___y_3171_);
v_i_3156_ = v___x_3174_;
v_bs_3157_ = v___x_3175_;
goto _start;
}
else
{
uint8_t v_tag_3178_; 
lean_dec_ref(v_bs_x27_3170_);
v_tag_3178_ = 1;
struct lean_results_1 _res = {v___y_3171_, v_tag_3178_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0___boxed(lean_object* v_sz_3179_, lean_object* v_i_3180_, lean_object* v_bs_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_){
_start:
{
size_t v_sz_boxed_3190_; size_t v_i_boxed_3191_; lean_object* v_res_3192_; 
v_sz_boxed_3190_ = lean_unbox_usize(v_sz_3179_);
lean_dec(v_sz_3179_);
v_i_boxed_3191_ = lean_unbox_usize(v_i_3180_);
lean_dec(v_i_3180_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(v_sz_boxed_3190_, v_i_boxed_3191_, v_bs_3181_, v___y_3182_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_);
v_res_3192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3192_, 0, _res.v0);
}
lean_dec(v___y_3188_);
lean_dec_ref(v___y_3187_);
lean_dec(v___y_3186_);
lean_dec_ref(v___y_3185_);
lean_dec(v___y_3184_);
lean_dec(v___y_3183_);
lean_dec_ref(v___y_3182_);
return v_res_3192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ExtractLets_extract(lean_object* v_es_3193_, lean_object* v_a_3194_, lean_object* v_a_3195_, lean_object* v_a_3196_, lean_object* v_a_3197_, lean_object* v_a_3198_, lean_object* v_a_3199_, lean_object* v_a_3200_){
_start:
{
lean_object* v___y_3203_; lean_object* v___y_3204_; lean_object* v___y_3205_; lean_object* v___y_3206_; lean_object* v___y_3207_; lean_object* v___y_3208_; lean_object* v___y_3209_; uint8_t v_merge_3214_; 
v_merge_3214_ = lean_ctor_get_uint8(v_a_3194_, 6);
if (v_merge_3214_ == 0)
{
v___y_3203_ = v_a_3194_;
v___y_3204_ = v_a_3195_;
v___y_3205_ = v_a_3196_;
v___y_3206_ = v_a_3197_;
v___y_3207_ = v_a_3198_;
v___y_3208_ = v_a_3199_;
v___y_3209_ = v_a_3200_;
goto v___jp_3202_;
}
else
{
uint8_t v_useContext_3215_; 
v_useContext_3215_ = lean_ctor_get_uint8(v_a_3194_, 7);
if (v_useContext_3215_ == 0)
{
v___y_3203_ = v_a_3194_;
v___y_3204_ = v_a_3195_;
v___y_3205_ = v_a_3196_;
v___y_3206_ = v_a_3197_;
v___y_3207_ = v_a_3198_;
v___y_3208_ = v_a_3199_;
v___y_3209_ = v_a_3200_;
goto v___jp_3202_;
}
else
{
lean_object* v___y_3216_; uint8_t v___y_3217_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_initializeValueMap(v_a_3194_, v_a_3195_, v_a_3196_, v_a_3197_, v_a_3198_, v_a_3199_, v_a_3200_);
v___y_3216_ = _res.v0;
v___y_3217_ = _res.v1;
}
if (v___y_3217_ == 0)
{
lean_dec(v___y_3216_);
v___y_3203_ = v_a_3194_;
v___y_3204_ = v_a_3195_;
v___y_3205_ = v_a_3196_;
v___y_3206_ = v_a_3197_;
v___y_3207_ = v_a_3198_;
v___y_3208_ = v_a_3199_;
v___y_3209_ = v_a_3200_;
goto v___jp_3202_;
}
else
{
uint8_t v_tag_3218_; 
lean_dec_ref(v_es_3193_);
v_tag_3218_ = 1;
struct lean_results_1 _res = {v___y_3216_, v_tag_3218_};
return _res;
}
}
}
v___jp_3202_:
{
size_t v_sz_3210_; size_t v___x_3211_; 
v_sz_3210_ = lean_array_size(v_es_3193_);
v___x_3211_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_extract_spec__0(v_sz_3210_, v___x_3211_, v_es_3193_, v___y_3203_, v___y_3204_, v___y_3205_, v___y_3206_, v___y_3207_, v___y_3208_, v___y_3209_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ExtractLets_extract___boxed(lean_object* v_es_3219_, lean_object* v_a_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_, lean_object* v_a_3224_, lean_object* v_a_3225_, lean_object* v_a_3226_, lean_object* v_a_3227_){
_start:
{
lean_object* v_res_3228_; 
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extract(v_es_3219_, v_a_3220_, v_a_3221_, v_a_3222_, v_a_3223_, v_a_3224_, v_a_3225_, v_a_3226_);
v_res_3228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3228_, 0, _res.v0);
}
lean_dec(v_a_3226_);
lean_dec_ref(v_a_3225_);
lean_dec(v_a_3224_);
lean_dec_ref(v_a_3223_);
lean_dec(v_a_3222_);
lean_dec(v_a_3221_);
lean_dec_ref(v_a_3220_);
return v_res_3228_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(lean_object* v_decls_3229_, lean_object* v_x_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_){
_start:
{
lean_object* v___y_3236_; uint8_t v___y_3237_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_3229_, v_x_3230_, v___y_3231_, v___y_3232_, v___y_3233_, v___y_3234_);
v___y_3236_ = _res.v0;
v___y_3237_ = _res.v1;
}
if (v___y_3237_ == 0)
{
uint8_t v_tag_3238_; 
v_tag_3238_ = 0;
struct lean_results_1 _res = {v___y_3236_, v_tag_3238_};
return _res;
}
else
{
uint8_t v_tag_3239_; 
v_tag_3239_ = 1;
struct lean_results_1 _res = {v___y_3236_, v_tag_3239_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg___boxed(lean_object* v_decls_3240_, lean_object* v_x_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_){
_start:
{
lean_object* v_res_3247_; 
{
struct lean_results_1 _res = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v_decls_3240_, v_x_3241_, v___y_3242_, v___y_3243_, v___y_3244_, v___y_3245_);
v_res_3247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3247_, 0, _res.v0);
}
lean_dec(v___y_3245_);
lean_dec_ref(v___y_3244_);
lean_dec(v___y_3243_);
lean_dec_ref(v___y_3242_);
return v_res_3247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1(lean_object* v_00_u03b1_3248_, lean_object* v_decls_3249_, lean_object* v_x_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_){
_start:
{
return l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v_decls_3249_, v_x_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___boxed(lean_object* v_00_u03b1_3258_, lean_object* v_decls_3259_, lean_object* v_x_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_){
_start:
{
lean_object* v_res_3266_; 
{
struct lean_results_1 _res = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1(v_00_u03b1_3258_, v_decls_3259_, v_x_3260_, v___y_3261_, v___y_3262_, v___y_3263_, v___y_3264_);
v_res_3266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3266_, 0, _res.v0);
}
lean_dec(v___y_3264_);
lean_dec_ref(v___y_3263_);
lean_dec(v___y_3262_);
lean_dec_ref(v___y_3261_);
return v_res_3266_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(size_t v_sz_3267_, size_t v_i_3268_, lean_object* v_bs_3269_){
_start:
{
uint8_t v___x_3270_; 
v___x_3270_ = lean_usize_dec_lt(v_i_3268_, v_sz_3267_);
if (v___x_3270_ == 0)
{
return v_bs_3269_;
}
else
{
lean_object* v_v_3271_; lean_object* v___x_3272_; lean_object* v_bs_x27_3273_; lean_object* v___x_3274_; size_t v___x_3275_; size_t v___x_3276_; lean_object* v___x_3277_; 
v_v_3271_ = lean_array_uget(v_bs_3269_, v_i_3268_);
v___x_3272_ = lean_unsigned_to_nat(0u);
v_bs_x27_3273_ = lean_array_uset(v_bs_3269_, v_i_3268_, v___x_3272_);
v___x_3274_ = l_Lean_LocalDecl_fvarId(v_v_3271_);
lean_dec(v_v_3271_);
v___x_3275_ = ((size_t)1ULL);
v___x_3276_ = lean_usize_add(v_i_3268_, v___x_3275_);
v___x_3277_ = lean_array_uset(v_bs_x27_3273_, v_i_3268_, v___x_3274_);
v_i_3268_ = v___x_3276_;
v_bs_3269_ = v___x_3277_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0___boxed(lean_object* v_sz_3279_, lean_object* v_i_3280_, lean_object* v_bs_3281_){
_start:
{
size_t v_sz_boxed_3282_; size_t v_i_boxed_3283_; lean_object* v_res_3284_; 
v_sz_boxed_3282_ = lean_unbox_usize(v_sz_3279_);
lean_dec(v_sz_3279_);
v_i_boxed_3283_ = lean_unbox_usize(v_i_3280_);
lean_dec(v_i_3280_);
v_res_3284_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(v_sz_boxed_3282_, v_i_boxed_3283_, v_bs_3281_);
return v_res_3284_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0(void){
_start:
{
lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; 
v___x_3285_ = lean_box(0);
v___x_3286_ = lean_unsigned_to_nat(16u);
v___x_3287_ = lean_mk_array(v___x_3286_, v___x_3285_);
return v___x_3287_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1(void){
_start:
{
lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; 
v___x_3288_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__0);
v___x_3289_ = lean_unsigned_to_nat(0u);
v___x_3290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3290_, 0, v___x_3289_);
lean_ctor_set(v___x_3290_, 1, v___x_3288_);
return v___x_3290_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(lean_object* v_es_3291_, lean_object* v_givenNames_3292_, lean_object* v_k_3293_, lean_object* v_config_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_, lean_object* v_a_3297_, lean_object* v_a_3298_){
_start:
{
lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___y_3305_; uint8_t v___y_3306_; 
v___x_3300_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3301_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_3302_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3302_, 0, v_givenNames_3292_);
lean_ctor_set(v___x_3302_, 1, v___x_3301_);
lean_ctor_set(v___x_3302_, 2, v___x_3300_);
v___x_3303_ = lean_st_mk_ref(v___x_3302_);
v___x_3304_ = lean_st_mk_ref(v___x_3300_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extract(v_es_3291_, v_config_3294_, v___x_3304_, v___x_3303_, v_a_3295_, v_a_3296_, v_a_3297_, v_a_3298_);
v___y_3305_ = _res.v0;
v___y_3306_ = _res.v1;
}
if (v___y_3306_ == 0)
{
lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v_givenNames_3309_; lean_object* v_decls_3310_; size_t v_sz_3311_; size_t v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; size_t v_sz_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; 
v___x_3307_ = lean_st_ref_get(v___x_3304_);
lean_dec(v___x_3304_);
lean_dec(v___x_3307_);
v___x_3308_ = lean_st_ref_get(v___x_3303_);
lean_dec(v___x_3303_);
v_givenNames_3309_ = lean_ctor_get(v___x_3308_, 0);
lean_inc(v_givenNames_3309_);
v_decls_3310_ = lean_ctor_get(v___x_3308_, 1);
lean_inc_ref(v_decls_3310_);
lean_dec(v___x_3308_);
v_sz_3311_ = lean_array_size(v_decls_3310_);
v___x_3312_ = ((size_t)0ULL);
v___x_3313_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ExtractLets_withEnsuringDeclsInContext___at___00Lean_Meta_ExtractLets_withDeclInContext_spec__1_spec__1(v_sz_3311_, v___x_3312_, v_decls_3310_);
lean_inc_ref(v___x_3313_);
v___x_3314_ = lean_array_to_list(v___x_3313_);
v_sz_3315_ = lean_array_size(v___x_3313_);
v___x_3316_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__0(v_sz_3315_, v___x_3312_, v___x_3313_);
v___x_3317_ = lean_apply_3(v_k_3293_, v___x_3316_, v___y_3305_, v_givenNames_3309_);
return l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp_spec__1___redArg(v___x_3314_, v___x_3317_, v_a_3295_, v_a_3296_, v_a_3297_, v_a_3298_);
}
else
{
uint8_t v_tag_3320_; 
lean_dec(v___x_3304_);
lean_dec(v___x_3303_);
lean_dec_ref(v_k_3293_);
v_tag_3320_ = 1;
struct lean_results_1 _res = {v___y_3305_, v_tag_3320_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___boxed(lean_object* v_es_3321_, lean_object* v_givenNames_3322_, lean_object* v_k_3323_, lean_object* v_config_3324_, lean_object* v_a_3325_, lean_object* v_a_3326_, lean_object* v_a_3327_, lean_object* v_a_3328_, lean_object* v_a_3329_){
_start:
{
lean_object* v_res_3330_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3321_, v_givenNames_3322_, v_k_3323_, v_config_3324_, v_a_3325_, v_a_3326_, v_a_3327_, v_a_3328_);
v_res_3330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3330_, 0, _res.v0);
}
lean_dec(v_a_3328_);
lean_dec_ref(v_a_3327_);
lean_dec(v_a_3326_);
lean_dec_ref(v_a_3325_);
lean_dec_ref(v_config_3324_);
return v_res_3330_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp(lean_object* v_00_u03b1_3331_, lean_object* v_es_3332_, lean_object* v_givenNames_3333_, lean_object* v_k_3334_, lean_object* v_config_3335_, lean_object* v_a_3336_, lean_object* v_a_3337_, lean_object* v_a_3338_, lean_object* v_a_3339_){
_start:
{
return l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3332_, v_givenNames_3333_, v_k_3334_, v_config_3335_, v_a_3336_, v_a_3337_, v_a_3338_, v_a_3339_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___boxed(lean_object* v_00_u03b1_3343_, lean_object* v_es_3344_, lean_object* v_givenNames_3345_, lean_object* v_k_3346_, lean_object* v_config_3347_, lean_object* v_a_3348_, lean_object* v_a_3349_, lean_object* v_a_3350_, lean_object* v_a_3351_, lean_object* v_a_3352_){
_start:
{
lean_object* v_res_3353_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp(v_00_u03b1_3343_, v_es_3344_, v_givenNames_3345_, v_k_3346_, v_config_3347_, v_a_3348_, v_a_3349_, v_a_3350_, v_a_3351_);
v_res_3353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3353_, 0, _res.v0);
}
lean_dec(v_a_3351_);
lean_dec_ref(v_a_3350_);
lean_dec(v_a_3349_);
lean_dec_ref(v_a_3348_);
lean_dec_ref(v_config_3347_);
return v_res_3353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_extractLets___redArg___lam__0(lean_object* v_k_3354_, lean_object* v_runInBase_3355_, lean_object* v_b_3356_, lean_object* v_c_3357_, lean_object* v_d_3358_, lean_object* v___y_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_){
_start:
{
lean_object* v___x_3364_; lean_object* v___x_3365_; 
v___x_3364_ = lean_apply_3(v_k_3354_, v_b_3356_, v_c_3357_, v_d_3358_);
lean_inc(v___y_3362_);
lean_inc_ref(v___y_3361_);
lean_inc(v___y_3360_);
lean_inc_ref(v___y_3359_);
v___x_3365_ = lean_apply_7(v_runInBase_3355_, lean_box(0), v___x_3364_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3365_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3365_);
lean_dec_ref(v___x_3365_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__0___boxed(lean_object* v_k_3366_, lean_object* v_runInBase_3367_, lean_object* v_b_3368_, lean_object* v_c_3369_, lean_object* v_d_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_){
_start:
{
lean_object* v_res_3376_; 
{
struct lean_results_1 _res = l_Lean_Meta_extractLets___redArg___lam__0(v_k_3366_, v_runInBase_3367_, v_b_3368_, v_c_3369_, v_d_3370_, v___y_3371_, v___y_3372_, v___y_3373_, v___y_3374_);
v_res_3376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3376_, 0, _res.v0);
}
lean_dec(v___y_3374_);
lean_dec_ref(v___y_3373_);
lean_dec(v___y_3372_);
lean_dec_ref(v___y_3371_);
return v_res_3376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_extractLets___redArg___lam__1(lean_object* v_k_3377_, lean_object* v_es_3378_, lean_object* v_givenNames_3379_, lean_object* v_config_3380_, lean_object* v_runInBase_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_){
_start:
{
lean_object* v___f_3387_; 
v___f_3387_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___redArg___lam__0___boxed), 10, 2);
lean_closure_set(v___f_3387_, 0, v_k_3377_);
lean_closure_set(v___f_3387_, 1, v_runInBase_3381_);
return l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3378_, v_givenNames_3379_, v___f_3387_, v_config_3380_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg___lam__1___boxed(lean_object* v_k_3390_, lean_object* v_es_3391_, lean_object* v_givenNames_3392_, lean_object* v_config_3393_, lean_object* v_runInBase_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_){
_start:
{
lean_object* v_res_3400_; 
{
struct lean_results_1 _res = l_Lean_Meta_extractLets___redArg___lam__1(v_k_3390_, v_es_3391_, v_givenNames_3392_, v_config_3393_, v_runInBase_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_);
v_res_3400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3400_, 0, _res.v0);
}
lean_dec(v___y_3398_);
lean_dec_ref(v___y_3397_);
lean_dec(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec_ref(v_config_3393_);
return v_res_3400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___redArg(lean_object* v_inst_3401_, lean_object* v_inst_3402_, lean_object* v_es_3403_, lean_object* v_givenNames_3404_, lean_object* v_k_3405_, lean_object* v_config_3406_){
_start:
{
lean_object* v_toBind_3407_; lean_object* v_liftWith_3408_; lean_object* v_restoreM_3409_; lean_object* v___f_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; 
v_toBind_3407_ = lean_ctor_get(v_inst_3401_, 1);
lean_inc(v_toBind_3407_);
lean_dec_ref(v_inst_3401_);
v_liftWith_3408_ = lean_ctor_get(v_inst_3402_, 0);
lean_inc(v_liftWith_3408_);
v_restoreM_3409_ = lean_ctor_get(v_inst_3402_, 1);
lean_inc(v_restoreM_3409_);
lean_dec_ref(v_inst_3402_);
v___f_3410_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___redArg___lam__1___boxed), 10, 4);
lean_closure_set(v___f_3410_, 0, v_k_3405_);
lean_closure_set(v___f_3410_, 1, v_es_3403_);
lean_closure_set(v___f_3410_, 2, v_givenNames_3404_);
lean_closure_set(v___f_3410_, 3, v_config_3406_);
v___x_3411_ = lean_apply_2(v_liftWith_3408_, lean_box(0), v___f_3410_);
v___x_3412_ = lean_apply_1(v_restoreM_3409_, lean_box(0));
v___x_3413_ = lean_apply_4(v_toBind_3407_, lean_box(0), lean_box(0), v___x_3411_, v___x_3412_);
return v___x_3413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets(lean_object* v_m_3414_, lean_object* v_00_u03b1_3415_, lean_object* v_inst_3416_, lean_object* v_inst_3417_, lean_object* v_es_3418_, lean_object* v_givenNames_3419_, lean_object* v_k_3420_, lean_object* v_config_3421_){
_start:
{
lean_object* v___x_3422_; 
v___x_3422_ = l_Lean_Meta_extractLets___redArg(v_inst_3416_, v_inst_3417_, v_es_3418_, v_givenNames_3419_, v_k_3420_, v_config_3421_);
return v___x_3422_;
}
}
static lean_object* _init_l_Lean_Meta_liftLets___closed__0(void){
_start:
{
lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; 
v___x_3423_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3424_ = ((lean_object*)(l_Lean_Meta_ExtractLets_instInhabitedState_default___closed__0));
v___x_3425_ = lean_box(0);
v___x_3426_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3426_, 0, v___x_3425_);
lean_ctor_set(v___x_3426_, 1, v___x_3424_);
lean_ctor_set(v___x_3426_, 2, v___x_3423_);
return v___x_3426_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_liftLets(lean_object* v_e_3427_, lean_object* v_config_3428_, lean_object* v_a_3429_, lean_object* v_a_3430_, lean_object* v_a_3431_, lean_object* v_a_3432_){
_start:
{
uint8_t v_proofs_3434_; uint8_t v_types_3435_; uint8_t v_implicits_3436_; uint8_t v_descend_3437_; uint8_t v_underBinder_3438_; uint8_t v_usedOnly_3439_; uint8_t v_merge_3440_; uint8_t v_useContext_3441_; uint8_t v_preserveBinderNames_3442_; uint8_t v_lift_3443_; lean_object* v___x_3445_; uint8_t v_isShared_3446_; uint8_t v_isSharedCheck_3469_; 
v_proofs_3434_ = lean_ctor_get_uint8(v_config_3428_, 0);
v_types_3435_ = lean_ctor_get_uint8(v_config_3428_, 1);
v_implicits_3436_ = lean_ctor_get_uint8(v_config_3428_, 2);
v_descend_3437_ = lean_ctor_get_uint8(v_config_3428_, 3);
v_underBinder_3438_ = lean_ctor_get_uint8(v_config_3428_, 4);
v_usedOnly_3439_ = lean_ctor_get_uint8(v_config_3428_, 5);
v_merge_3440_ = lean_ctor_get_uint8(v_config_3428_, 6);
v_useContext_3441_ = lean_ctor_get_uint8(v_config_3428_, 7);
v_preserveBinderNames_3442_ = lean_ctor_get_uint8(v_config_3428_, 9);
v_lift_3443_ = lean_ctor_get_uint8(v_config_3428_, 10);
v_isSharedCheck_3469_ = !lean_is_exclusive(v_config_3428_);
if (v_isSharedCheck_3469_ == 0)
{
v___x_3445_ = v_config_3428_;
v_isShared_3446_ = v_isSharedCheck_3469_;
goto v_resetjp_3444_;
}
else
{
lean_dec(v_config_3428_);
v___x_3445_ = lean_box(0);
v_isShared_3446_ = v_isSharedCheck_3469_;
goto v_resetjp_3444_;
}
v_resetjp_3444_:
{
lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; uint8_t v___x_3451_; lean_object* v___x_3453_; 
v___x_3447_ = l_Lean_instInhabitedExpr;
v___x_3448_ = lean_unsigned_to_nat(1u);
v___x_3449_ = lean_mk_empty_array_with_capacity(v___x_3448_);
v___x_3450_ = lean_array_push(v___x_3449_, v_e_3427_);
v___x_3451_ = 1;
if (v_isShared_3446_ == 0)
{
v___x_3453_ = v___x_3445_;
goto v_reusejp_3452_;
}
else
{
lean_object* v_reuseFailAlloc_3468_; 
v_reuseFailAlloc_3468_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_3468_, 0, v_proofs_3434_);
lean_ctor_set_uint8(v_reuseFailAlloc_3468_, 1, v_types_3435_);
lean_ctor_set_uint8(v_reuseFailAlloc_3468_, 2, v_implicits_3436_);
lean_ctor_set_uint8(v_reuseFailAlloc_3468_, 3, v_descend_3437_);
lean_ctor_set_uint8(v_reuseFailAlloc_3468_, 4, v_underBinder_3438_);
lean_ctor_set_uint8(v_reuseFailAlloc_3468_, 5, v_usedOnly_3439_);
lean_ctor_set_uint8(v_reuseFailAlloc_3468_, 6, v_merge_3440_);
lean_ctor_set_uint8(v_reuseFailAlloc_3468_, 7, v_useContext_3441_);
lean_ctor_set_uint8(v_reuseFailAlloc_3468_, 9, v_preserveBinderNames_3442_);
lean_ctor_set_uint8(v_reuseFailAlloc_3468_, 10, v_lift_3443_);
v___x_3453_ = v_reuseFailAlloc_3468_;
goto v_reusejp_3452_;
}
v_reusejp_3452_:
{
lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___y_3459_; uint8_t v___y_3460_; 
lean_ctor_set_uint8(v___x_3453_, 8, v___x_3451_);
v___x_3454_ = lean_unsigned_to_nat(0u);
v___x_3455_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg___closed__1);
v___x_3456_ = lean_obj_once(&l_Lean_Meta_liftLets___closed__0, &l_Lean_Meta_liftLets___closed__0_once, _init_l_Lean_Meta_liftLets___closed__0);
v___x_3457_ = lean_st_mk_ref(v___x_3456_);
v___x_3458_ = lean_st_mk_ref(v___x_3455_);
{
struct lean_results_1 _res = l_Lean_Meta_ExtractLets_extract(v___x_3450_, v___x_3453_, v___x_3458_, v___x_3457_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_);
v___y_3459_ = _res.v0;
v___y_3460_ = _res.v1;
}
lean_dec_ref(v___x_3453_);
if (v___y_3460_ == 0)
{
lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v_decls_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; uint8_t v_tag_3466_; 
v___x_3461_ = lean_st_ref_get(v___x_3458_);
lean_dec(v___x_3458_);
lean_dec(v___x_3461_);
v___x_3462_ = lean_st_ref_get(v___x_3457_);
lean_dec(v___x_3457_);
v_decls_3463_ = lean_ctor_get(v___x_3462_, 1);
lean_inc_ref(v_decls_3463_);
lean_dec(v___x_3462_);
v___x_3464_ = lean_array_get(v___x_3447_, v___y_3459_, v___x_3454_);
lean_dec(v___y_3459_);
v___x_3465_ = l_Lean_Meta_ExtractLets_mkLetDecls(v_decls_3463_, v___x_3464_);
lean_dec_ref(v_decls_3463_);
v_tag_3466_ = 0;
struct lean_results_1 _res = {v___x_3465_, v_tag_3466_};
return _res;
}
else
{
uint8_t v_tag_3467_; 
lean_dec(v___x_3458_);
lean_dec(v___x_3457_);
v_tag_3467_ = 1;
struct lean_results_1 _res = {v___y_3459_, v_tag_3467_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_liftLets___boxed(lean_object* v_e_3470_, lean_object* v_config_3471_, lean_object* v_a_3472_, lean_object* v_a_3473_, lean_object* v_a_3474_, lean_object* v_a_3475_, lean_object* v_a_3476_){
_start:
{
lean_object* v_res_3477_; 
{
struct lean_results_1 _res = l_Lean_Meta_liftLets(v_e_3470_, v_config_3471_, v_a_3472_, v_a_3473_, v_a_3474_, v_a_3475_);
v_res_3477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3477_, 0, _res.v0);
}
lean_dec(v_a_3475_);
lean_dec_ref(v_a_3474_);
lean_dec(v_a_3473_);
lean_dec_ref(v_a_3472_);
return v_res_3477_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1(void){
_start:
{
lean_object* v___x_3479_; lean_object* v___x_3480_; 
v___x_3479_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__0));
v___x_3480_ = l_Lean_stringToMessageData(v___x_3479_);
return v___x_3480_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2(void){
_start:
{
lean_object* v___x_3481_; lean_object* v___x_3482_; 
v___x_3481_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1, &l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__1);
v___x_3482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3482_, 0, v___x_3481_);
return v___x_3482_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(lean_object* v_tactic_3483_, lean_object* v_mvarId_3484_, lean_object* v_a_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_){
_start:
{
lean_object* v___x_3490_; lean_object* v___x_3491_; 
v___x_3490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3490_, 0, v_mvarId_3484_);
v___x_3491_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2, &l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___closed__2);
return l_Lean_Meta_throwTacticEx___redArg(v_tactic_3483_, v___x_3490_, v___x_3491_, v_a_3485_, v_a_3486_, v_a_3487_, v_a_3488_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg___boxed(lean_object* v_tactic_3494_, lean_object* v_mvarId_3495_, lean_object* v_a_3496_, lean_object* v_a_3497_, lean_object* v_a_3498_, lean_object* v_a_3499_, lean_object* v_a_3500_){
_start:
{
lean_object* v_res_3501_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v_tactic_3494_, v_mvarId_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_);
v_res_3501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3501_, 0, _res.v0);
}
lean_dec(v_a_3499_);
lean_dec_ref(v_a_3498_);
lean_dec(v_a_3497_);
lean_dec_ref(v_a_3496_);
return v_res_3501_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress(lean_object* v_00_u03b1_3502_, lean_object* v_tactic_3503_, lean_object* v_mvarId_3504_, lean_object* v_a_3505_, lean_object* v_a_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_){
_start:
{
return l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v_tactic_3503_, v_mvarId_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___boxed(lean_object* v_00_u03b1_3512_, lean_object* v_tactic_3513_, lean_object* v_mvarId_3514_, lean_object* v_a_3515_, lean_object* v_a_3516_, lean_object* v_a_3517_, lean_object* v_a_3518_, lean_object* v_a_3519_){
_start:
{
lean_object* v_res_3520_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress(v_00_u03b1_3512_, v_tactic_3513_, v_mvarId_3514_, v_a_3515_, v_a_3516_, v_a_3517_, v_a_3518_);
v_res_3520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3520_, 0, _res.v0);
}
lean_dec(v_a_3518_);
lean_dec_ref(v_a_3517_);
lean_dec(v_a_3516_);
lean_dec_ref(v_a_3515_);
return v_res_3520_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0(lean_object* v_k_3521_, lean_object* v_b_3522_, lean_object* v_c_3523_, lean_object* v_d_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_){
_start:
{
lean_object* v___x_3530_; 
lean_inc(v___y_3528_);
lean_inc_ref(v___y_3527_);
lean_inc(v___y_3526_);
lean_inc_ref(v___y_3525_);
v___x_3530_ = lean_apply_8(v_k_3521_, v_b_3522_, v_c_3523_, v_d_3524_, v___y_3525_, v___y_3526_, v___y_3527_, v___y_3528_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3530_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3530_);
lean_dec_ref(v___x_3530_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0___boxed(lean_object* v_k_3531_, lean_object* v_b_3532_, lean_object* v_c_3533_, lean_object* v_d_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_){
_start:
{
lean_object* v_res_3540_; 
{
struct lean_results_1 _res = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0(v_k_3531_, v_b_3532_, v_c_3533_, v_d_3534_, v___y_3535_, v___y_3536_, v___y_3537_, v___y_3538_);
v_res_3540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3540_, 0, _res.v0);
}
lean_dec(v___y_3538_);
lean_dec_ref(v___y_3537_);
lean_dec(v___y_3536_);
lean_dec_ref(v___y_3535_);
return v_res_3540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(lean_object* v_es_3541_, lean_object* v_givenNames_3542_, lean_object* v_k_3543_, lean_object* v_config_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_){
_start:
{
lean_object* v___f_3550_; lean_object* v___y_3551_; uint8_t v___y_3552_; 
v___f_3550_ = lean_alloc_closure((void*)(l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_3550_, 0, v_k_3543_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__Lean_Meta_extractLetsImp___redArg(v_es_3541_, v_givenNames_3542_, v___f_3550_, v_config_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_);
v___y_3551_ = _res.v0;
v___y_3552_ = _res.v1;
}
if (v___y_3552_ == 0)
{
uint8_t v_tag_3553_; 
v_tag_3553_ = 0;
struct lean_results_1 _res = {v___y_3551_, v_tag_3553_};
return _res;
}
else
{
uint8_t v_tag_3554_; 
v_tag_3554_ = 1;
struct lean_results_1 _res = {v___y_3551_, v_tag_3554_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg___boxed(lean_object* v_es_3555_, lean_object* v_givenNames_3556_, lean_object* v_k_3557_, lean_object* v_config_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_){
_start:
{
lean_object* v_res_3564_; 
{
struct lean_results_1 _res = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v_es_3555_, v_givenNames_3556_, v_k_3557_, v_config_3558_, v___y_3559_, v___y_3560_, v___y_3561_, v___y_3562_);
v_res_3564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3564_, 0, _res.v0);
}
lean_dec(v___y_3562_);
lean_dec_ref(v___y_3561_);
lean_dec(v___y_3560_);
lean_dec_ref(v___y_3559_);
lean_dec_ref(v_config_3558_);
return v_res_3564_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2(lean_object* v_00_u03b1_3565_, lean_object* v_es_3566_, lean_object* v_givenNames_3567_, lean_object* v_k_3568_, lean_object* v_config_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_){
_start:
{
return l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v_es_3566_, v_givenNames_3567_, v_k_3568_, v_config_3569_, v___y_3570_, v___y_3571_, v___y_3572_, v___y_3573_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___boxed(lean_object* v_00_u03b1_3577_, lean_object* v_es_3578_, lean_object* v_givenNames_3579_, lean_object* v_k_3580_, lean_object* v_config_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_, lean_object* v___y_3586_){
_start:
{
lean_object* v_res_3587_; 
{
struct lean_results_1 _res = l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2(v_00_u03b1_3577_, v_es_3578_, v_givenNames_3579_, v_k_3580_, v_config_3581_, v___y_3582_, v___y_3583_, v___y_3584_, v___y_3585_);
v_res_3587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3587_, 0, _res.v0);
}
lean_dec(v___y_3585_);
lean_dec_ref(v___y_3584_);
lean_dec(v___y_3583_);
lean_dec_ref(v___y_3582_);
lean_dec_ref(v_config_3581_);
return v_res_3587_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(lean_object* v_mvarId_3588_, lean_object* v_x_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_){
_start:
{
lean_object* v___y_3595_; uint8_t v___y_3596_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3588_, v_x_3589_, v___y_3590_, v___y_3591_, v___y_3592_, v___y_3593_);
v___y_3595_ = _res.v0;
v___y_3596_ = _res.v1;
}
if (v___y_3596_ == 0)
{
uint8_t v_tag_3597_; 
v_tag_3597_ = 0;
struct lean_results_1 _res = {v___y_3595_, v_tag_3597_};
return _res;
}
else
{
uint8_t v_tag_3598_; 
v_tag_3598_ = 1;
struct lean_results_1 _res = {v___y_3595_, v_tag_3598_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg___boxed(lean_object* v_mvarId_3599_, lean_object* v_x_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_){
_start:
{
lean_object* v_res_3606_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_3599_, v_x_3600_, v___y_3601_, v___y_3602_, v___y_3603_, v___y_3604_);
v_res_3606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3606_, 0, _res.v0);
}
lean_dec(v___y_3604_);
lean_dec_ref(v___y_3603_);
lean_dec(v___y_3602_);
lean_dec_ref(v___y_3601_);
return v_res_3606_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3(lean_object* v_00_u03b1_3607_, lean_object* v_mvarId_3608_, lean_object* v_x_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_3608_, v_x_3609_, v___y_3610_, v___y_3611_, v___y_3612_, v___y_3613_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___boxed(lean_object* v_00_u03b1_3617_, lean_object* v_mvarId_3618_, lean_object* v_x_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_){
_start:
{
lean_object* v_res_3625_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3(v_00_u03b1_3617_, v_mvarId_3618_, v_x_3619_, v___y_3620_, v___y_3621_, v___y_3622_, v___y_3623_);
v_res_3625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3625_, 0, _res.v0);
}
lean_dec(v___y_3623_);
lean_dec_ref(v___y_3622_);
lean_dec(v___y_3621_);
lean_dec_ref(v___y_3620_);
return v_res_3625_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_x_3626_, lean_object* v_x_3627_, lean_object* v_x_3628_, lean_object* v_x_3629_){
_start:
{
lean_object* v_ks_3630_; lean_object* v_vs_3631_; lean_object* v___x_3633_; uint8_t v_isShared_3634_; uint8_t v_isSharedCheck_3655_; 
v_ks_3630_ = lean_ctor_get(v_x_3626_, 0);
v_vs_3631_ = lean_ctor_get(v_x_3626_, 1);
v_isSharedCheck_3655_ = !lean_is_exclusive(v_x_3626_);
if (v_isSharedCheck_3655_ == 0)
{
v___x_3633_ = v_x_3626_;
v_isShared_3634_ = v_isSharedCheck_3655_;
goto v_resetjp_3632_;
}
else
{
lean_inc(v_vs_3631_);
lean_inc(v_ks_3630_);
lean_dec(v_x_3626_);
v___x_3633_ = lean_box(0);
v_isShared_3634_ = v_isSharedCheck_3655_;
goto v_resetjp_3632_;
}
v_resetjp_3632_:
{
lean_object* v___x_3635_; uint8_t v___x_3636_; 
v___x_3635_ = lean_array_get_size(v_ks_3630_);
v___x_3636_ = lean_nat_dec_lt(v_x_3627_, v___x_3635_);
if (v___x_3636_ == 0)
{
lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3640_; 
lean_dec(v_x_3627_);
v___x_3637_ = lean_array_push(v_ks_3630_, v_x_3628_);
v___x_3638_ = lean_array_push(v_vs_3631_, v_x_3629_);
if (v_isShared_3634_ == 0)
{
lean_ctor_set(v___x_3633_, 1, v___x_3638_);
lean_ctor_set(v___x_3633_, 0, v___x_3637_);
v___x_3640_ = v___x_3633_;
goto v_reusejp_3639_;
}
else
{
lean_object* v_reuseFailAlloc_3641_; 
v_reuseFailAlloc_3641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3641_, 0, v___x_3637_);
lean_ctor_set(v_reuseFailAlloc_3641_, 1, v___x_3638_);
v___x_3640_ = v_reuseFailAlloc_3641_;
goto v_reusejp_3639_;
}
v_reusejp_3639_:
{
return v___x_3640_;
}
}
else
{
lean_object* v_k_x27_3642_; uint8_t v___x_3643_; 
v_k_x27_3642_ = lean_array_fget_borrowed(v_ks_3630_, v_x_3627_);
v___x_3643_ = l_Lean_instBEqMVarId_beq(v_x_3628_, v_k_x27_3642_);
if (v___x_3643_ == 0)
{
lean_object* v___x_3645_; 
if (v_isShared_3634_ == 0)
{
v___x_3645_ = v___x_3633_;
goto v_reusejp_3644_;
}
else
{
lean_object* v_reuseFailAlloc_3649_; 
v_reuseFailAlloc_3649_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3649_, 0, v_ks_3630_);
lean_ctor_set(v_reuseFailAlloc_3649_, 1, v_vs_3631_);
v___x_3645_ = v_reuseFailAlloc_3649_;
goto v_reusejp_3644_;
}
v_reusejp_3644_:
{
lean_object* v___x_3646_; lean_object* v___x_3647_; 
v___x_3646_ = lean_unsigned_to_nat(1u);
v___x_3647_ = lean_nat_add(v_x_3627_, v___x_3646_);
lean_dec(v_x_3627_);
v_x_3626_ = v___x_3645_;
v_x_3627_ = v___x_3647_;
goto _start;
}
}
else
{
lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3653_; 
v___x_3650_ = lean_array_fset(v_ks_3630_, v_x_3627_, v_x_3628_);
v___x_3651_ = lean_array_fset(v_vs_3631_, v_x_3627_, v_x_3629_);
lean_dec(v_x_3627_);
if (v_isShared_3634_ == 0)
{
lean_ctor_set(v___x_3633_, 1, v___x_3651_);
lean_ctor_set(v___x_3633_, 0, v___x_3650_);
v___x_3653_ = v___x_3633_;
goto v_reusejp_3652_;
}
else
{
lean_object* v_reuseFailAlloc_3654_; 
v_reuseFailAlloc_3654_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3654_, 0, v___x_3650_);
lean_ctor_set(v_reuseFailAlloc_3654_, 1, v___x_3651_);
v___x_3653_ = v_reuseFailAlloc_3654_;
goto v_reusejp_3652_;
}
v_reusejp_3652_:
{
return v___x_3653_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(lean_object* v_n_3656_, lean_object* v_k_3657_, lean_object* v_v_3658_){
_start:
{
lean_object* v___x_3659_; lean_object* v___x_3660_; 
v___x_3659_ = lean_unsigned_to_nat(0u);
v___x_3660_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(v_n_3656_, v___x_3659_, v_k_3657_, v_v_3658_);
return v___x_3660_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_3661_; 
v___x_3661_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_3661_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(lean_object* v_x_3662_, size_t v_x_3663_, size_t v_x_3664_, lean_object* v_x_3665_, lean_object* v_x_3666_){
_start:
{
if (lean_ptr_tag(v_x_3662_) == 0)
{
lean_object* v_es_3667_; size_t v___x_3668_; size_t v___x_3669_; lean_object* v_j_3670_; lean_object* v___x_3671_; uint8_t v___x_3672_; 
v_es_3667_ = lean_ctor_get(v_x_3662_, 0);
v___x_3668_ = ((size_t)31ULL);
v___x_3669_ = lean_usize_land(v_x_3663_, v___x_3668_);
v_j_3670_ = lean_usize_to_nat(v___x_3669_);
v___x_3671_ = lean_array_get_size(v_es_3667_);
v___x_3672_ = lean_nat_dec_lt(v_j_3670_, v___x_3671_);
if (v___x_3672_ == 0)
{
lean_dec(v_j_3670_);
lean_dec(v_x_3666_);
lean_dec(v_x_3665_);
return v_x_3662_;
}
else
{
lean_object* v___x_3674_; uint8_t v_isShared_3675_; uint8_t v_isSharedCheck_3712_; 
lean_inc_ref(v_es_3667_);
v_isSharedCheck_3712_ = !lean_is_exclusive(v_x_3662_);
if (v_isSharedCheck_3712_ == 0)
{
lean_object* v_unused_3713_; 
v_unused_3713_ = lean_ctor_get(v_x_3662_, 0);
lean_dec(v_unused_3713_);
v___x_3674_ = v_x_3662_;
v_isShared_3675_ = v_isSharedCheck_3712_;
goto v_resetjp_3673_;
}
else
{
lean_dec(v_x_3662_);
v___x_3674_ = lean_box(0);
v_isShared_3675_ = v_isSharedCheck_3712_;
goto v_resetjp_3673_;
}
v_resetjp_3673_:
{
lean_object* v_xs_3676_; lean_object* v_v_3677_; lean_object* v___x_3678_; lean_object* v_xs_x27_3679_; lean_object* v___y_3681_; 
v_xs_3676_ = lean_ensure_exclusive_array(v_es_3667_);
v_v_3677_ = lean_array_fget_borrowed(v_xs_3676_, v_j_3670_);
v___x_3678_ = lean_box(0);
v_xs_x27_3679_ = lean_array_fset_exclusive_no_dec(v_xs_3676_, v_j_3670_, v___x_3678_);
switch(lean_obj_tag(v_v_3677_))
{
case 0:
{
lean_object* v_key_3686_; lean_object* v_val_3687_; lean_object* v___x_3689_; uint8_t v_isShared_3690_; uint8_t v_isSharedCheck_3697_; 
v_key_3686_ = lean_ctor_get(v_v_3677_, 0);
v_val_3687_ = lean_ctor_get(v_v_3677_, 1);
v_isSharedCheck_3697_ = !lean_is_exclusive(v_v_3677_);
if (v_isSharedCheck_3697_ == 0)
{
v___x_3689_ = v_v_3677_;
v_isShared_3690_ = v_isSharedCheck_3697_;
goto v_resetjp_3688_;
}
else
{
lean_inc(v_val_3687_);
lean_inc(v_key_3686_);
lean_dec(v_v_3677_);
v___x_3689_ = lean_box(0);
v_isShared_3690_ = v_isSharedCheck_3697_;
goto v_resetjp_3688_;
}
v_resetjp_3688_:
{
uint8_t v___x_3691_; 
v___x_3691_ = l_Lean_instBEqMVarId_beq(v_x_3665_, v_key_3686_);
if (v___x_3691_ == 0)
{
lean_object* v___x_3692_; lean_object* v___x_3693_; 
lean_del_object(v___x_3689_);
v___x_3692_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3686_, v_val_3687_, v_x_3665_, v_x_3666_);
v___x_3693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3693_, 0, v___x_3692_);
v___y_3681_ = v___x_3693_;
goto v___jp_3680_;
}
else
{
lean_object* v___x_3695_; 
lean_dec(v_val_3687_);
lean_dec(v_key_3686_);
if (v_isShared_3690_ == 0)
{
lean_ctor_set(v___x_3689_, 1, v_x_3666_);
lean_ctor_set(v___x_3689_, 0, v_x_3665_);
v___x_3695_ = v___x_3689_;
goto v_reusejp_3694_;
}
else
{
lean_object* v_reuseFailAlloc_3696_; 
v_reuseFailAlloc_3696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3696_, 0, v_x_3665_);
lean_ctor_set(v_reuseFailAlloc_3696_, 1, v_x_3666_);
v___x_3695_ = v_reuseFailAlloc_3696_;
goto v_reusejp_3694_;
}
v_reusejp_3694_:
{
v___y_3681_ = v___x_3695_;
goto v___jp_3680_;
}
}
}
}
case 1:
{
lean_object* v_node_3698_; lean_object* v___x_3700_; uint8_t v_isShared_3701_; uint8_t v_isSharedCheck_3710_; 
v_node_3698_ = lean_ctor_get(v_v_3677_, 0);
v_isSharedCheck_3710_ = !lean_is_exclusive(v_v_3677_);
if (v_isSharedCheck_3710_ == 0)
{
v___x_3700_ = v_v_3677_;
v_isShared_3701_ = v_isSharedCheck_3710_;
goto v_resetjp_3699_;
}
else
{
lean_inc(v_node_3698_);
lean_dec(v_v_3677_);
v___x_3700_ = lean_box(0);
v_isShared_3701_ = v_isSharedCheck_3710_;
goto v_resetjp_3699_;
}
v_resetjp_3699_:
{
size_t v___x_3702_; size_t v___x_3703_; size_t v___x_3704_; size_t v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3708_; 
v___x_3702_ = ((size_t)5ULL);
v___x_3703_ = lean_usize_shift_right(v_x_3663_, v___x_3702_);
v___x_3704_ = ((size_t)1ULL);
v___x_3705_ = lean_usize_add(v_x_3664_, v___x_3704_);
v___x_3706_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_node_3698_, v___x_3703_, v___x_3705_, v_x_3665_, v_x_3666_);
if (v_isShared_3701_ == 0)
{
lean_ctor_set(v___x_3700_, 0, v___x_3706_);
v___x_3708_ = v___x_3700_;
goto v_reusejp_3707_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v___x_3706_);
v___x_3708_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3707_;
}
v_reusejp_3707_:
{
v___y_3681_ = v___x_3708_;
goto v___jp_3680_;
}
}
}
case 2:
{
lean_object* v___x_3711_; 
v___x_3711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3711_, 0, v_x_3665_);
lean_ctor_set(v___x_3711_, 1, v_x_3666_);
v___y_3681_ = v___x_3711_;
goto v___jp_3680_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3680_:
{
lean_object* v___x_3682_; lean_object* v___x_3684_; 
v___x_3682_ = lean_array_fset(v_xs_x27_3679_, v_j_3670_, v___y_3681_);
lean_dec(v_j_3670_);
if (v_isShared_3675_ == 0)
{
lean_ctor_set(v___x_3674_, 0, v___x_3682_);
v___x_3684_ = v___x_3674_;
goto v_reusejp_3683_;
}
else
{
lean_object* v_reuseFailAlloc_3685_; 
v_reuseFailAlloc_3685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3685_, 0, v___x_3682_);
v___x_3684_ = v_reuseFailAlloc_3685_;
goto v_reusejp_3683_;
}
v_reusejp_3683_:
{
return v___x_3684_;
}
}
}
}
}
else
{
lean_object* v_ks_3714_; lean_object* v_vs_3715_; lean_object* v___x_3717_; uint8_t v_isShared_3718_; uint8_t v_isSharedCheck_3733_; 
v_ks_3714_ = lean_ctor_get(v_x_3662_, 0);
v_vs_3715_ = lean_ctor_get(v_x_3662_, 1);
v_isSharedCheck_3733_ = !lean_is_exclusive(v_x_3662_);
if (v_isSharedCheck_3733_ == 0)
{
v___x_3717_ = v_x_3662_;
v_isShared_3718_ = v_isSharedCheck_3733_;
goto v_resetjp_3716_;
}
else
{
lean_inc(v_vs_3715_);
lean_inc(v_ks_3714_);
lean_dec(v_x_3662_);
v___x_3717_ = lean_box(0);
v_isShared_3718_ = v_isSharedCheck_3733_;
goto v_resetjp_3716_;
}
v_resetjp_3716_:
{
lean_object* v___x_3720_; 
if (v_isShared_3718_ == 0)
{
v___x_3720_ = v___x_3717_;
goto v_reusejp_3719_;
}
else
{
lean_object* v_reuseFailAlloc_3732_; 
v_reuseFailAlloc_3732_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3732_, 0, v_ks_3714_);
lean_ctor_set(v_reuseFailAlloc_3732_, 1, v_vs_3715_);
v___x_3720_ = v_reuseFailAlloc_3732_;
goto v_reusejp_3719_;
}
v_reusejp_3719_:
{
lean_object* v_newNode_3721_; size_t v___x_3722_; uint8_t v___x_3723_; 
v_newNode_3721_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(v___x_3720_, v_x_3665_, v_x_3666_);
v___x_3722_ = ((size_t)7ULL);
v___x_3723_ = lean_usize_dec_le(v___x_3722_, v_x_3664_);
if (v___x_3723_ == 0)
{
lean_object* v___x_3724_; lean_object* v___x_3725_; uint8_t v___x_3726_; 
v___x_3724_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3721_);
v___x_3725_ = lean_unsigned_to_nat(4u);
v___x_3726_ = lean_nat_dec_lt(v___x_3724_, v___x_3725_);
lean_dec(v___x_3724_);
if (v___x_3726_ == 0)
{
lean_object* v_ks_3727_; lean_object* v_vs_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; 
v_ks_3727_ = lean_ctor_get(v_newNode_3721_, 0);
lean_inc_ref(v_ks_3727_);
v_vs_3728_ = lean_ctor_get(v_newNode_3721_, 1);
lean_inc_ref(v_vs_3728_);
lean_dec_ref(v_newNode_3721_);
v___x_3729_ = lean_unsigned_to_nat(0u);
v___x_3730_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___closed__0);
v___x_3731_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_x_3664_, v_ks_3727_, v_vs_3728_, v___x_3729_, v___x_3730_);
lean_dec_ref(v_vs_3728_);
lean_dec_ref(v_ks_3727_);
return v___x_3731_;
}
else
{
return v_newNode_3721_;
}
}
else
{
return v_newNode_3721_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(size_t v_depth_3734_, lean_object* v_keys_3735_, lean_object* v_vals_3736_, lean_object* v_i_3737_, lean_object* v_entries_3738_){
_start:
{
lean_object* v___x_3739_; uint8_t v___x_3740_; 
v___x_3739_ = lean_array_get_size(v_keys_3735_);
v___x_3740_ = lean_nat_dec_lt(v_i_3737_, v___x_3739_);
if (v___x_3740_ == 0)
{
lean_dec(v_i_3737_);
return v_entries_3738_;
}
else
{
lean_object* v_k_3741_; lean_object* v_v_3742_; uint64_t v___x_3743_; size_t v_h_3744_; size_t v___x_3745_; lean_object* v___x_3746_; size_t v___x_3747_; size_t v___x_3748_; size_t v___x_3749_; size_t v_h_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; 
v_k_3741_ = lean_array_fget_borrowed(v_keys_3735_, v_i_3737_);
v_v_3742_ = lean_array_fget_borrowed(v_vals_3736_, v_i_3737_);
v___x_3743_ = l_Lean_instHashableMVarId_hash(v_k_3741_);
v_h_3744_ = lean_uint64_to_usize(v___x_3743_);
v___x_3745_ = ((size_t)5ULL);
v___x_3746_ = lean_unsigned_to_nat(1u);
v___x_3747_ = ((size_t)1ULL);
v___x_3748_ = lean_usize_sub(v_depth_3734_, v___x_3747_);
v___x_3749_ = lean_usize_mul(v___x_3745_, v___x_3748_);
v_h_3750_ = lean_usize_shift_right(v_h_3744_, v___x_3749_);
v___x_3751_ = lean_nat_add(v_i_3737_, v___x_3746_);
lean_dec(v_i_3737_);
lean_inc(v_v_3742_);
lean_inc(v_k_3741_);
v___x_3752_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_entries_3738_, v_h_3750_, v_depth_3734_, v_k_3741_, v_v_3742_);
v_i_3737_ = v___x_3751_;
v_entries_3738_ = v___x_3752_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg___boxed(lean_object* v_depth_3754_, lean_object* v_keys_3755_, lean_object* v_vals_3756_, lean_object* v_i_3757_, lean_object* v_entries_3758_){
_start:
{
size_t v_depth_boxed_3759_; lean_object* v_res_3760_; 
v_depth_boxed_3759_ = lean_unbox_usize(v_depth_3754_);
lean_dec(v_depth_3754_);
v_res_3760_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_depth_boxed_3759_, v_keys_3755_, v_vals_3756_, v_i_3757_, v_entries_3758_);
lean_dec_ref(v_vals_3756_);
lean_dec_ref(v_keys_3755_);
return v_res_3760_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_x_3761_, lean_object* v_x_3762_, lean_object* v_x_3763_, lean_object* v_x_3764_, lean_object* v_x_3765_){
_start:
{
size_t v_x_1892__boxed_3766_; size_t v_x_1893__boxed_3767_; lean_object* v_res_3768_; 
v_x_1892__boxed_3766_ = lean_unbox_usize(v_x_3762_);
lean_dec(v_x_3762_);
v_x_1893__boxed_3767_ = lean_unbox_usize(v_x_3763_);
lean_dec(v_x_3763_);
v_res_3768_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_3761_, v_x_1892__boxed_3766_, v_x_1893__boxed_3767_, v_x_3764_, v_x_3765_);
return v_res_3768_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(lean_object* v_x_3769_, lean_object* v_x_3770_, lean_object* v_x_3771_){
_start:
{
uint64_t v___x_3772_; size_t v___x_3773_; size_t v___x_3774_; lean_object* v___x_3775_; 
v___x_3772_ = l_Lean_instHashableMVarId_hash(v_x_3770_);
v___x_3773_ = lean_uint64_to_usize(v___x_3772_);
v___x_3774_ = ((size_t)1ULL);
v___x_3775_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_3769_, v___x_3773_, v___x_3774_, v_x_3770_, v_x_3771_);
return v___x_3775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(lean_object* v_mvarId_3776_, lean_object* v_val_3777_, lean_object* v___y_3778_){
_start:
{
lean_object* v___x_3780_; lean_object* v_mctx_3781_; lean_object* v_cache_3782_; lean_object* v_zetaDeltaFVarIds_3783_; lean_object* v_postponed_3784_; lean_object* v_diag_3785_; lean_object* v___x_3787_; uint8_t v_isShared_3788_; uint8_t v_isSharedCheck_3814_; 
v___x_3780_ = lean_st_ref_take(v___y_3778_);
v_mctx_3781_ = lean_ctor_get(v___x_3780_, 0);
v_cache_3782_ = lean_ctor_get(v___x_3780_, 1);
v_zetaDeltaFVarIds_3783_ = lean_ctor_get(v___x_3780_, 2);
v_postponed_3784_ = lean_ctor_get(v___x_3780_, 3);
v_diag_3785_ = lean_ctor_get(v___x_3780_, 4);
v_isSharedCheck_3814_ = !lean_is_exclusive(v___x_3780_);
if (v_isSharedCheck_3814_ == 0)
{
v___x_3787_ = v___x_3780_;
v_isShared_3788_ = v_isSharedCheck_3814_;
goto v_resetjp_3786_;
}
else
{
lean_inc(v_diag_3785_);
lean_inc(v_postponed_3784_);
lean_inc(v_zetaDeltaFVarIds_3783_);
lean_inc(v_cache_3782_);
lean_inc(v_mctx_3781_);
lean_dec(v___x_3780_);
v___x_3787_ = lean_box(0);
v_isShared_3788_ = v_isSharedCheck_3814_;
goto v_resetjp_3786_;
}
v_resetjp_3786_:
{
lean_object* v_depth_3789_; lean_object* v_levelAssignDepth_3790_; lean_object* v_lmvarCounter_3791_; lean_object* v_mvarCounter_3792_; lean_object* v_lDecls_3793_; lean_object* v_decls_3794_; lean_object* v_userNames_3795_; lean_object* v_lAssignment_3796_; lean_object* v_eAssignment_3797_; lean_object* v_dAssignment_3798_; lean_object* v_instanceTypedMVars_3799_; lean_object* v___x_3801_; uint8_t v_isShared_3802_; uint8_t v_isSharedCheck_3813_; 
v_depth_3789_ = lean_ctor_get(v_mctx_3781_, 0);
v_levelAssignDepth_3790_ = lean_ctor_get(v_mctx_3781_, 1);
v_lmvarCounter_3791_ = lean_ctor_get(v_mctx_3781_, 2);
v_mvarCounter_3792_ = lean_ctor_get(v_mctx_3781_, 3);
v_lDecls_3793_ = lean_ctor_get(v_mctx_3781_, 4);
v_decls_3794_ = lean_ctor_get(v_mctx_3781_, 5);
v_userNames_3795_ = lean_ctor_get(v_mctx_3781_, 6);
v_lAssignment_3796_ = lean_ctor_get(v_mctx_3781_, 7);
v_eAssignment_3797_ = lean_ctor_get(v_mctx_3781_, 8);
v_dAssignment_3798_ = lean_ctor_get(v_mctx_3781_, 9);
v_instanceTypedMVars_3799_ = lean_ctor_get(v_mctx_3781_, 10);
v_isSharedCheck_3813_ = !lean_is_exclusive(v_mctx_3781_);
if (v_isSharedCheck_3813_ == 0)
{
v___x_3801_ = v_mctx_3781_;
v_isShared_3802_ = v_isSharedCheck_3813_;
goto v_resetjp_3800_;
}
else
{
lean_inc(v_instanceTypedMVars_3799_);
lean_inc(v_dAssignment_3798_);
lean_inc(v_eAssignment_3797_);
lean_inc(v_lAssignment_3796_);
lean_inc(v_userNames_3795_);
lean_inc(v_decls_3794_);
lean_inc(v_lDecls_3793_);
lean_inc(v_mvarCounter_3792_);
lean_inc(v_lmvarCounter_3791_);
lean_inc(v_levelAssignDepth_3790_);
lean_inc(v_depth_3789_);
lean_dec(v_mctx_3781_);
v___x_3801_ = lean_box(0);
v_isShared_3802_ = v_isSharedCheck_3813_;
goto v_resetjp_3800_;
}
v_resetjp_3800_:
{
lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3806_; 
v___x_3803_ = lean_box(0);
v___x_3804_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(v_eAssignment_3797_, v_mvarId_3776_, v_val_3777_);
if (v_isShared_3802_ == 0)
{
lean_ctor_set(v___x_3801_, 8, v___x_3804_);
v___x_3806_ = v___x_3801_;
goto v_reusejp_3805_;
}
else
{
lean_object* v_reuseFailAlloc_3812_; 
v_reuseFailAlloc_3812_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_3812_, 0, v_depth_3789_);
lean_ctor_set(v_reuseFailAlloc_3812_, 1, v_levelAssignDepth_3790_);
lean_ctor_set(v_reuseFailAlloc_3812_, 2, v_lmvarCounter_3791_);
lean_ctor_set(v_reuseFailAlloc_3812_, 3, v_mvarCounter_3792_);
lean_ctor_set(v_reuseFailAlloc_3812_, 4, v_lDecls_3793_);
lean_ctor_set(v_reuseFailAlloc_3812_, 5, v_decls_3794_);
lean_ctor_set(v_reuseFailAlloc_3812_, 6, v_userNames_3795_);
lean_ctor_set(v_reuseFailAlloc_3812_, 7, v_lAssignment_3796_);
lean_ctor_set(v_reuseFailAlloc_3812_, 8, v___x_3804_);
lean_ctor_set(v_reuseFailAlloc_3812_, 9, v_dAssignment_3798_);
lean_ctor_set(v_reuseFailAlloc_3812_, 10, v_instanceTypedMVars_3799_);
v___x_3806_ = v_reuseFailAlloc_3812_;
goto v_reusejp_3805_;
}
v_reusejp_3805_:
{
lean_object* v___x_3808_; 
if (v_isShared_3788_ == 0)
{
lean_ctor_set(v___x_3787_, 0, v___x_3806_);
v___x_3808_ = v___x_3787_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3811_; 
v_reuseFailAlloc_3811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3811_, 0, v___x_3806_);
lean_ctor_set(v_reuseFailAlloc_3811_, 1, v_cache_3782_);
lean_ctor_set(v_reuseFailAlloc_3811_, 2, v_zetaDeltaFVarIds_3783_);
lean_ctor_set(v_reuseFailAlloc_3811_, 3, v_postponed_3784_);
lean_ctor_set(v_reuseFailAlloc_3811_, 4, v_diag_3785_);
v___x_3808_ = v_reuseFailAlloc_3811_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
lean_object* v___x_3809_; uint8_t v_tag_3810_; 
v___x_3809_ = lean_st_ref_put(v___y_3778_, v___x_3808_);
v_tag_3810_ = 0;
struct lean_results_1 _res = {v___x_3803_, v_tag_3810_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg___boxed(lean_object* v_mvarId_3815_, lean_object* v_val_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_){
_start:
{
lean_object* v_res_3819_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_3815_, v_val_3816_, v___y_3817_);
v_res_3819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3819_, 0, _res.v0);
}
lean_dec(v___y_3817_);
return v_res_3819_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(size_t v_sz_3820_, size_t v_i_3821_, lean_object* v_bs_3822_){
_start:
{
uint8_t v___x_3823_; 
v___x_3823_ = lean_usize_dec_lt(v_i_3821_, v_sz_3820_);
if (v___x_3823_ == 0)
{
return v_bs_3822_;
}
else
{
lean_object* v_v_3824_; lean_object* v___x_3825_; lean_object* v_bs_x27_3826_; lean_object* v___x_3827_; size_t v___x_3828_; size_t v___x_3829_; lean_object* v___x_3830_; 
v_v_3824_ = lean_array_uget(v_bs_3822_, v_i_3821_);
v___x_3825_ = lean_unsigned_to_nat(0u);
v_bs_x27_3826_ = lean_array_uset(v_bs_3822_, v_i_3821_, v___x_3825_);
v___x_3827_ = l_Lean_Expr_fvar___override(v_v_3824_);
v___x_3828_ = ((size_t)1ULL);
v___x_3829_ = lean_usize_add(v_i_3821_, v___x_3828_);
v___x_3830_ = lean_array_uset(v_bs_x27_3826_, v_i_3821_, v___x_3827_);
v_i_3821_ = v___x_3829_;
v_bs_3822_ = v___x_3830_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0___boxed(lean_object* v_sz_3832_, lean_object* v_i_3833_, lean_object* v_bs_3834_){
_start:
{
size_t v_sz_boxed_3835_; size_t v_i_boxed_3836_; lean_object* v_res_3837_; 
v_sz_boxed_3835_ = lean_unbox_usize(v_sz_3832_);
lean_dec(v_sz_3832_);
v_i_boxed_3836_ = lean_unbox_usize(v_i_3833_);
lean_dec(v_i_3833_);
v_res_3837_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_boxed_3835_, v_i_boxed_3836_, v_bs_3834_);
return v_res_3837_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLets___lam__0(lean_object* v___x_3838_, lean_object* v_mvarId_3839_, lean_object* v_a_3840_, lean_object* v___x_3841_, lean_object* v_fvarIds_3842_, lean_object* v_es_3843_, lean_object* v_givenNames_x27_3844_, lean_object* v___y_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_){
_start:
{
lean_object* v___x_3850_; lean_object* v___x_3851_; lean_object* v___x_3874_; uint8_t v___x_3875_; 
v___x_3850_ = lean_unsigned_to_nat(0u);
v___x_3851_ = lean_array_get_borrowed(v___x_3838_, v_es_3843_, v___x_3850_);
v___x_3874_ = lean_array_get_size(v_fvarIds_3842_);
v___x_3875_ = lean_nat_dec_eq(v___x_3874_, v___x_3850_);
if (v___x_3875_ == 0)
{
lean_dec(v___x_3841_);
goto v___jp_3852_;
}
else
{
uint8_t v___x_3876_; 
v___x_3876_ = lean_expr_eqv(v_a_3840_, v___x_3851_);
if (v___x_3876_ == 0)
{
lean_dec(v___x_3841_);
goto v___jp_3852_;
}
else
{
lean_object* v___y_3877_; uint8_t v___y_3878_; 
lean_inc(v_mvarId_3839_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_3841_, v_mvarId_3839_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_);
v___y_3877_ = _res.v0;
v___y_3878_ = _res.v1;
}
if (v___y_3878_ == 0)
{
lean_dec(v___y_3877_);
goto v___jp_3852_;
}
else
{
uint8_t v_tag_3879_; 
lean_dec(v_givenNames_x27_3844_);
lean_dec_ref(v_fvarIds_3842_);
lean_dec(v_mvarId_3839_);
v_tag_3879_ = 1;
struct lean_results_1 _res = {v___y_3877_, v_tag_3879_};
return _res;
}
}
}
v___jp_3852_:
{
lean_object* v___y_3853_; uint8_t v___y_3854_; 
lean_inc(v_mvarId_3839_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_3839_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_);
v___y_3853_ = _res.v0;
v___y_3854_ = _res.v1;
}
if (v___y_3854_ == 0)
{
lean_object* v___y_3855_; uint8_t v___y_3856_; 
lean_inc(v___x_3851_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_3851_, v___y_3853_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_);
v___y_3855_ = _res.v0;
v___y_3856_ = _res.v1;
}
if (v___y_3856_ == 0)
{
size_t v_sz_3857_; size_t v___x_3858_; lean_object* v___x_3859_; uint8_t v___x_3860_; uint8_t v___x_3861_; uint8_t v___x_3862_; lean_object* v___y_3863_; uint8_t v___y_3864_; 
v_sz_3857_ = lean_array_size(v_fvarIds_3842_);
v___x_3858_ = ((size_t)0ULL);
lean_inc_ref(v_fvarIds_3842_);
v___x_3859_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_3857_, v___x_3858_, v_fvarIds_3842_);
v___x_3860_ = 0;
v___x_3861_ = 1;
v___x_3862_ = 1;
lean_inc(v___y_3855_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v___x_3859_, v___y_3855_, v___x_3860_, v___x_3861_, v___x_3862_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_);
v___y_3863_ = _res.v0;
v___y_3864_ = _res.v1;
}
lean_dec_ref(v___x_3859_);
if (v___y_3864_ == 0)
{
lean_object* v___y_3865_; uint8_t v___y_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; uint8_t v_tag_3870_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_3839_, v___y_3863_, v___y_3846_);
v___y_3865_ = _res.v0;
v___y_3866_ = _res.v1;
}
lean_dec(v___y_3865_);
v___x_3867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3867_, 0, v_fvarIds_3842_);
lean_ctor_set(v___x_3867_, 1, v_givenNames_x27_3844_);
v___x_3868_ = l_Lean_Expr_mvarId_x21(v___y_3855_);
lean_dec(v___y_3855_);
v___x_3869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3869_, 0, v___x_3867_);
lean_ctor_set(v___x_3869_, 1, v___x_3868_);
v_tag_3870_ = 0;
struct lean_results_1 _res = {v___x_3869_, v_tag_3870_};
return _res;
}
else
{
uint8_t v_tag_3871_; 
lean_dec(v___y_3855_);
lean_dec(v_givenNames_x27_3844_);
lean_dec_ref(v_fvarIds_3842_);
lean_dec(v_mvarId_3839_);
v_tag_3871_ = 1;
struct lean_results_1 _res = {v___y_3863_, v_tag_3871_};
return _res;
}
}
else
{
uint8_t v_tag_3872_; 
lean_dec(v_givenNames_x27_3844_);
lean_dec_ref(v_fvarIds_3842_);
lean_dec(v_mvarId_3839_);
v_tag_3872_ = 1;
struct lean_results_1 _res = {v___y_3855_, v_tag_3872_};
return _res;
}
}
else
{
uint8_t v_tag_3873_; 
lean_dec(v_givenNames_x27_3844_);
lean_dec_ref(v_fvarIds_3842_);
lean_dec(v_mvarId_3839_);
v_tag_3873_ = 1;
struct lean_results_1 _res = {v___y_3853_, v_tag_3873_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__0___boxed(lean_object* v___x_3880_, lean_object* v_mvarId_3881_, lean_object* v_a_3882_, lean_object* v___x_3883_, lean_object* v_fvarIds_3884_, lean_object* v_es_3885_, lean_object* v_givenNames_x27_3886_, lean_object* v___y_3887_, lean_object* v___y_3888_, lean_object* v___y_3889_, lean_object* v___y_3890_, lean_object* v___y_3891_){
_start:
{
lean_object* v_res_3892_; 
{
struct lean_results_1 _res = l_Lean_MVarId_extractLets___lam__0(v___x_3880_, v_mvarId_3881_, v_a_3882_, v___x_3883_, v_fvarIds_3884_, v_es_3885_, v_givenNames_x27_3886_, v___y_3887_, v___y_3888_, v___y_3889_, v___y_3890_);
v_res_3892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3892_, 0, _res.v0);
}
lean_dec(v___y_3890_);
lean_dec_ref(v___y_3889_);
lean_dec(v___y_3888_);
lean_dec_ref(v___y_3887_);
lean_dec_ref(v_es_3885_);
lean_dec_ref(v_a_3882_);
lean_dec_ref(v___x_3880_);
return v_res_3892_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLets___lam__1(lean_object* v_mvarId_3893_, lean_object* v___x_3894_, lean_object* v___x_3895_, lean_object* v_givenNames_3896_, lean_object* v_config_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_){
_start:
{
lean_object* v___y_3903_; uint8_t v___y_3904_; 
lean_inc(v___x_3894_);
lean_inc(v_mvarId_3893_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_3893_, v___x_3894_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_);
v___y_3903_ = _res.v0;
v___y_3904_ = _res.v1;
}
if (v___y_3904_ == 0)
{
lean_object* v___y_3905_; uint8_t v___y_3906_; 
lean_dec(v___y_3903_);
lean_inc(v_mvarId_3893_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3893_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_);
v___y_3905_ = _res.v0;
v___y_3906_ = _res.v1;
}
if (v___y_3906_ == 0)
{
lean_object* v___f_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; 
lean_inc(v___y_3905_);
v___f_3907_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLets___lam__0___boxed), 12, 4);
lean_closure_set(v___f_3907_, 0, v___x_3895_);
lean_closure_set(v___f_3907_, 1, v_mvarId_3893_);
lean_closure_set(v___f_3907_, 2, v___y_3905_);
lean_closure_set(v___f_3907_, 3, v___x_3894_);
v___x_3908_ = lean_unsigned_to_nat(1u);
v___x_3909_ = lean_mk_empty_array_with_capacity(v___x_3908_);
v___x_3910_ = lean_array_push(v___x_3909_, v___y_3905_);
return l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_3910_, v_givenNames_3896_, v___f_3907_, v_config_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_);
}
else
{
uint8_t v_tag_3913_; 
lean_dec(v_givenNames_3896_);
lean_dec_ref(v___x_3895_);
lean_dec(v___x_3894_);
lean_dec(v_mvarId_3893_);
v_tag_3913_ = 1;
struct lean_results_1 _res = {v___y_3905_, v_tag_3913_};
return _res;
}
}
else
{
uint8_t v_tag_3914_; 
lean_dec(v_givenNames_3896_);
lean_dec_ref(v___x_3895_);
lean_dec(v___x_3894_);
lean_dec(v_mvarId_3893_);
v_tag_3914_ = 1;
struct lean_results_1 _res = {v___y_3903_, v_tag_3914_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___lam__1___boxed(lean_object* v_mvarId_3915_, lean_object* v___x_3916_, lean_object* v___x_3917_, lean_object* v_givenNames_3918_, lean_object* v_config_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_, lean_object* v___y_3923_, lean_object* v___y_3924_){
_start:
{
lean_object* v_res_3925_; 
{
struct lean_results_1 _res = l_Lean_MVarId_extractLets___lam__1(v_mvarId_3915_, v___x_3916_, v___x_3917_, v_givenNames_3918_, v_config_3919_, v___y_3920_, v___y_3921_, v___y_3922_, v___y_3923_);
v_res_3925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3925_, 0, _res.v0);
}
lean_dec(v___y_3923_);
lean_dec_ref(v___y_3922_);
lean_dec(v___y_3921_);
lean_dec_ref(v___y_3920_);
lean_dec_ref(v_config_3919_);
return v_res_3925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLets(lean_object* v_mvarId_3929_, lean_object* v_givenNames_3930_, lean_object* v_config_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_, lean_object* v_a_3934_, lean_object* v_a_3935_){
_start:
{
lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___f_3939_; 
v___x_3937_ = l_Lean_instInhabitedExpr;
v___x_3938_ = ((lean_object*)(l_Lean_MVarId_extractLets___closed__1));
lean_inc(v_mvarId_3929_);
v___f_3939_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLets___lam__1___boxed), 10, 5);
lean_closure_set(v___f_3939_, 0, v_mvarId_3929_);
lean_closure_set(v___f_3939_, 1, v___x_3938_);
lean_closure_set(v___f_3939_, 2, v___x_3937_);
lean_closure_set(v___f_3939_, 3, v_givenNames_3930_);
lean_closure_set(v___f_3939_, 4, v_config_3931_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_3929_, v___f_3939_, v_a_3932_, v_a_3933_, v_a_3934_, v_a_3935_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLets___boxed(lean_object* v_mvarId_3942_, lean_object* v_givenNames_3943_, lean_object* v_config_3944_, lean_object* v_a_3945_, lean_object* v_a_3946_, lean_object* v_a_3947_, lean_object* v_a_3948_, lean_object* v_a_3949_){
_start:
{
lean_object* v_res_3950_; 
{
struct lean_results_1 _res = l_Lean_MVarId_extractLets(v_mvarId_3942_, v_givenNames_3943_, v_config_3944_, v_a_3945_, v_a_3946_, v_a_3947_, v_a_3948_);
v_res_3950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3950_, 0, _res.v0);
}
lean_dec(v_a_3948_);
lean_dec_ref(v_a_3947_);
lean_dec(v_a_3946_);
lean_dec_ref(v_a_3945_);
return v_res_3950_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1(lean_object* v_mvarId_3951_, lean_object* v_val_3952_, lean_object* v___y_3953_, lean_object* v___y_3954_, lean_object* v___y_3955_, lean_object* v___y_3956_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_3951_, v_val_3952_, v___y_3954_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___boxed(lean_object* v_mvarId_3960_, lean_object* v_val_3961_, lean_object* v___y_3962_, lean_object* v___y_3963_, lean_object* v___y_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_){
_start:
{
lean_object* v_res_3967_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1(v_mvarId_3960_, v_val_3961_, v___y_3962_, v___y_3963_, v___y_3964_, v___y_3965_);
v_res_3967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3967_, 0, _res.v0);
}
lean_dec(v___y_3965_);
lean_dec_ref(v___y_3964_);
lean_dec(v___y_3963_);
lean_dec_ref(v___y_3962_);
return v_res_3967_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1(lean_object* v_00_u03b2_3968_, lean_object* v_x_3969_, lean_object* v_x_3970_, lean_object* v_x_3971_){
_start:
{
lean_object* v___x_3972_; 
v___x_3972_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1___redArg(v_x_3969_, v_x_3970_, v_x_3971_);
return v___x_3972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4(lean_object* v_00_u03b2_3973_, lean_object* v_x_3974_, size_t v_x_3975_, size_t v_x_3976_, lean_object* v_x_3977_, lean_object* v_x_3978_){
_start:
{
lean_object* v___x_3979_; 
v___x_3979_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___redArg(v_x_3974_, v_x_3975_, v_x_3976_, v_x_3977_, v_x_3978_);
return v___x_3979_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4___boxed(lean_object* v_00_u03b2_3980_, lean_object* v_x_3981_, lean_object* v_x_3982_, lean_object* v_x_3983_, lean_object* v_x_3984_, lean_object* v_x_3985_){
_start:
{
size_t v_x_2322__boxed_3986_; size_t v_x_2323__boxed_3987_; lean_object* v_res_3988_; 
v_x_2322__boxed_3986_ = lean_unbox_usize(v_x_3982_);
lean_dec(v_x_3982_);
v_x_2323__boxed_3987_ = lean_unbox_usize(v_x_3983_);
lean_dec(v_x_3983_);
v_res_3988_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4(v_00_u03b2_3980_, v_x_3981_, v_x_2322__boxed_3986_, v_x_2323__boxed_3987_, v_x_3984_, v_x_3985_);
return v_res_3988_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5(lean_object* v_00_u03b2_3989_, lean_object* v_n_3990_, lean_object* v_k_3991_, lean_object* v_v_3992_){
_start:
{
lean_object* v___x_3993_; 
v___x_3993_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5___redArg(v_n_3990_, v_k_3991_, v_v_3992_);
return v___x_3993_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6(lean_object* v_00_u03b2_3994_, size_t v_depth_3995_, lean_object* v_keys_3996_, lean_object* v_vals_3997_, lean_object* v_heq_3998_, lean_object* v_i_3999_, lean_object* v_entries_4000_){
_start:
{
lean_object* v___x_4001_; 
v___x_4001_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___redArg(v_depth_3995_, v_keys_3996_, v_vals_3997_, v_i_3999_, v_entries_4000_);
return v___x_4001_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6___boxed(lean_object* v_00_u03b2_4002_, lean_object* v_depth_4003_, lean_object* v_keys_4004_, lean_object* v_vals_4005_, lean_object* v_heq_4006_, lean_object* v_i_4007_, lean_object* v_entries_4008_){
_start:
{
size_t v_depth_boxed_4009_; lean_object* v_res_4010_; 
v_depth_boxed_4009_ = lean_unbox_usize(v_depth_4003_);
lean_dec(v_depth_4003_);
v_res_4010_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__6(v_00_u03b2_4002_, v_depth_boxed_4009_, v_keys_4004_, v_vals_4005_, v_heq_4006_, v_i_4007_, v_entries_4008_);
lean_dec_ref(v_vals_4005_);
lean_dec_ref(v_keys_4004_);
return v_res_4010_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_4011_, lean_object* v_x_4012_, lean_object* v_x_4013_, lean_object* v_x_4014_, lean_object* v_x_4015_){
_start:
{
lean_object* v___x_4016_; 
v___x_4016_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1_spec__1_spec__4_spec__5_spec__6___redArg(v_x_4012_, v_x_4013_, v_x_4014_, v_x_4015_);
return v___x_4016_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(size_t v_sz_4017_, size_t v_i_4018_, lean_object* v_bs_4019_){
_start:
{
uint8_t v___x_4020_; 
v___x_4020_ = lean_usize_dec_lt(v_i_4018_, v_sz_4017_);
if (v___x_4020_ == 0)
{
return v_bs_4019_;
}
else
{
lean_object* v_v_4021_; lean_object* v___x_4022_; lean_object* v_bs_x27_4023_; lean_object* v___x_4024_; size_t v___x_4025_; size_t v___x_4026_; lean_object* v___x_4027_; 
v_v_4021_ = lean_array_uget(v_bs_4019_, v_i_4018_);
v___x_4022_ = lean_unsigned_to_nat(0u);
v_bs_x27_4023_ = lean_array_uset(v_bs_4019_, v_i_4018_, v___x_4022_);
v___x_4024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4024_, 0, v_v_4021_);
v___x_4025_ = ((size_t)1ULL);
v___x_4026_ = lean_usize_add(v_i_4018_, v___x_4025_);
v___x_4027_ = lean_array_uset(v_bs_x27_4023_, v_i_4018_, v___x_4024_);
v_i_4018_ = v___x_4026_;
v_bs_4019_ = v___x_4027_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0___boxed(lean_object* v_sz_4029_, lean_object* v_i_4030_, lean_object* v_bs_4031_){
_start:
{
size_t v_sz_boxed_4032_; size_t v_i_boxed_4033_; lean_object* v_res_4034_; 
v_sz_boxed_4032_ = lean_unbox_usize(v_sz_4029_);
lean_dec(v_sz_4029_);
v_i_boxed_4033_ = lean_unbox_usize(v_i_4030_);
lean_dec(v_i_4030_);
v_res_4034_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_boxed_4032_, v_i_boxed_4033_, v_bs_4031_);
return v_res_4034_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl___lam__0(lean_object* v_mvarId_4035_, lean_object* v_fvars_4036_, lean_object* v_fvarIds_4037_, lean_object* v_givenNames_x27_4038_, lean_object* v_targetNew_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_){
_start:
{
lean_object* v___y_4045_; uint8_t v___y_4046_; 
lean_inc(v_mvarId_4035_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_4035_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_);
v___y_4045_ = _res.v0;
v___y_4046_ = _res.v1;
}
if (v___y_4046_ == 0)
{
lean_object* v___y_4047_; uint8_t v___y_4048_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_targetNew_4039_, v___y_4045_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_);
v___y_4047_ = _res.v0;
v___y_4048_ = _res.v1;
}
if (v___y_4048_ == 0)
{
size_t v_sz_4049_; size_t v___x_4050_; lean_object* v___x_4051_; uint8_t v___x_4052_; uint8_t v___x_4053_; uint8_t v___x_4054_; lean_object* v___y_4055_; uint8_t v___y_4056_; 
v_sz_4049_ = lean_array_size(v_fvarIds_4037_);
v___x_4050_ = ((size_t)0ULL);
lean_inc_ref(v_fvarIds_4037_);
v___x_4051_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLets_spec__0(v_sz_4049_, v___x_4050_, v_fvarIds_4037_);
v___x_4052_ = 0;
v___x_4053_ = 1;
v___x_4054_ = 1;
lean_inc(v___y_4047_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v___x_4051_, v___y_4047_, v___x_4052_, v___x_4053_, v___x_4054_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_);
v___y_4055_ = _res.v0;
v___y_4056_ = _res.v1;
}
lean_dec_ref(v___x_4051_);
if (v___y_4056_ == 0)
{
lean_object* v___y_4057_; uint8_t v___y_4058_; lean_object* v___x_4059_; size_t v_sz_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; lean_object* v___x_4064_; uint8_t v_tag_4065_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_extractLets_spec__1___redArg(v_mvarId_4035_, v___y_4055_, v___y_4041_);
v___y_4057_ = _res.v0;
v___y_4058_ = _res.v1;
}
lean_dec(v___y_4057_);
v___x_4059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4059_, 0, v_fvarIds_4037_);
lean_ctor_set(v___x_4059_, 1, v_givenNames_x27_4038_);
v_sz_4060_ = lean_array_size(v_fvars_4036_);
v___x_4061_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_4060_, v___x_4050_, v_fvars_4036_);
v___x_4062_ = l_Lean_Expr_mvarId_x21(v___y_4047_);
lean_dec(v___y_4047_);
v___x_4063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4063_, 0, v___x_4061_);
lean_ctor_set(v___x_4063_, 1, v___x_4062_);
v___x_4064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4064_, 0, v___x_4059_);
lean_ctor_set(v___x_4064_, 1, v___x_4063_);
v_tag_4065_ = 0;
struct lean_results_1 _res = {v___x_4064_, v_tag_4065_};
return _res;
}
else
{
uint8_t v_tag_4066_; 
lean_dec(v___y_4047_);
lean_dec(v_givenNames_x27_4038_);
lean_dec_ref(v_fvarIds_4037_);
lean_dec_ref(v_fvars_4036_);
lean_dec(v_mvarId_4035_);
v_tag_4066_ = 1;
struct lean_results_1 _res = {v___y_4055_, v_tag_4066_};
return _res;
}
}
else
{
uint8_t v_tag_4067_; 
lean_dec(v_givenNames_x27_4038_);
lean_dec_ref(v_fvarIds_4037_);
lean_dec_ref(v_fvars_4036_);
lean_dec(v_mvarId_4035_);
v_tag_4067_ = 1;
struct lean_results_1 _res = {v___y_4047_, v_tag_4067_};
return _res;
}
}
else
{
uint8_t v_tag_4068_; 
lean_dec_ref(v_targetNew_4039_);
lean_dec(v_givenNames_x27_4038_);
lean_dec_ref(v_fvarIds_4037_);
lean_dec_ref(v_fvars_4036_);
lean_dec(v_mvarId_4035_);
v_tag_4068_ = 1;
struct lean_results_1 _res = {v___y_4045_, v_tag_4068_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__0___boxed(lean_object* v_mvarId_4069_, lean_object* v_fvars_4070_, lean_object* v_fvarIds_4071_, lean_object* v_givenNames_x27_4072_, lean_object* v_targetNew_4073_, lean_object* v___y_4074_, lean_object* v___y_4075_, lean_object* v___y_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_){
_start:
{
lean_object* v_res_4079_; 
{
struct lean_results_1 _res = l_Lean_MVarId_extractLetsLocalDecl___lam__0(v_mvarId_4069_, v_fvars_4070_, v_fvarIds_4071_, v_givenNames_x27_4072_, v_targetNew_4073_, v___y_4074_, v___y_4075_, v___y_4076_, v___y_4077_);
v_res_4079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4079_, 0, _res.v0);
}
lean_dec(v___y_4077_);
lean_dec_ref(v___y_4076_);
lean_dec(v___y_4075_);
lean_dec_ref(v___y_4074_);
return v_res_4079_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl___lam__1(lean_object* v___x_4080_, lean_object* v_binderName_4081_, lean_object* v_body_4082_, uint8_t v_binderInfo_4083_, lean_object* v___f_4084_, lean_object* v_binderType_4085_, lean_object* v___x_4086_, lean_object* v_mvarId_4087_, lean_object* v_fvarIds_4088_, lean_object* v_es_4089_, lean_object* v_givenNames_x27_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_){
_start:
{
lean_object* v___x_4096_; lean_object* v___x_4097_; lean_object* v___x_4101_; uint8_t v___x_4102_; 
v___x_4096_ = lean_unsigned_to_nat(0u);
v___x_4097_ = lean_array_get_borrowed(v___x_4080_, v_es_4089_, v___x_4096_);
v___x_4101_ = lean_array_get_size(v_fvarIds_4088_);
v___x_4102_ = lean_nat_dec_eq(v___x_4101_, v___x_4096_);
if (v___x_4102_ == 0)
{
lean_dec(v_mvarId_4087_);
lean_dec(v___x_4086_);
goto v___jp_4098_;
}
else
{
uint8_t v___x_4103_; 
v___x_4103_ = lean_expr_eqv(v_binderType_4085_, v___x_4097_);
if (v___x_4103_ == 0)
{
lean_dec(v_mvarId_4087_);
lean_dec(v___x_4086_);
goto v___jp_4098_;
}
else
{
lean_object* v___y_4104_; uint8_t v___y_4105_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4086_, v_mvarId_4087_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_);
v___y_4104_ = _res.v0;
v___y_4105_ = _res.v1;
}
if (v___y_4105_ == 0)
{
lean_dec(v___y_4104_);
goto v___jp_4098_;
}
else
{
uint8_t v_tag_4106_; 
lean_dec(v_givenNames_x27_4090_);
lean_dec_ref(v_fvarIds_4088_);
lean_dec_ref(v___f_4084_);
lean_dec_ref(v_body_4082_);
lean_dec(v_binderName_4081_);
v_tag_4106_ = 1;
struct lean_results_1 _res = {v___y_4104_, v_tag_4106_};
return _res;
}
}
}
v___jp_4098_:
{
lean_object* v___x_4099_; lean_object* v___x_4100_; 
lean_inc(v___x_4097_);
v___x_4099_ = l_Lean_Expr_forallE___override(v_binderName_4081_, v___x_4097_, v_body_4082_, v_binderInfo_4083_);
lean_inc(v___y_4094_);
lean_inc_ref(v___y_4093_);
lean_inc(v___y_4092_);
lean_inc_ref(v___y_4091_);
v___x_4100_ = lean_apply_8(v___f_4084_, v_fvarIds_4088_, v_givenNames_x27_4090_, v___x_4099_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4100_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4100_);
lean_dec_ref(v___x_4100_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__1___boxed(lean_object* v___x_4107_, lean_object* v_binderName_4108_, lean_object* v_body_4109_, lean_object* v_binderInfo_4110_, lean_object* v___f_4111_, lean_object* v_binderType_4112_, lean_object* v___x_4113_, lean_object* v_mvarId_4114_, lean_object* v_fvarIds_4115_, lean_object* v_es_4116_, lean_object* v_givenNames_x27_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_){
_start:
{
uint8_t v_binderInfo_1601__boxed_4123_; lean_object* v_res_4124_; 
v_binderInfo_1601__boxed_4123_ = lean_unbox(v_binderInfo_4110_);
{
struct lean_results_1 _res = l_Lean_MVarId_extractLetsLocalDecl___lam__1(v___x_4107_, v_binderName_4108_, v_body_4109_, v_binderInfo_1601__boxed_4123_, v___f_4111_, v_binderType_4112_, v___x_4113_, v_mvarId_4114_, v_fvarIds_4115_, v_es_4116_, v_givenNames_x27_4117_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
v_res_4124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4124_, 0, _res.v0);
}
lean_dec(v___y_4121_);
lean_dec_ref(v___y_4120_);
lean_dec(v___y_4119_);
lean_dec_ref(v___y_4118_);
lean_dec_ref(v_es_4116_);
lean_dec_ref(v_binderType_4112_);
lean_dec_ref(v___x_4107_);
return v_res_4124_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl___lam__2(lean_object* v___x_4125_, lean_object* v_declName_4126_, lean_object* v_body_4127_, uint8_t v_nondep_4128_, lean_object* v___f_4129_, lean_object* v_type_4130_, lean_object* v_value_4131_, lean_object* v___x_4132_, lean_object* v_mvarId_4133_, lean_object* v_fvarIds_4134_, lean_object* v_es_4135_, lean_object* v_givenNames_x27_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_){
_start:
{
lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___x_4149_; uint8_t v___x_4150_; 
v___x_4142_ = lean_unsigned_to_nat(0u);
v___x_4143_ = lean_array_get_borrowed(v___x_4125_, v_es_4135_, v___x_4142_);
v___x_4144_ = lean_unsigned_to_nat(1u);
v___x_4145_ = lean_array_get_borrowed(v___x_4125_, v_es_4135_, v___x_4144_);
v___x_4149_ = lean_array_get_size(v_fvarIds_4134_);
v___x_4150_ = lean_nat_dec_eq(v___x_4149_, v___x_4142_);
if (v___x_4150_ == 0)
{
lean_dec(v_mvarId_4133_);
lean_dec(v___x_4132_);
goto v___jp_4146_;
}
else
{
uint8_t v___x_4151_; 
v___x_4151_ = lean_expr_eqv(v_type_4130_, v___x_4143_);
if (v___x_4151_ == 0)
{
lean_dec(v_mvarId_4133_);
lean_dec(v___x_4132_);
goto v___jp_4146_;
}
else
{
uint8_t v___x_4152_; 
v___x_4152_ = lean_expr_eqv(v_value_4131_, v___x_4145_);
if (v___x_4152_ == 0)
{
lean_dec(v_mvarId_4133_);
lean_dec(v___x_4132_);
goto v___jp_4146_;
}
else
{
lean_object* v___y_4153_; uint8_t v___y_4154_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4132_, v_mvarId_4133_, v___y_4137_, v___y_4138_, v___y_4139_, v___y_4140_);
v___y_4153_ = _res.v0;
v___y_4154_ = _res.v1;
}
if (v___y_4154_ == 0)
{
lean_dec(v___y_4153_);
goto v___jp_4146_;
}
else
{
uint8_t v_tag_4155_; 
lean_dec(v_givenNames_x27_4136_);
lean_dec_ref(v_fvarIds_4134_);
lean_dec_ref(v___f_4129_);
lean_dec_ref(v_body_4127_);
lean_dec(v_declName_4126_);
v_tag_4155_ = 1;
struct lean_results_1 _res = {v___y_4153_, v_tag_4155_};
return _res;
}
}
}
}
v___jp_4146_:
{
lean_object* v___x_4147_; lean_object* v___x_4148_; 
lean_inc(v___x_4145_);
lean_inc(v___x_4143_);
v___x_4147_ = l_Lean_Expr_letE___override(v_declName_4126_, v___x_4143_, v___x_4145_, v_body_4127_, v_nondep_4128_);
lean_inc(v___y_4140_);
lean_inc_ref(v___y_4139_);
lean_inc(v___y_4138_);
lean_inc_ref(v___y_4137_);
v___x_4148_ = lean_apply_8(v___f_4129_, v_fvarIds_4134_, v_givenNames_x27_4136_, v___x_4147_, v___y_4137_, v___y_4138_, v___y_4139_, v___y_4140_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4148_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4148_);
lean_dec_ref(v___x_4148_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__2___boxed(lean_object** _args){
lean_object* v___x_4156_ = _args[0];
lean_object* v_declName_4157_ = _args[1];
lean_object* v_body_4158_ = _args[2];
lean_object* v_nondep_4159_ = _args[3];
lean_object* v___f_4160_ = _args[4];
lean_object* v_type_4161_ = _args[5];
lean_object* v_value_4162_ = _args[6];
lean_object* v___x_4163_ = _args[7];
lean_object* v_mvarId_4164_ = _args[8];
lean_object* v_fvarIds_4165_ = _args[9];
lean_object* v_es_4166_ = _args[10];
lean_object* v_givenNames_x27_4167_ = _args[11];
lean_object* v___y_4168_ = _args[12];
lean_object* v___y_4169_ = _args[13];
lean_object* v___y_4170_ = _args[14];
lean_object* v___y_4171_ = _args[15];
lean_object* v___y_4172_ = _args[16];
_start:
{
uint8_t v_nondep_1662__boxed_4173_; lean_object* v_res_4174_; 
v_nondep_1662__boxed_4173_ = lean_unbox(v_nondep_4159_);
{
struct lean_results_1 _res = l_Lean_MVarId_extractLetsLocalDecl___lam__2(v___x_4156_, v_declName_4157_, v_body_4158_, v_nondep_1662__boxed_4173_, v___f_4160_, v_type_4161_, v_value_4162_, v___x_4163_, v_mvarId_4164_, v_fvarIds_4165_, v_es_4166_, v_givenNames_x27_4167_, v___y_4168_, v___y_4169_, v___y_4170_, v___y_4171_);
v_res_4174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4174_, 0, _res.v0);
}
lean_dec(v___y_4171_);
lean_dec_ref(v___y_4170_);
lean_dec(v___y_4169_);
lean_dec_ref(v___y_4168_);
lean_dec_ref(v_es_4166_);
lean_dec_ref(v_value_4162_);
lean_dec_ref(v_type_4161_);
lean_dec_ref(v___x_4156_);
return v_res_4174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl___lam__3(lean_object* v_mvarId_4182_, lean_object* v___x_4183_, lean_object* v___f_4184_, lean_object* v___x_4185_, lean_object* v_givenNames_4186_, lean_object* v_config_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_){
_start:
{
lean_object* v___y_4193_; uint8_t v___y_4194_; 
lean_inc(v_mvarId_4182_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_4182_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_);
v___y_4193_ = _res.v0;
v___y_4194_ = _res.v1;
}
if (v___y_4194_ == 0)
{
switch(lean_obj_tag(v___y_4193_))
{
case 7:
{
lean_object* v_binderName_4195_; lean_object* v_binderType_4196_; lean_object* v_body_4197_; uint8_t v_binderInfo_4198_; lean_object* v___x_4199_; lean_object* v___f_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; 
v_binderName_4195_ = lean_ctor_get(v___y_4193_, 0);
lean_inc(v_binderName_4195_);
v_binderType_4196_ = lean_ctor_get(v___y_4193_, 1);
lean_inc_ref_n(v_binderType_4196_, 2);
v_body_4197_ = lean_ctor_get(v___y_4193_, 2);
lean_inc_ref(v_body_4197_);
v_binderInfo_4198_ = lean_ctor_get_uint8(v___y_4193_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___y_4193_, 3);
v___x_4199_ = lean_box(v_binderInfo_4198_);
v___f_4200_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__1___boxed), 16, 8);
lean_closure_set(v___f_4200_, 0, v___x_4183_);
lean_closure_set(v___f_4200_, 1, v_binderName_4195_);
lean_closure_set(v___f_4200_, 2, v_body_4197_);
lean_closure_set(v___f_4200_, 3, v___x_4199_);
lean_closure_set(v___f_4200_, 4, v___f_4184_);
lean_closure_set(v___f_4200_, 5, v_binderType_4196_);
lean_closure_set(v___f_4200_, 6, v___x_4185_);
lean_closure_set(v___f_4200_, 7, v_mvarId_4182_);
v___x_4201_ = lean_unsigned_to_nat(1u);
v___x_4202_ = lean_mk_empty_array_with_capacity(v___x_4201_);
v___x_4203_ = lean_array_push(v___x_4202_, v_binderType_4196_);
return l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_4203_, v_givenNames_4186_, v___f_4200_, v_config_4187_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_);
}
case 8:
{
lean_object* v_declName_4206_; lean_object* v_type_4207_; lean_object* v_value_4208_; lean_object* v_body_4209_; uint8_t v_nondep_4210_; lean_object* v___x_4211_; lean_object* v___f_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; 
v_declName_4206_ = lean_ctor_get(v___y_4193_, 0);
lean_inc(v_declName_4206_);
v_type_4207_ = lean_ctor_get(v___y_4193_, 1);
lean_inc_ref_n(v_type_4207_, 2);
v_value_4208_ = lean_ctor_get(v___y_4193_, 2);
lean_inc_ref_n(v_value_4208_, 2);
v_body_4209_ = lean_ctor_get(v___y_4193_, 3);
lean_inc_ref(v_body_4209_);
v_nondep_4210_ = lean_ctor_get_uint8(v___y_4193_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v___y_4193_, 4);
v___x_4211_ = lean_box(v_nondep_4210_);
v___f_4212_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__2___boxed), 17, 9);
lean_closure_set(v___f_4212_, 0, v___x_4183_);
lean_closure_set(v___f_4212_, 1, v_declName_4206_);
lean_closure_set(v___f_4212_, 2, v_body_4209_);
lean_closure_set(v___f_4212_, 3, v___x_4211_);
lean_closure_set(v___f_4212_, 4, v___f_4184_);
lean_closure_set(v___f_4212_, 5, v_type_4207_);
lean_closure_set(v___f_4212_, 6, v_value_4208_);
lean_closure_set(v___f_4212_, 7, v___x_4185_);
lean_closure_set(v___f_4212_, 8, v_mvarId_4182_);
v___x_4213_ = lean_unsigned_to_nat(2u);
v___x_4214_ = lean_mk_empty_array_with_capacity(v___x_4213_);
v___x_4215_ = lean_array_push(v___x_4214_, v_type_4207_);
v___x_4216_ = lean_array_push(v___x_4215_, v_value_4208_);
return l_Lean_Meta_extractLets___at___00Lean_MVarId_extractLets_spec__2___redArg(v___x_4216_, v_givenNames_4186_, v___f_4212_, v_config_4187_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_);
}
default: 
{
lean_object* v___x_4219_; lean_object* v___x_4220_; 
lean_dec(v___y_4193_);
lean_dec(v_givenNames_4186_);
lean_dec_ref(v___f_4184_);
lean_dec_ref(v___x_4183_);
v___x_4219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4219_, 0, v_mvarId_4182_);
v___x_4220_ = ((lean_object*)(l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3));
return l_Lean_Meta_throwTacticEx___redArg(v___x_4185_, v___x_4219_, v___x_4220_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_);
}
}
}
else
{
uint8_t v_tag_4223_; 
lean_dec(v_givenNames_4186_);
lean_dec(v___x_4185_);
lean_dec_ref(v___f_4184_);
lean_dec_ref(v___x_4183_);
lean_dec(v_mvarId_4182_);
v_tag_4223_ = 1;
struct lean_results_1 _res = {v___y_4193_, v_tag_4223_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__3___boxed(lean_object* v_mvarId_4224_, lean_object* v___x_4225_, lean_object* v___f_4226_, lean_object* v___x_4227_, lean_object* v_givenNames_4228_, lean_object* v_config_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_){
_start:
{
lean_object* v_res_4235_; 
{
struct lean_results_1 _res = l_Lean_MVarId_extractLetsLocalDecl___lam__3(v_mvarId_4224_, v___x_4225_, v___f_4226_, v___x_4227_, v_givenNames_4228_, v_config_4229_, v___y_4230_, v___y_4231_, v___y_4232_, v___y_4233_);
v_res_4235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4235_, 0, _res.v0);
}
lean_dec(v___y_4233_);
lean_dec_ref(v___y_4232_);
lean_dec(v___y_4231_);
lean_dec_ref(v___y_4230_);
lean_dec_ref(v_config_4229_);
return v_res_4235_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl___lam__4(lean_object* v___x_4236_, lean_object* v___x_4237_, lean_object* v_givenNames_4238_, lean_object* v_config_4239_, lean_object* v_mvarId_4240_, lean_object* v_fvars_4241_, lean_object* v___y_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_){
_start:
{
lean_object* v___f_4247_; lean_object* v___f_4248_; 
lean_inc_n(v_mvarId_4240_, 2);
v___f_4247_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__0___boxed), 10, 2);
lean_closure_set(v___f_4247_, 0, v_mvarId_4240_);
lean_closure_set(v___f_4247_, 1, v_fvars_4241_);
v___f_4248_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__3___boxed), 11, 6);
lean_closure_set(v___f_4248_, 0, v_mvarId_4240_);
lean_closure_set(v___f_4248_, 1, v___x_4236_);
lean_closure_set(v___f_4248_, 2, v___f_4247_);
lean_closure_set(v___f_4248_, 3, v___x_4237_);
lean_closure_set(v___f_4248_, 4, v_givenNames_4238_);
lean_closure_set(v___f_4248_, 5, v_config_4239_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4240_, v___f_4248_, v___y_4242_, v___y_4243_, v___y_4244_, v___y_4245_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___lam__4___boxed(lean_object* v___x_4251_, lean_object* v___x_4252_, lean_object* v_givenNames_4253_, lean_object* v_config_4254_, lean_object* v_mvarId_4255_, lean_object* v_fvars_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_, lean_object* v___y_4260_, lean_object* v___y_4261_){
_start:
{
lean_object* v_res_4262_; 
{
struct lean_results_1 _res = l_Lean_MVarId_extractLetsLocalDecl___lam__4(v___x_4251_, v___x_4252_, v_givenNames_4253_, v_config_4254_, v_mvarId_4255_, v_fvars_4256_, v___y_4257_, v___y_4258_, v___y_4259_, v___y_4260_);
v_res_4262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4262_, 0, _res.v0);
}
lean_dec(v___y_4260_);
lean_dec_ref(v___y_4259_);
lean_dec(v___y_4258_);
lean_dec_ref(v___y_4257_);
return v_res_4262_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl(lean_object* v_mvarId_4263_, lean_object* v_fvarId_4264_, lean_object* v_givenNames_4265_, lean_object* v_config_4266_, lean_object* v_a_4267_, lean_object* v_a_4268_, lean_object* v_a_4269_, lean_object* v_a_4270_){
_start:
{
lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___f_4274_; lean_object* v___y_4275_; uint8_t v___y_4276_; 
v___x_4272_ = l_Lean_instInhabitedExpr;
v___x_4273_ = ((lean_object*)(l_Lean_MVarId_extractLets___closed__1));
v___f_4274_ = lean_alloc_closure((void*)(l_Lean_MVarId_extractLetsLocalDecl___lam__4___boxed), 11, 4);
lean_closure_set(v___f_4274_, 0, v___x_4272_);
lean_closure_set(v___f_4274_, 1, v___x_4273_);
lean_closure_set(v___f_4274_, 2, v_givenNames_4265_);
lean_closure_set(v___f_4274_, 3, v_config_4266_);
lean_inc(v_mvarId_4263_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_4263_, v___x_4273_, v_a_4267_, v_a_4268_, v_a_4269_, v_a_4270_);
v___y_4275_ = _res.v0;
v___y_4276_ = _res.v1;
}
if (v___y_4276_ == 0)
{
lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; uint8_t v___x_4280_; 
lean_dec(v___y_4275_);
v___x_4277_ = lean_unsigned_to_nat(1u);
v___x_4278_ = lean_mk_empty_array_with_capacity(v___x_4277_);
v___x_4279_ = lean_array_push(v___x_4278_, v_fvarId_4264_);
v___x_4280_ = 0;
return l_Lean_MVarId_withReverted___redArg(v_mvarId_4263_, v___x_4279_, v___f_4274_, v___x_4280_, v_a_4267_, v_a_4268_, v_a_4269_, v_a_4270_);
}
else
{
uint8_t v_tag_4283_; 
lean_dec_ref(v___f_4274_);
lean_dec(v_fvarId_4264_);
lean_dec(v_mvarId_4263_);
v_tag_4283_ = 1;
struct lean_results_1 _res = {v___y_4275_, v_tag_4283_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_extractLetsLocalDecl___boxed(lean_object* v_mvarId_4284_, lean_object* v_fvarId_4285_, lean_object* v_givenNames_4286_, lean_object* v_config_4287_, lean_object* v_a_4288_, lean_object* v_a_4289_, lean_object* v_a_4290_, lean_object* v_a_4291_, lean_object* v_a_4292_){
_start:
{
lean_object* v_res_4293_; 
{
struct lean_results_1 _res = l_Lean_MVarId_extractLetsLocalDecl(v_mvarId_4284_, v_fvarId_4285_, v_givenNames_4286_, v_config_4287_, v_a_4288_, v_a_4289_, v_a_4290_, v_a_4291_);
v_res_4293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4293_, 0, _res.v0);
}
lean_dec(v_a_4291_);
lean_dec_ref(v_a_4290_);
lean_dec(v_a_4289_);
lean_dec_ref(v_a_4288_);
return v_res_4293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLets___lam__0(lean_object* v_mvarId_4294_, lean_object* v___x_4295_, lean_object* v_config_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_){
_start:
{
lean_object* v___y_4302_; uint8_t v___y_4303_; 
lean_inc(v___x_4295_);
lean_inc(v_mvarId_4294_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_4294_, v___x_4295_, v___y_4297_, v___y_4298_, v___y_4299_, v___y_4300_);
v___y_4302_ = _res.v0;
v___y_4303_ = _res.v1;
}
if (v___y_4303_ == 0)
{
lean_object* v___y_4304_; uint8_t v___y_4305_; 
lean_dec(v___y_4302_);
lean_inc(v_mvarId_4294_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_4294_, v___y_4297_, v___y_4298_, v___y_4299_, v___y_4300_);
v___y_4304_ = _res.v0;
v___y_4305_ = _res.v1;
}
if (v___y_4305_ == 0)
{
lean_object* v___y_4306_; uint8_t v___y_4307_; 
lean_inc(v___y_4304_);
{
struct lean_results_1 _res = l_Lean_Meta_liftLets(v___y_4304_, v_config_4296_, v___y_4297_, v___y_4298_, v___y_4299_, v___y_4300_);
v___y_4306_ = _res.v0;
v___y_4307_ = _res.v1;
}
if (v___y_4307_ == 0)
{
uint8_t v___x_4308_; 
v___x_4308_ = lean_expr_eqv(v___y_4304_, v___y_4306_);
lean_dec(v___y_4304_);
if (v___x_4308_ == 0)
{
lean_dec(v___x_4295_);
return l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4294_, v___y_4306_, v___y_4297_, v___y_4298_, v___y_4299_, v___y_4300_);
}
else
{
lean_object* v___y_4311_; uint8_t v___y_4312_; 
lean_inc(v_mvarId_4294_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4295_, v_mvarId_4294_, v___y_4297_, v___y_4298_, v___y_4299_, v___y_4300_);
v___y_4311_ = _res.v0;
v___y_4312_ = _res.v1;
}
if (v___y_4312_ == 0)
{
lean_dec(v___y_4311_);
return l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4294_, v___y_4306_, v___y_4297_, v___y_4298_, v___y_4299_, v___y_4300_);
}
else
{
uint8_t v_tag_4315_; 
lean_dec(v___y_4306_);
lean_dec(v_mvarId_4294_);
v_tag_4315_ = 1;
struct lean_results_1 _res = {v___y_4311_, v_tag_4315_};
return _res;
}
}
}
else
{
uint8_t v_tag_4316_; 
lean_dec(v___y_4304_);
lean_dec(v___x_4295_);
lean_dec(v_mvarId_4294_);
v_tag_4316_ = 1;
struct lean_results_1 _res = {v___y_4306_, v_tag_4316_};
return _res;
}
}
else
{
uint8_t v_tag_4317_; 
lean_dec_ref(v_config_4296_);
lean_dec(v___x_4295_);
lean_dec(v_mvarId_4294_);
v_tag_4317_ = 1;
struct lean_results_1 _res = {v___y_4304_, v_tag_4317_};
return _res;
}
}
else
{
uint8_t v_tag_4318_; 
lean_dec_ref(v_config_4296_);
lean_dec(v___x_4295_);
lean_dec(v_mvarId_4294_);
v_tag_4318_ = 1;
struct lean_results_1 _res = {v___y_4302_, v_tag_4318_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___lam__0___boxed(lean_object* v_mvarId_4319_, lean_object* v___x_4320_, lean_object* v_config_4321_, lean_object* v___y_4322_, lean_object* v___y_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_){
_start:
{
lean_object* v_res_4327_; 
{
struct lean_results_1 _res = l_Lean_MVarId_liftLets___lam__0(v_mvarId_4319_, v___x_4320_, v_config_4321_, v___y_4322_, v___y_4323_, v___y_4324_, v___y_4325_);
v_res_4327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4327_, 0, _res.v0);
}
lean_dec(v___y_4325_);
lean_dec_ref(v___y_4324_);
lean_dec(v___y_4323_);
lean_dec_ref(v___y_4322_);
return v_res_4327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLets(lean_object* v_mvarId_4331_, lean_object* v_config_4332_, lean_object* v_a_4333_, lean_object* v_a_4334_, lean_object* v_a_4335_, lean_object* v_a_4336_){
_start:
{
lean_object* v___x_4338_; lean_object* v___f_4339_; 
v___x_4338_ = ((lean_object*)(l_Lean_MVarId_liftLets___closed__1));
lean_inc(v_mvarId_4331_);
v___f_4339_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLets___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4339_, 0, v_mvarId_4331_);
lean_closure_set(v___f_4339_, 1, v___x_4338_);
lean_closure_set(v___f_4339_, 2, v_config_4332_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4331_, v___f_4339_, v_a_4333_, v_a_4334_, v_a_4335_, v_a_4336_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLets___boxed(lean_object* v_mvarId_4342_, lean_object* v_config_4343_, lean_object* v_a_4344_, lean_object* v_a_4345_, lean_object* v_a_4346_, lean_object* v_a_4347_, lean_object* v_a_4348_){
_start:
{
lean_object* v_res_4349_; 
{
struct lean_results_1 _res = l_Lean_MVarId_liftLets(v_mvarId_4342_, v_config_4343_, v_a_4344_, v_a_4345_, v_a_4346_, v_a_4347_);
v_res_4349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4349_, 0, _res.v0);
}
lean_dec(v_a_4347_);
lean_dec_ref(v_a_4346_);
lean_dec(v_a_4345_);
lean_dec_ref(v_a_4344_);
return v_res_4349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLetsLocalDecl___lam__0(lean_object* v_mvarId_4350_, lean_object* v_fvars_4351_, lean_object* v_targetNew_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_){
_start:
{
lean_object* v___y_4358_; uint8_t v___y_4359_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4350_, v_targetNew_4352_, v___y_4353_, v___y_4354_, v___y_4355_, v___y_4356_);
v___y_4358_ = _res.v0;
v___y_4359_ = _res.v1;
}
if (v___y_4359_ == 0)
{
lean_object* v___x_4360_; size_t v_sz_4361_; size_t v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; uint8_t v_tag_4366_; 
v___x_4360_ = lean_box(0);
v_sz_4361_ = lean_array_size(v_fvars_4351_);
v___x_4362_ = ((size_t)0ULL);
v___x_4363_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_extractLetsLocalDecl_spec__0(v_sz_4361_, v___x_4362_, v_fvars_4351_);
v___x_4364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4364_, 0, v___x_4363_);
lean_ctor_set(v___x_4364_, 1, v___y_4358_);
v___x_4365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4365_, 0, v___x_4360_);
lean_ctor_set(v___x_4365_, 1, v___x_4364_);
v_tag_4366_ = 0;
struct lean_results_1 _res = {v___x_4365_, v_tag_4366_};
return _res;
}
else
{
uint8_t v_tag_4367_; 
lean_dec_ref(v_fvars_4351_);
v_tag_4367_ = 1;
struct lean_results_1 _res = {v___y_4358_, v_tag_4367_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__0___boxed(lean_object* v_mvarId_4368_, lean_object* v_fvars_4369_, lean_object* v_targetNew_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_){
_start:
{
lean_object* v_res_4376_; 
{
struct lean_results_1 _res = l_Lean_MVarId_liftLetsLocalDecl___lam__0(v_mvarId_4368_, v_fvars_4369_, v_targetNew_4370_, v___y_4371_, v___y_4372_, v___y_4373_, v___y_4374_);
v_res_4376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4376_, 0, _res.v0);
}
lean_dec(v___y_4374_);
lean_dec_ref(v___y_4373_);
lean_dec(v___y_4372_);
lean_dec_ref(v___y_4371_);
return v_res_4376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLetsLocalDecl___lam__1(lean_object* v_mvarId_4377_, lean_object* v_config_4378_, lean_object* v___f_4379_, lean_object* v___x_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_, lean_object* v___y_4383_, lean_object* v___y_4384_){
_start:
{
lean_object* v___y_4386_; uint8_t v___y_4387_; 
lean_inc(v_mvarId_4377_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_4377_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
v___y_4386_ = _res.v0;
v___y_4387_ = _res.v1;
}
if (v___y_4387_ == 0)
{
switch(lean_obj_tag(v___y_4386_))
{
case 7:
{
lean_object* v_binderName_4388_; lean_object* v_binderType_4389_; lean_object* v_body_4390_; uint8_t v_binderInfo_4391_; lean_object* v___y_4392_; uint8_t v___y_4393_; 
v_binderName_4388_ = lean_ctor_get(v___y_4386_, 0);
lean_inc(v_binderName_4388_);
v_binderType_4389_ = lean_ctor_get(v___y_4386_, 1);
lean_inc_ref_n(v_binderType_4389_, 2);
v_body_4390_ = lean_ctor_get(v___y_4386_, 2);
lean_inc_ref(v_body_4390_);
v_binderInfo_4391_ = lean_ctor_get_uint8(v___y_4386_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___y_4386_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_liftLets(v_binderType_4389_, v_config_4378_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
v___y_4392_ = _res.v0;
v___y_4393_ = _res.v1;
}
if (v___y_4393_ == 0)
{
lean_object* v___y_4395_; lean_object* v___y_4396_; lean_object* v___y_4397_; lean_object* v___y_4398_; uint8_t v___x_4401_; 
v___x_4401_ = lean_expr_eqv(v_binderType_4389_, v___y_4392_);
lean_dec_ref(v_binderType_4389_);
if (v___x_4401_ == 0)
{
lean_dec(v___x_4380_);
lean_dec(v_mvarId_4377_);
v___y_4395_ = v___y_4381_;
v___y_4396_ = v___y_4382_;
v___y_4397_ = v___y_4383_;
v___y_4398_ = v___y_4384_;
goto v___jp_4394_;
}
else
{
lean_object* v___y_4402_; uint8_t v___y_4403_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4380_, v_mvarId_4377_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
v___y_4402_ = _res.v0;
v___y_4403_ = _res.v1;
}
if (v___y_4403_ == 0)
{
lean_dec(v___y_4402_);
v___y_4395_ = v___y_4381_;
v___y_4396_ = v___y_4382_;
v___y_4397_ = v___y_4383_;
v___y_4398_ = v___y_4384_;
goto v___jp_4394_;
}
else
{
uint8_t v_tag_4404_; 
lean_dec(v___y_4392_);
lean_dec_ref(v_body_4390_);
lean_dec(v_binderName_4388_);
lean_dec(v___y_4384_);
lean_dec_ref(v___y_4383_);
lean_dec(v___y_4382_);
lean_dec_ref(v___y_4381_);
lean_dec_ref(v___f_4379_);
v_tag_4404_ = 1;
struct lean_results_1 _res = {v___y_4402_, v_tag_4404_};
return _res;
}
}
v___jp_4394_:
{
lean_object* v___x_4399_; lean_object* v___x_4400_; 
v___x_4399_ = l_Lean_Expr_forallE___override(v_binderName_4388_, v___y_4392_, v_body_4390_, v_binderInfo_4391_);
v___x_4400_ = lean_apply_6(v___f_4379_, v___x_4399_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4400_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4400_);
lean_dec_ref(v___x_4400_);
return _res;
}
}
else
{
uint8_t v_tag_4405_; 
lean_dec_ref(v_body_4390_);
lean_dec_ref(v_binderType_4389_);
lean_dec(v_binderName_4388_);
lean_dec(v___y_4384_);
lean_dec_ref(v___y_4383_);
lean_dec(v___y_4382_);
lean_dec_ref(v___y_4381_);
lean_dec(v___x_4380_);
lean_dec_ref(v___f_4379_);
lean_dec(v_mvarId_4377_);
v_tag_4405_ = 1;
struct lean_results_1 _res = {v___y_4392_, v_tag_4405_};
return _res;
}
}
case 8:
{
lean_object* v_declName_4406_; lean_object* v_type_4407_; lean_object* v_value_4408_; lean_object* v_body_4409_; uint8_t v_nondep_4410_; lean_object* v___y_4411_; uint8_t v___y_4412_; 
v_declName_4406_ = lean_ctor_get(v___y_4386_, 0);
lean_inc(v_declName_4406_);
v_type_4407_ = lean_ctor_get(v___y_4386_, 1);
lean_inc_ref_n(v_type_4407_, 2);
v_value_4408_ = lean_ctor_get(v___y_4386_, 2);
lean_inc_ref(v_value_4408_);
v_body_4409_ = lean_ctor_get(v___y_4386_, 3);
lean_inc_ref(v_body_4409_);
v_nondep_4410_ = lean_ctor_get_uint8(v___y_4386_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v___y_4386_, 4);
lean_inc_ref(v_config_4378_);
{
struct lean_results_1 _res = l_Lean_Meta_liftLets(v_type_4407_, v_config_4378_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
v___y_4411_ = _res.v0;
v___y_4412_ = _res.v1;
}
if (v___y_4412_ == 0)
{
lean_object* v___y_4413_; uint8_t v___y_4414_; 
lean_inc_ref(v_value_4408_);
{
struct lean_results_1 _res = l_Lean_Meta_liftLets(v_value_4408_, v_config_4378_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
v___y_4413_ = _res.v0;
v___y_4414_ = _res.v1;
}
if (v___y_4414_ == 0)
{
lean_object* v___y_4416_; lean_object* v___y_4417_; lean_object* v___y_4418_; lean_object* v___y_4419_; uint8_t v___x_4422_; 
v___x_4422_ = lean_expr_eqv(v_type_4407_, v___y_4411_);
lean_dec_ref(v_type_4407_);
if (v___x_4422_ == 0)
{
lean_dec_ref(v_value_4408_);
lean_dec(v___x_4380_);
lean_dec(v_mvarId_4377_);
v___y_4416_ = v___y_4381_;
v___y_4417_ = v___y_4382_;
v___y_4418_ = v___y_4383_;
v___y_4419_ = v___y_4384_;
goto v___jp_4415_;
}
else
{
uint8_t v___x_4423_; 
v___x_4423_ = lean_expr_eqv(v_value_4408_, v___y_4413_);
lean_dec_ref(v_value_4408_);
if (v___x_4423_ == 0)
{
lean_dec(v___x_4380_);
lean_dec(v_mvarId_4377_);
v___y_4416_ = v___y_4381_;
v___y_4417_ = v___y_4382_;
v___y_4418_ = v___y_4383_;
v___y_4419_ = v___y_4384_;
goto v___jp_4415_;
}
else
{
lean_object* v___y_4424_; uint8_t v___y_4425_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4380_, v_mvarId_4377_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
v___y_4424_ = _res.v0;
v___y_4425_ = _res.v1;
}
if (v___y_4425_ == 0)
{
lean_dec(v___y_4424_);
v___y_4416_ = v___y_4381_;
v___y_4417_ = v___y_4382_;
v___y_4418_ = v___y_4383_;
v___y_4419_ = v___y_4384_;
goto v___jp_4415_;
}
else
{
uint8_t v_tag_4426_; 
lean_dec(v___y_4413_);
lean_dec(v___y_4411_);
lean_dec_ref(v_body_4409_);
lean_dec(v_declName_4406_);
lean_dec(v___y_4384_);
lean_dec_ref(v___y_4383_);
lean_dec(v___y_4382_);
lean_dec_ref(v___y_4381_);
lean_dec_ref(v___f_4379_);
v_tag_4426_ = 1;
struct lean_results_1 _res = {v___y_4424_, v_tag_4426_};
return _res;
}
}
}
v___jp_4415_:
{
lean_object* v___x_4420_; lean_object* v___x_4421_; 
v___x_4420_ = l_Lean_Expr_letE___override(v_declName_4406_, v___y_4411_, v___y_4413_, v_body_4409_, v_nondep_4410_);
v___x_4421_ = lean_apply_6(v___f_4379_, v___x_4420_, v___y_4416_, v___y_4417_, v___y_4418_, v___y_4419_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4421_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4421_);
lean_dec_ref(v___x_4421_);
return _res;
}
}
else
{
uint8_t v_tag_4427_; 
lean_dec(v___y_4411_);
lean_dec_ref(v_body_4409_);
lean_dec_ref(v_value_4408_);
lean_dec_ref(v_type_4407_);
lean_dec(v_declName_4406_);
lean_dec(v___y_4384_);
lean_dec_ref(v___y_4383_);
lean_dec(v___y_4382_);
lean_dec_ref(v___y_4381_);
lean_dec(v___x_4380_);
lean_dec_ref(v___f_4379_);
lean_dec(v_mvarId_4377_);
v_tag_4427_ = 1;
struct lean_results_1 _res = {v___y_4413_, v_tag_4427_};
return _res;
}
}
else
{
uint8_t v_tag_4428_; 
lean_dec_ref(v_body_4409_);
lean_dec_ref(v_value_4408_);
lean_dec_ref(v_type_4407_);
lean_dec(v_declName_4406_);
lean_dec(v___y_4384_);
lean_dec_ref(v___y_4383_);
lean_dec(v___y_4382_);
lean_dec_ref(v___y_4381_);
lean_dec(v___x_4380_);
lean_dec_ref(v___f_4379_);
lean_dec_ref(v_config_4378_);
lean_dec(v_mvarId_4377_);
v_tag_4428_ = 1;
struct lean_results_1 _res = {v___y_4411_, v_tag_4428_};
return _res;
}
}
default: 
{
lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___y_4431_; uint8_t v___y_4432_; 
lean_dec(v___y_4386_);
lean_dec_ref(v___f_4379_);
lean_dec_ref(v_config_4378_);
v___x_4429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4429_, 0, v_mvarId_4377_);
v___x_4430_ = ((lean_object*)(l_Lean_MVarId_extractLetsLocalDecl___lam__3___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_4380_, v___x_4429_, v___x_4430_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
v___y_4431_ = _res.v0;
v___y_4432_ = _res.v1;
}
lean_dec(v___y_4384_);
lean_dec_ref(v___y_4383_);
lean_dec(v___y_4382_);
lean_dec_ref(v___y_4381_);
struct lean_results_1 _res = {v___y_4431_, v___y_4432_};
return _res;
}
}
}
else
{
uint8_t v_tag_4433_; 
lean_dec(v___y_4384_);
lean_dec_ref(v___y_4383_);
lean_dec(v___y_4382_);
lean_dec_ref(v___y_4381_);
lean_dec(v___x_4380_);
lean_dec_ref(v___f_4379_);
lean_dec_ref(v_config_4378_);
lean_dec(v_mvarId_4377_);
v_tag_4433_ = 1;
struct lean_results_1 _res = {v___y_4386_, v_tag_4433_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__1___boxed(lean_object* v_mvarId_4434_, lean_object* v_config_4435_, lean_object* v___f_4436_, lean_object* v___x_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_, lean_object* v___y_4442_){
_start:
{
lean_object* v_res_4443_; 
{
struct lean_results_1 _res = l_Lean_MVarId_liftLetsLocalDecl___lam__1(v_mvarId_4434_, v_config_4435_, v___f_4436_, v___x_4437_, v___y_4438_, v___y_4439_, v___y_4440_, v___y_4441_);
v_res_4443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4443_, 0, _res.v0);
}
return v_res_4443_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLetsLocalDecl___lam__2(lean_object* v_config_4444_, lean_object* v___x_4445_, lean_object* v_mvarId_4446_, lean_object* v_fvars_4447_, lean_object* v___y_4448_, lean_object* v___y_4449_, lean_object* v___y_4450_, lean_object* v___y_4451_){
_start:
{
lean_object* v___f_4453_; lean_object* v___f_4454_; 
lean_inc_n(v_mvarId_4446_, 2);
v___f_4453_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__0___boxed), 8, 2);
lean_closure_set(v___f_4453_, 0, v_mvarId_4446_);
lean_closure_set(v___f_4453_, 1, v_fvars_4447_);
v___f_4454_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4454_, 0, v_mvarId_4446_);
lean_closure_set(v___f_4454_, 1, v_config_4444_);
lean_closure_set(v___f_4454_, 2, v___f_4453_);
lean_closure_set(v___f_4454_, 3, v___x_4445_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4446_, v___f_4454_, v___y_4448_, v___y_4449_, v___y_4450_, v___y_4451_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___lam__2___boxed(lean_object* v_config_4457_, lean_object* v___x_4458_, lean_object* v_mvarId_4459_, lean_object* v_fvars_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_){
_start:
{
lean_object* v_res_4466_; 
{
struct lean_results_1 _res = l_Lean_MVarId_liftLetsLocalDecl___lam__2(v_config_4457_, v___x_4458_, v_mvarId_4459_, v_fvars_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_);
v_res_4466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4466_, 0, _res.v0);
}
lean_dec(v___y_4464_);
lean_dec_ref(v___y_4463_);
lean_dec(v___y_4462_);
lean_dec_ref(v___y_4461_);
return v_res_4466_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_liftLetsLocalDecl(lean_object* v_mvarId_4467_, lean_object* v_fvarId_4468_, lean_object* v_config_4469_, lean_object* v_a_4470_, lean_object* v_a_4471_, lean_object* v_a_4472_, lean_object* v_a_4473_){
_start:
{
lean_object* v___x_4475_; lean_object* v___f_4476_; lean_object* v___y_4477_; uint8_t v___y_4478_; 
v___x_4475_ = ((lean_object*)(l_Lean_MVarId_liftLets___closed__1));
v___f_4476_ = lean_alloc_closure((void*)(l_Lean_MVarId_liftLetsLocalDecl___lam__2___boxed), 9, 2);
lean_closure_set(v___f_4476_, 0, v_config_4469_);
lean_closure_set(v___f_4476_, 1, v___x_4475_);
lean_inc(v_mvarId_4467_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_4467_, v___x_4475_, v_a_4470_, v_a_4471_, v_a_4472_, v_a_4473_);
v___y_4477_ = _res.v0;
v___y_4478_ = _res.v1;
}
if (v___y_4478_ == 0)
{
lean_object* v___x_4479_; lean_object* v___x_4480_; lean_object* v___x_4481_; uint8_t v___x_4482_; lean_object* v___y_4483_; uint8_t v___y_4484_; 
lean_dec(v___y_4477_);
v___x_4479_ = lean_unsigned_to_nat(1u);
v___x_4480_ = lean_mk_empty_array_with_capacity(v___x_4479_);
v___x_4481_ = lean_array_push(v___x_4480_, v_fvarId_4468_);
v___x_4482_ = 0;
{
struct lean_results_1 _res = l_Lean_MVarId_withReverted___redArg(v_mvarId_4467_, v___x_4481_, v___f_4476_, v___x_4482_, v_a_4470_, v_a_4471_, v_a_4472_, v_a_4473_);
v___y_4483_ = _res.v0;
v___y_4484_ = _res.v1;
}
if (v___y_4484_ == 0)
{
lean_object* v_snd_4485_; uint8_t v_tag_4486_; 
v_snd_4485_ = lean_ctor_get(v___y_4483_, 1);
lean_inc(v_snd_4485_);
lean_dec(v___y_4483_);
v_tag_4486_ = 0;
struct lean_results_1 _res = {v_snd_4485_, v_tag_4486_};
return _res;
}
else
{
uint8_t v_tag_4487_; 
v_tag_4487_ = 1;
struct lean_results_1 _res = {v___y_4483_, v_tag_4487_};
return _res;
}
}
else
{
uint8_t v_tag_4488_; 
lean_dec_ref(v___f_4476_);
lean_dec(v_fvarId_4468_);
lean_dec(v_mvarId_4467_);
v_tag_4488_ = 1;
struct lean_results_1 _res = {v___y_4477_, v_tag_4488_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_liftLetsLocalDecl___boxed(lean_object* v_mvarId_4489_, lean_object* v_fvarId_4490_, lean_object* v_config_4491_, lean_object* v_a_4492_, lean_object* v_a_4493_, lean_object* v_a_4494_, lean_object* v_a_4495_, lean_object* v_a_4496_){
_start:
{
lean_object* v_res_4497_; 
{
struct lean_results_1 _res = l_Lean_MVarId_liftLetsLocalDecl(v_mvarId_4489_, v_fvarId_4490_, v_config_4491_, v_a_4492_, v_a_4493_, v_a_4494_, v_a_4495_);
v_res_4497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4497_, 0, _res.v0);
}
lean_dec(v_a_4495_);
lean_dec_ref(v_a_4494_);
lean_dec(v_a_4493_);
lean_dec_ref(v_a_4492_);
return v_res_4497_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_letToHave___lam__0(lean_object* v_mvarId_4498_, lean_object* v___x_4499_, uint8_t v_failIfUnchanged_4500_, lean_object* v___y_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_){
_start:
{
lean_object* v___y_4506_; uint8_t v___y_4507_; 
lean_inc(v___x_4499_);
lean_inc(v_mvarId_4498_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_4498_, v___x_4499_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4504_);
v___y_4506_ = _res.v0;
v___y_4507_ = _res.v1;
}
if (v___y_4507_ == 0)
{
lean_object* v___y_4508_; uint8_t v___y_4509_; 
lean_dec(v___y_4506_);
lean_inc(v_mvarId_4498_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_4498_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4504_);
v___y_4508_ = _res.v0;
v___y_4509_ = _res.v1;
}
if (v___y_4509_ == 0)
{
lean_object* v___y_4510_; uint8_t v___y_4511_; 
lean_inc(v___y_4508_);
{
struct lean_results_1 _res = l_Lean_Meta_letToHave(v___y_4508_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4504_);
v___y_4510_ = _res.v0;
v___y_4511_ = _res.v1;
}
if (v___y_4511_ == 0)
{
if (v_failIfUnchanged_4500_ == 0)
{
lean_dec(v___y_4508_);
lean_dec(v___x_4499_);
return l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4498_, v___y_4510_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4504_);
}
else
{
uint8_t v___x_4514_; 
v___x_4514_ = lean_expr_eqv(v___y_4508_, v___y_4510_);
lean_dec(v___y_4508_);
if (v___x_4514_ == 0)
{
lean_dec(v___x_4499_);
return l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4498_, v___y_4510_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4504_);
}
else
{
lean_object* v___y_4517_; uint8_t v___y_4518_; 
lean_inc(v_mvarId_4498_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4499_, v_mvarId_4498_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4504_);
v___y_4517_ = _res.v0;
v___y_4518_ = _res.v1;
}
if (v___y_4518_ == 0)
{
lean_dec(v___y_4517_);
return l_Lean_MVarId_replaceTargetDefEq(v_mvarId_4498_, v___y_4510_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4504_);
}
else
{
uint8_t v_tag_4521_; 
lean_dec(v___y_4510_);
lean_dec(v_mvarId_4498_);
v_tag_4521_ = 1;
struct lean_results_1 _res = {v___y_4517_, v_tag_4521_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4522_; 
lean_dec(v___y_4508_);
lean_dec(v___x_4499_);
lean_dec(v_mvarId_4498_);
v_tag_4522_ = 1;
struct lean_results_1 _res = {v___y_4510_, v_tag_4522_};
return _res;
}
}
else
{
uint8_t v_tag_4523_; 
lean_dec(v___x_4499_);
lean_dec(v_mvarId_4498_);
v_tag_4523_ = 1;
struct lean_results_1 _res = {v___y_4508_, v_tag_4523_};
return _res;
}
}
else
{
uint8_t v_tag_4524_; 
lean_dec(v___x_4499_);
lean_dec(v_mvarId_4498_);
v_tag_4524_ = 1;
struct lean_results_1 _res = {v___y_4506_, v_tag_4524_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___lam__0___boxed(lean_object* v_mvarId_4525_, lean_object* v___x_4526_, lean_object* v_failIfUnchanged_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_){
_start:
{
uint8_t v_failIfUnchanged_boxed_4533_; lean_object* v_res_4534_; 
v_failIfUnchanged_boxed_4533_ = lean_unbox(v_failIfUnchanged_4527_);
{
struct lean_results_1 _res = l_Lean_MVarId_letToHave___lam__0(v_mvarId_4525_, v___x_4526_, v_failIfUnchanged_boxed_4533_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_);
v_res_4534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4534_, 0, _res.v0);
}
lean_dec(v___y_4531_);
lean_dec_ref(v___y_4530_);
lean_dec(v___y_4529_);
lean_dec_ref(v___y_4528_);
return v_res_4534_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_letToHave(lean_object* v_mvarId_4538_, uint8_t v_failIfUnchanged_4539_, lean_object* v_a_4540_, lean_object* v_a_4541_, lean_object* v_a_4542_, lean_object* v_a_4543_){
_start:
{
lean_object* v___x_4545_; lean_object* v___x_4546_; lean_object* v___f_4547_; 
v___x_4545_ = ((lean_object*)(l_Lean_MVarId_letToHave___closed__1));
v___x_4546_ = lean_box(v_failIfUnchanged_4539_);
lean_inc(v_mvarId_4538_);
v___f_4547_ = lean_alloc_closure((void*)(l_Lean_MVarId_letToHave___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4547_, 0, v_mvarId_4538_);
lean_closure_set(v___f_4547_, 1, v___x_4545_);
lean_closure_set(v___f_4547_, 2, v___x_4546_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4538_, v___f_4547_, v_a_4540_, v_a_4541_, v_a_4542_, v_a_4543_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHave___boxed(lean_object* v_mvarId_4550_, lean_object* v_failIfUnchanged_4551_, lean_object* v_a_4552_, lean_object* v_a_4553_, lean_object* v_a_4554_, lean_object* v_a_4555_, lean_object* v_a_4556_){
_start:
{
uint8_t v_failIfUnchanged_boxed_4557_; lean_object* v_res_4558_; 
v_failIfUnchanged_boxed_4557_ = lean_unbox(v_failIfUnchanged_4551_);
{
struct lean_results_1 _res = l_Lean_MVarId_letToHave(v_mvarId_4550_, v_failIfUnchanged_boxed_4557_, v_a_4552_, v_a_4553_, v_a_4554_, v_a_4555_);
v_res_4558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4558_, 0, _res.v0);
}
lean_dec(v_a_4555_);
lean_dec_ref(v_a_4554_);
lean_dec(v_a_4553_);
lean_dec_ref(v_a_4552_);
return v_res_4558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_letToHaveLocalDecl___lam__0(lean_object* v_mvarId_4559_, lean_object* v___x_4560_, lean_object* v_fvarId_4561_, uint8_t v_failIfUnchanged_4562_, lean_object* v___y_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_, lean_object* v___y_4566_){
_start:
{
lean_object* v___y_4568_; uint8_t v___y_4569_; 
lean_inc(v___x_4560_);
lean_inc(v_mvarId_4559_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_4559_, v___x_4560_, v___y_4563_, v___y_4564_, v___y_4565_, v___y_4566_);
v___y_4568_ = _res.v0;
v___y_4569_ = _res.v1;
}
if (v___y_4569_ == 0)
{
lean_object* v___y_4570_; uint8_t v___y_4571_; 
lean_dec(v___y_4568_);
lean_inc(v_fvarId_4561_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_fvarId_4561_, v___y_4563_, v___y_4565_, v___y_4566_);
v___y_4570_ = _res.v0;
v___y_4571_ = _res.v1;
}
if (v___y_4571_ == 0)
{
lean_object* v___y_4572_; uint8_t v___y_4573_; 
lean_inc(v___y_4570_);
{
struct lean_results_1 _res = l_Lean_Meta_letToHave(v___y_4570_, v___y_4563_, v___y_4564_, v___y_4565_, v___y_4566_);
v___y_4572_ = _res.v0;
v___y_4573_ = _res.v1;
}
if (v___y_4573_ == 0)
{
if (v_failIfUnchanged_4562_ == 0)
{
lean_dec(v___y_4570_);
lean_dec(v___x_4560_);
return l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_4559_, v_fvarId_4561_, v___y_4572_, v___y_4563_, v___y_4564_, v___y_4565_, v___y_4566_);
}
else
{
uint8_t v___x_4576_; 
v___x_4576_ = lean_expr_eqv(v___y_4570_, v___y_4572_);
lean_dec(v___y_4570_);
if (v___x_4576_ == 0)
{
lean_dec(v___x_4560_);
return l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_4559_, v_fvarId_4561_, v___y_4572_, v___y_4563_, v___y_4564_, v___y_4565_, v___y_4566_);
}
else
{
lean_object* v___y_4579_; uint8_t v___y_4580_; 
lean_inc(v_mvarId_4559_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Lets_0__throwMadeNoProgress___redArg(v___x_4560_, v_mvarId_4559_, v___y_4563_, v___y_4564_, v___y_4565_, v___y_4566_);
v___y_4579_ = _res.v0;
v___y_4580_ = _res.v1;
}
if (v___y_4580_ == 0)
{
lean_dec(v___y_4579_);
return l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_4559_, v_fvarId_4561_, v___y_4572_, v___y_4563_, v___y_4564_, v___y_4565_, v___y_4566_);
}
else
{
uint8_t v_tag_4583_; 
lean_dec(v___y_4572_);
lean_dec(v_fvarId_4561_);
lean_dec(v_mvarId_4559_);
v_tag_4583_ = 1;
struct lean_results_1 _res = {v___y_4579_, v_tag_4583_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4584_; 
lean_dec(v___y_4570_);
lean_dec(v_fvarId_4561_);
lean_dec(v___x_4560_);
lean_dec(v_mvarId_4559_);
v_tag_4584_ = 1;
struct lean_results_1 _res = {v___y_4572_, v_tag_4584_};
return _res;
}
}
else
{
uint8_t v_tag_4585_; 
lean_dec(v_fvarId_4561_);
lean_dec(v___x_4560_);
lean_dec(v_mvarId_4559_);
v_tag_4585_ = 1;
struct lean_results_1 _res = {v___y_4570_, v_tag_4585_};
return _res;
}
}
else
{
uint8_t v_tag_4586_; 
lean_dec(v_fvarId_4561_);
lean_dec(v___x_4560_);
lean_dec(v_mvarId_4559_);
v_tag_4586_ = 1;
struct lean_results_1 _res = {v___y_4568_, v_tag_4586_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___lam__0___boxed(lean_object* v_mvarId_4587_, lean_object* v___x_4588_, lean_object* v_fvarId_4589_, lean_object* v_failIfUnchanged_4590_, lean_object* v___y_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_){
_start:
{
uint8_t v_failIfUnchanged_boxed_4596_; lean_object* v_res_4597_; 
v_failIfUnchanged_boxed_4596_ = lean_unbox(v_failIfUnchanged_4590_);
{
struct lean_results_1 _res = l_Lean_MVarId_letToHaveLocalDecl___lam__0(v_mvarId_4587_, v___x_4588_, v_fvarId_4589_, v_failIfUnchanged_boxed_4596_, v___y_4591_, v___y_4592_, v___y_4593_, v___y_4594_);
v_res_4597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4597_, 0, _res.v0);
}
lean_dec(v___y_4594_);
lean_dec_ref(v___y_4593_);
lean_dec(v___y_4592_);
lean_dec_ref(v___y_4591_);
return v_res_4597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_letToHaveLocalDecl(lean_object* v_mvarId_4598_, lean_object* v_fvarId_4599_, uint8_t v_failIfUnchanged_4600_, lean_object* v_a_4601_, lean_object* v_a_4602_, lean_object* v_a_4603_, lean_object* v_a_4604_){
_start:
{
lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___f_4608_; 
v___x_4606_ = ((lean_object*)(l_Lean_MVarId_letToHave___closed__1));
v___x_4607_ = lean_box(v_failIfUnchanged_4600_);
lean_inc(v_mvarId_4598_);
v___f_4608_ = lean_alloc_closure((void*)(l_Lean_MVarId_letToHaveLocalDecl___lam__0___boxed), 9, 4);
lean_closure_set(v___f_4608_, 0, v_mvarId_4598_);
lean_closure_set(v___f_4608_, 1, v___x_4606_);
lean_closure_set(v___f_4608_, 2, v_fvarId_4599_);
lean_closure_set(v___f_4608_, 3, v___x_4607_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_extractLets_spec__3___redArg(v_mvarId_4598_, v___f_4608_, v_a_4601_, v_a_4602_, v_a_4603_, v_a_4604_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_letToHaveLocalDecl___boxed(lean_object* v_mvarId_4611_, lean_object* v_fvarId_4612_, lean_object* v_failIfUnchanged_4613_, lean_object* v_a_4614_, lean_object* v_a_4615_, lean_object* v_a_4616_, lean_object* v_a_4617_, lean_object* v_a_4618_){
_start:
{
uint8_t v_failIfUnchanged_boxed_4619_; lean_object* v_res_4620_; 
v_failIfUnchanged_boxed_4619_ = lean_unbox(v_failIfUnchanged_4613_);
{
struct lean_results_1 _res = l_Lean_MVarId_letToHaveLocalDecl(v_mvarId_4611_, v_fvarId_4612_, v_failIfUnchanged_boxed_4619_, v_a_4614_, v_a_4615_, v_a_4616_, v_a_4617_);
v_res_4620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4620_, 0, _res.v0);
}
lean_dec(v_a_4617_);
lean_dec_ref(v_a_4616_);
lean_dec(v_a_4615_);
lean_dec_ref(v_a_4614_);
return v_res_4620_;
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
