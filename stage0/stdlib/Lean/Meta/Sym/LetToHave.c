// Lean compiler output
// Module: Lean.Meta.Sym.LetToHave
// Imports: public import Lean.Meta.Sym.SymM import Lean.Meta.Sym.InferType import Lean.Meta.Sym.ReplaceS import Lean.Meta.Sym.AlphaShareBuilder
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
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_looseBVarRange(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Builder_share1___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_seqRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_getFVar_x21(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLambda(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_LocalContext_mkLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getZetaDeltaFVarIds___redArg(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__0, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__1, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__2, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_map, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_pure, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_seqRight, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_bind, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "_private.Lean.Meta.Sym.ReplaceS.0.Lean.Meta.Sym.visit"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.Sym.ReplaceS"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Sym.AlphaShareBuilder"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Sym.Internal.liftBuilderM"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "`Sym.letToHave` failed, type error"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1;
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "\nis not definitionally equal to"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "`Sym.letToHave` failed, function expected"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_isClean(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_isClean___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.Sym.LetToHave"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "_private.Lean.Meta.Sym.LetToHave.0.Lean.Meta.Sym.LetToHave.inferTypeO"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Meta.Sym.LetToHave.0.Lean.Meta.Sym.LetToHave.checkFun"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Meta.Sym.LetToHave.0.Lean.Meta.Sym.LetToHave.checkApp"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "_private.Lean.Meta.Sym.LetToHave.0.Lean.Meta.Sym.LetToHave.visitCore"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_letToHave___lam__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_letToHave___lam__2___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_letToHave___lam__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_letToHave___lam__5___closed__0;
static lean_once_cell_t l_Lean_Meta_Sym_letToHave___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_letToHave___lam__5___closed__1;
static lean_once_cell_t l_Lean_Meta_Sym_letToHave___lam__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_letToHave___lam__5___closed__2;
static lean_once_cell_t l_Lean_Meta_Sym_letToHave___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_letToHave___lam__5___closed__3;
static lean_once_cell_t l_Lean_Meta_Sym_letToHave___lam__5___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_letToHave___lam__5___closed__4;
static lean_once_cell_t l_Lean_Meta_Sym_letToHave___lam__5___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_letToHave___lam__5___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave___lam__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_letToHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_letToHave___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_letToHave___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_letToHave___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_letToHave___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "`Sym.letToHave` internal error, input term has loose bound variables"};
static const lean_object* l_Lean_Meta_Sym_letToHave___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_letToHave___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_letToHave___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_letToHave___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(lean_object* v_a_1_, lean_object* v_visited_2_, lean_object* v_types_3_, lean_object* v_subst_4_, lean_object* v_a_x3f_5_){
_start:
{
lean_object* v___x_7_; lean_object* v_visitedClosed_8_; lean_object* v_hasDepLetCache_9_; lean_object* v_numConverted_10_; lean_object* v___x_12_; uint8_t v_isShared_13_; uint8_t v_isSharedCheck_20_; 
v___x_7_ = lean_st_ref_take(v_a_1_);
v_visitedClosed_8_ = lean_ctor_get(v___x_7_, 3);
v_hasDepLetCache_9_ = lean_ctor_get(v___x_7_, 4);
v_numConverted_10_ = lean_ctor_get(v___x_7_, 5);
v_isSharedCheck_20_ = !lean_is_exclusive(v___x_7_);
if (v_isSharedCheck_20_ == 0)
{
lean_object* v_unused_21_; lean_object* v_unused_22_; lean_object* v_unused_23_; 
v_unused_21_ = lean_ctor_get(v___x_7_, 2);
lean_dec(v_unused_21_);
v_unused_22_ = lean_ctor_get(v___x_7_, 1);
lean_dec(v_unused_22_);
v_unused_23_ = lean_ctor_get(v___x_7_, 0);
lean_dec(v_unused_23_);
v___x_12_ = v___x_7_;
v_isShared_13_ = v_isSharedCheck_20_;
goto v_resetjp_11_;
}
else
{
lean_inc(v_numConverted_10_);
lean_inc(v_hasDepLetCache_9_);
lean_inc(v_visitedClosed_8_);
lean_dec(v___x_7_);
v___x_12_ = lean_box(0);
v_isShared_13_ = v_isSharedCheck_20_;
goto v_resetjp_11_;
}
v_resetjp_11_:
{
lean_object* v___x_14_; lean_object* v___x_16_; 
v___x_14_ = lean_box(0);
if (v_isShared_13_ == 0)
{
lean_ctor_set(v___x_12_, 2, v_subst_4_);
lean_ctor_set(v___x_12_, 1, v_types_3_);
lean_ctor_set(v___x_12_, 0, v_visited_2_);
v___x_16_ = v___x_12_;
goto v_reusejp_15_;
}
else
{
lean_object* v_reuseFailAlloc_19_; 
v_reuseFailAlloc_19_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_19_, 0, v_visited_2_);
lean_ctor_set(v_reuseFailAlloc_19_, 1, v_types_3_);
lean_ctor_set(v_reuseFailAlloc_19_, 2, v_subst_4_);
lean_ctor_set(v_reuseFailAlloc_19_, 3, v_visitedClosed_8_);
lean_ctor_set(v_reuseFailAlloc_19_, 4, v_hasDepLetCache_9_);
lean_ctor_set(v_reuseFailAlloc_19_, 5, v_numConverted_10_);
v___x_16_ = v_reuseFailAlloc_19_;
goto v_reusejp_15_;
}
v_reusejp_15_:
{
lean_object* v___x_17_; uint8_t v_tag_18_; 
v___x_17_ = lean_st_ref_put(v_a_1_, v___x_16_);
v_tag_18_ = 0;
struct lean_results_1 _res = {v___x_14_, v_tag_18_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0___boxed(lean_object* v_a_24_, lean_object* v_visited_25_, lean_object* v_types_26_, lean_object* v_subst_27_, lean_object* v_a_x3f_28_, lean_object* v___y_29_){
_start:
{
lean_object* v_res_30_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(v_a_24_, v_visited_25_, v_types_26_, v_subst_27_, v_a_x3f_28_);
v_res_30_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_30_, 0, _res.v0);
}
lean_dec(v_a_x3f_28_);
lean_dec(v_a_24_);
return v_res_30_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__0(void){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_31_ = lean_box(0);
v___x_32_ = lean_unsigned_to_nat(16u);
v___x_33_ = lean_mk_array(v___x_32_, v___x_31_);
return v___x_33_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__0, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__0_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__0);
v___x_35_ = lean_unsigned_to_nat(0u);
v___x_36_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
lean_ctor_set(v___x_36_, 1, v___x_34_);
return v___x_36_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg(lean_object* v_x_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_){
_start:
{
lean_object* v___x_47_; lean_object* v_visited_48_; lean_object* v_types_49_; lean_object* v_subst_50_; lean_object* v_visitedClosed_51_; lean_object* v_hasDepLetCache_52_; lean_object* v_numConverted_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_79_; 
v___x_47_ = lean_st_ref_take(v_a_39_);
v_visited_48_ = lean_ctor_get(v___x_47_, 0);
v_types_49_ = lean_ctor_get(v___x_47_, 1);
v_subst_50_ = lean_ctor_get(v___x_47_, 2);
v_visitedClosed_51_ = lean_ctor_get(v___x_47_, 3);
v_hasDepLetCache_52_ = lean_ctor_get(v___x_47_, 4);
v_numConverted_53_ = lean_ctor_get(v___x_47_, 5);
v_isSharedCheck_79_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_79_ == 0)
{
v___x_55_ = v___x_47_;
v_isShared_56_ = v_isSharedCheck_79_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_numConverted_53_);
lean_inc(v_hasDepLetCache_52_);
lean_inc(v_visitedClosed_51_);
lean_inc(v_subst_50_);
lean_inc(v_types_49_);
lean_inc(v_visited_48_);
lean_dec(v___x_47_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_79_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v___x_57_; lean_object* v___x_59_; 
v___x_57_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1);
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 2, v___x_57_);
lean_ctor_set(v___x_55_, 1, v___x_57_);
lean_ctor_set(v___x_55_, 0, v___x_57_);
v___x_59_ = v___x_55_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v___x_57_);
lean_ctor_set(v_reuseFailAlloc_78_, 1, v___x_57_);
lean_ctor_set(v_reuseFailAlloc_78_, 2, v___x_57_);
lean_ctor_set(v_reuseFailAlloc_78_, 3, v_visitedClosed_51_);
lean_ctor_set(v_reuseFailAlloc_78_, 4, v_hasDepLetCache_52_);
lean_ctor_set(v_reuseFailAlloc_78_, 5, v_numConverted_53_);
v___x_59_ = v_reuseFailAlloc_78_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
lean_object* v___x_60_; lean_object* v_r_61_; 
v___x_60_ = lean_st_ref_put(v_a_39_, v___x_59_);
lean_inc(v_a_45_);
lean_inc_ref(v_a_44_);
lean_inc(v_a_43_);
lean_inc_ref(v_a_42_);
lean_inc(v_a_41_);
lean_inc_ref(v_a_40_);
lean_inc(v_a_39_);
lean_inc_ref(v_a_38_);
v_r_61_ = lean_apply_9(v_x_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, lean_box(0));
if (lean_ptr_tag(v_r_61_) == 0)
{
lean_object* v_a_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_72_; 
v_a_62_ = lean_ctor_get(v_r_61_, 0);
v_isSharedCheck_72_ = !lean_is_exclusive(v_r_61_);
if (v_isSharedCheck_72_ == 0)
{
v___x_64_ = v_r_61_;
v_isShared_65_ = v_isSharedCheck_72_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_a_62_);
lean_dec(v_r_61_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_72_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v___x_67_; 
lean_inc(v_a_62_);
if (v_isShared_65_ == 0)
{
lean_ctor_set_tag(v___x_64_, 1);
v___x_67_ = v___x_64_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_71_; 
v_reuseFailAlloc_71_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_71_, 0, v_a_62_);
v___x_67_ = v_reuseFailAlloc_71_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
lean_object* v___y_68_; uint8_t v___y_69_; uint8_t v_tag_70_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(v_a_39_, v_visited_48_, v_types_49_, v_subst_50_, v___x_67_);
v___y_68_ = _res.v0;
v___y_69_ = _res.v1;
}
lean_dec_ref(v___x_67_);
lean_dec(v___y_68_);
v_tag_70_ = 0;
struct lean_results_1 _res = {v_a_62_, v_tag_70_};
return _res;
}
}
}
else
{
lean_object* v_a_73_; lean_object* v___x_74_; lean_object* v___y_75_; uint8_t v___y_76_; uint8_t v_tag_77_; 
v_a_73_ = lean_ctor_get(v_r_61_, 0);
lean_inc(v_a_73_);
lean_dec_ref_known(v_r_61_, 1);
v___x_74_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(v_a_39_, v_visited_48_, v_types_49_, v_subst_50_, v___x_74_);
v___y_75_ = _res.v0;
v___y_76_ = _res.v1;
}
lean_dec(v___y_75_);
v_tag_77_ = 1;
struct lean_results_1 _res = {v_a_73_, v_tag_77_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___boxed(lean_object* v_x_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg(v_x_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
lean_dec(v_a_82_);
lean_dec_ref(v_a_81_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope(lean_object* v_00_u03b1_91_, lean_object* v_x_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_){
_start:
{
lean_object* v___x_102_; lean_object* v_visited_103_; lean_object* v_types_104_; lean_object* v_subst_105_; lean_object* v_visitedClosed_106_; lean_object* v_hasDepLetCache_107_; lean_object* v_numConverted_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_134_; 
v___x_102_ = lean_st_ref_take(v_a_94_);
v_visited_103_ = lean_ctor_get(v___x_102_, 0);
v_types_104_ = lean_ctor_get(v___x_102_, 1);
v_subst_105_ = lean_ctor_get(v___x_102_, 2);
v_visitedClosed_106_ = lean_ctor_get(v___x_102_, 3);
v_hasDepLetCache_107_ = lean_ctor_get(v___x_102_, 4);
v_numConverted_108_ = lean_ctor_get(v___x_102_, 5);
v_isSharedCheck_134_ = !lean_is_exclusive(v___x_102_);
if (v_isSharedCheck_134_ == 0)
{
v___x_110_ = v___x_102_;
v_isShared_111_ = v_isSharedCheck_134_;
goto v_resetjp_109_;
}
else
{
lean_inc(v_numConverted_108_);
lean_inc(v_hasDepLetCache_107_);
lean_inc(v_visitedClosed_106_);
lean_inc(v_subst_105_);
lean_inc(v_types_104_);
lean_inc(v_visited_103_);
lean_dec(v___x_102_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_134_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_112_; lean_object* v___x_114_; 
v___x_112_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1);
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 2, v___x_112_);
lean_ctor_set(v___x_110_, 1, v___x_112_);
lean_ctor_set(v___x_110_, 0, v___x_112_);
v___x_114_ = v___x_110_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_133_, 2, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_133_, 3, v_visitedClosed_106_);
lean_ctor_set(v_reuseFailAlloc_133_, 4, v_hasDepLetCache_107_);
lean_ctor_set(v_reuseFailAlloc_133_, 5, v_numConverted_108_);
v___x_114_ = v_reuseFailAlloc_133_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
lean_object* v___x_115_; lean_object* v_r_116_; 
v___x_115_ = lean_st_ref_put(v_a_94_, v___x_114_);
lean_inc(v_a_100_);
lean_inc_ref(v_a_99_);
lean_inc(v_a_98_);
lean_inc_ref(v_a_97_);
lean_inc(v_a_96_);
lean_inc_ref(v_a_95_);
lean_inc(v_a_94_);
lean_inc_ref(v_a_93_);
v_r_116_ = lean_apply_9(v_x_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, lean_box(0));
if (lean_ptr_tag(v_r_116_) == 0)
{
lean_object* v_a_117_; lean_object* v___x_119_; uint8_t v_isShared_120_; uint8_t v_isSharedCheck_127_; 
v_a_117_ = lean_ctor_get(v_r_116_, 0);
v_isSharedCheck_127_ = !lean_is_exclusive(v_r_116_);
if (v_isSharedCheck_127_ == 0)
{
v___x_119_ = v_r_116_;
v_isShared_120_ = v_isSharedCheck_127_;
goto v_resetjp_118_;
}
else
{
lean_inc(v_a_117_);
lean_dec(v_r_116_);
v___x_119_ = lean_box(0);
v_isShared_120_ = v_isSharedCheck_127_;
goto v_resetjp_118_;
}
v_resetjp_118_:
{
lean_object* v___x_122_; 
lean_inc(v_a_117_);
if (v_isShared_120_ == 0)
{
lean_ctor_set_tag(v___x_119_, 1);
v___x_122_ = v___x_119_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v_a_117_);
v___x_122_ = v_reuseFailAlloc_126_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
lean_object* v___y_123_; uint8_t v___y_124_; uint8_t v_tag_125_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(v_a_94_, v_visited_103_, v_types_104_, v_subst_105_, v___x_122_);
v___y_123_ = _res.v0;
v___y_124_ = _res.v1;
}
lean_dec_ref(v___x_122_);
lean_dec(v___y_123_);
v_tag_125_ = 0;
struct lean_results_1 _res = {v_a_117_, v_tag_125_};
return _res;
}
}
}
else
{
lean_object* v_a_128_; lean_object* v___x_129_; lean_object* v___y_130_; uint8_t v___y_131_; uint8_t v_tag_132_; 
v_a_128_ = lean_ctor_get(v_r_116_, 0);
lean_inc(v_a_128_);
lean_dec_ref_known(v_r_116_, 1);
v___x_129_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(v_a_94_, v_visited_103_, v_types_104_, v_subst_105_, v___x_129_);
v___y_130_ = _res.v0;
v___y_131_ = _res.v1;
}
lean_dec(v___y_130_);
v_tag_132_ = 1;
struct lean_results_1 _res = {v_a_128_, v_tag_132_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___boxed(lean_object* v_00_u03b1_135_, lean_object* v_x_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope(v_00_u03b1_135_, v_x_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v_a_144_);
lean_dec_ref(v_a_143_);
lean_dec(v_a_142_);
lean_dec_ref(v_a_141_);
lean_dec(v_a_140_);
lean_dec_ref(v_a_139_);
lean_dec(v_a_138_);
lean_dec_ref(v_a_137_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_147_, lean_object* v_x_148_){
_start:
{
if (!lean_is_scalar(v_x_148_))
{
lean_object* v_key_149_; lean_object* v_value_150_; lean_object* v_tail_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_177_; 
v_key_149_ = lean_ctor_get(v_x_148_, 0);
v_value_150_ = lean_ctor_get(v_x_148_, 1);
v_tail_151_ = lean_ctor_get(v_x_148_, 2);
v_isSharedCheck_177_ = !lean_is_exclusive(v_x_148_);
if (v_isSharedCheck_177_ == 0)
{
v___x_153_ = v_x_148_;
v_isShared_154_ = v_isSharedCheck_177_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_tail_151_);
lean_inc(v_value_150_);
lean_inc(v_key_149_);
lean_dec(v_x_148_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_177_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v___x_155_; size_t v___x_156_; size_t v___x_157_; size_t v___x_158_; uint64_t v___x_159_; uint64_t v___x_160_; uint64_t v___x_161_; uint64_t v_fold_162_; uint64_t v___x_163_; uint64_t v___x_164_; uint64_t v___x_165_; size_t v___x_166_; size_t v___x_167_; size_t v___x_168_; size_t v___x_169_; size_t v___x_170_; lean_object* v___x_171_; lean_object* v___x_173_; 
v___x_155_ = lean_array_get_size(v_x_147_);
v___x_156_ = lean_ptr_addr(v_key_149_);
v___x_157_ = ((size_t)3ULL);
v___x_158_ = lean_usize_shift_right(v___x_156_, v___x_157_);
v___x_159_ = lean_usize_to_uint64(v___x_158_);
v___x_160_ = 32ULL;
v___x_161_ = lean_uint64_shift_right(v___x_159_, v___x_160_);
v_fold_162_ = lean_uint64_xor(v___x_159_, v___x_161_);
v___x_163_ = 16ULL;
v___x_164_ = lean_uint64_shift_right(v_fold_162_, v___x_163_);
v___x_165_ = lean_uint64_xor(v_fold_162_, v___x_164_);
v___x_166_ = lean_uint64_to_usize(v___x_165_);
v___x_167_ = lean_usize_of_nat(v___x_155_);
v___x_168_ = ((size_t)1ULL);
v___x_169_ = lean_usize_sub(v___x_167_, v___x_168_);
v___x_170_ = lean_usize_land(v___x_166_, v___x_169_);
v___x_171_ = lean_array_uget_borrowed(v_x_147_, v___x_170_);
lean_inc(v___x_171_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 2, v___x_171_);
v___x_173_ = v___x_153_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v_key_149_);
lean_ctor_set(v_reuseFailAlloc_176_, 1, v_value_150_);
lean_ctor_set(v_reuseFailAlloc_176_, 2, v___x_171_);
v___x_173_ = v_reuseFailAlloc_176_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
lean_object* v___x_174_; 
v___x_174_ = lean_array_uset(v_x_147_, v___x_170_, v___x_173_);
v_x_147_ = v___x_174_;
v_x_148_ = v_tail_151_;
goto _start;
}
}
}
else
{
return v_x_147_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4___redArg(lean_object* v_i_178_, lean_object* v_source_179_, lean_object* v_target_180_){
_start:
{
lean_object* v___x_181_; uint8_t v___x_182_; 
v___x_181_ = lean_array_get_size(v_source_179_);
v___x_182_ = lean_nat_dec_lt(v_i_178_, v___x_181_);
if (v___x_182_ == 0)
{
lean_dec_ref(v_source_179_);
lean_dec(v_i_178_);
return v_target_180_;
}
else
{
lean_object* v_xs_183_; lean_object* v_es_184_; lean_object* v___x_185_; lean_object* v_source_186_; lean_object* v_target_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v_xs_183_ = lean_ensure_exclusive_array(v_source_179_);
v_es_184_ = lean_array_fget_borrowed(v_xs_183_, v_i_178_);
v___x_185_ = lean_box(0);
v_source_186_ = lean_array_fset_exclusive_no_dec(v_xs_183_, v_i_178_, v___x_185_);
v_target_187_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4_spec__5___redArg(v_target_180_, v_es_184_);
v___x_188_ = lean_unsigned_to_nat(1u);
v___x_189_ = lean_nat_add(v_i_178_, v___x_188_);
lean_dec(v_i_178_);
v_i_178_ = v___x_189_;
v_source_179_ = v_source_186_;
v_target_180_ = v_target_187_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3___redArg(lean_object* v_data_191_){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v_nbuckets_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_192_ = lean_array_get_size(v_data_191_);
v___x_193_ = lean_unsigned_to_nat(2u);
v_nbuckets_194_ = lean_nat_mul(v___x_192_, v___x_193_);
v___x_195_ = lean_unsigned_to_nat(0u);
v___x_196_ = lean_box(0);
v___x_197_ = lean_mk_array(v_nbuckets_194_, v___x_196_);
v___x_198_ = lean_array_propagate_mark(v_data_191_, v___x_197_);
v___x_199_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4___redArg(v___x_195_, v_data_191_, v___x_198_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4___redArg(lean_object* v_a_200_, lean_object* v_b_201_, lean_object* v_x_202_){
_start:
{
if (!lean_is_scalar(v_x_202_))
{
lean_object* v_key_203_; lean_object* v_value_204_; lean_object* v_tail_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_219_; 
v_key_203_ = lean_ctor_get(v_x_202_, 0);
v_value_204_ = lean_ctor_get(v_x_202_, 1);
v_tail_205_ = lean_ctor_get(v_x_202_, 2);
v_isSharedCheck_219_ = !lean_is_exclusive(v_x_202_);
if (v_isSharedCheck_219_ == 0)
{
v___x_207_ = v_x_202_;
v_isShared_208_ = v_isSharedCheck_219_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_tail_205_);
lean_inc(v_value_204_);
lean_inc(v_key_203_);
lean_dec(v_x_202_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_219_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
size_t v___x_209_; size_t v___x_210_; uint8_t v___x_211_; 
v___x_209_ = lean_ptr_addr(v_key_203_);
v___x_210_ = lean_ptr_addr(v_a_200_);
v___x_211_ = lean_usize_dec_eq(v___x_209_, v___x_210_);
if (v___x_211_ == 0)
{
lean_object* v___x_212_; lean_object* v___x_214_; 
v___x_212_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4___redArg(v_a_200_, v_b_201_, v_tail_205_);
if (v_isShared_208_ == 0)
{
lean_ctor_set(v___x_207_, 2, v___x_212_);
v___x_214_ = v___x_207_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v_key_203_);
lean_ctor_set(v_reuseFailAlloc_215_, 1, v_value_204_);
lean_ctor_set(v_reuseFailAlloc_215_, 2, v___x_212_);
v___x_214_ = v_reuseFailAlloc_215_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
return v___x_214_;
}
}
else
{
lean_object* v___x_217_; 
lean_dec(v_value_204_);
lean_dec(v_key_203_);
if (v_isShared_208_ == 0)
{
lean_ctor_set(v___x_207_, 1, v_b_201_);
lean_ctor_set(v___x_207_, 0, v_a_200_);
v___x_217_ = v___x_207_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v_a_200_);
lean_ctor_set(v_reuseFailAlloc_218_, 1, v_b_201_);
lean_ctor_set(v_reuseFailAlloc_218_, 2, v_tail_205_);
v___x_217_ = v_reuseFailAlloc_218_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
return v___x_217_;
}
}
}
}
else
{
lean_dec(v_b_201_);
lean_dec_ref(v_a_200_);
return v_x_202_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg(lean_object* v_a_220_, lean_object* v_x_221_){
_start:
{
if (!lean_is_scalar(v_x_221_))
{
lean_object* v_key_223_; lean_object* v_tail_224_; size_t v___x_225_; size_t v___x_226_; uint8_t v___x_227_; 
v_key_223_ = lean_ctor_get(v_x_221_, 0);
v_tail_224_ = lean_ctor_get(v_x_221_, 2);
v___x_225_ = lean_ptr_addr(v_key_223_);
v___x_226_ = lean_ptr_addr(v_a_220_);
v___x_227_ = lean_usize_dec_eq(v___x_225_, v___x_226_);
if (v___x_227_ == 0)
{
v_x_221_ = v_tail_224_;
goto _start;
}
else
{
return v___x_227_;
}
}
else
{
uint8_t v___x_222_; 
v___x_222_ = 0;
return v___x_222_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg___boxed(lean_object* v_a_229_, lean_object* v_x_230_){
_start:
{
uint8_t v_res_231_; lean_object* v_r_232_; 
v_res_231_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg(v_a_229_, v_x_230_);
lean_dec(v_x_230_);
lean_dec_ref(v_a_229_);
v_r_232_ = lean_box(v_res_231_);
return v_r_232_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(lean_object* v_m_233_, lean_object* v_a_234_, lean_object* v_b_235_){
_start:
{
lean_object* v_size_236_; lean_object* v_buckets_237_; lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_283_; 
v_size_236_ = lean_ctor_get(v_m_233_, 0);
v_buckets_237_ = lean_ctor_get(v_m_233_, 1);
v_isSharedCheck_283_ = !lean_is_exclusive(v_m_233_);
if (v_isSharedCheck_283_ == 0)
{
v___x_239_ = v_m_233_;
v_isShared_240_ = v_isSharedCheck_283_;
goto v_resetjp_238_;
}
else
{
lean_inc(v_buckets_237_);
lean_inc(v_size_236_);
lean_dec(v_m_233_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_283_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
lean_object* v___x_241_; size_t v___x_242_; size_t v___x_243_; size_t v___x_244_; uint64_t v___x_245_; uint64_t v___x_246_; uint64_t v___x_247_; uint64_t v_fold_248_; uint64_t v___x_249_; uint64_t v___x_250_; uint64_t v___x_251_; size_t v___x_252_; size_t v___x_253_; size_t v___x_254_; size_t v___x_255_; size_t v___x_256_; lean_object* v_bkt_257_; uint8_t v___x_258_; 
v___x_241_ = lean_array_get_size(v_buckets_237_);
v___x_242_ = lean_ptr_addr(v_a_234_);
v___x_243_ = ((size_t)3ULL);
v___x_244_ = lean_usize_shift_right(v___x_242_, v___x_243_);
v___x_245_ = lean_usize_to_uint64(v___x_244_);
v___x_246_ = 32ULL;
v___x_247_ = lean_uint64_shift_right(v___x_245_, v___x_246_);
v_fold_248_ = lean_uint64_xor(v___x_245_, v___x_247_);
v___x_249_ = 16ULL;
v___x_250_ = lean_uint64_shift_right(v_fold_248_, v___x_249_);
v___x_251_ = lean_uint64_xor(v_fold_248_, v___x_250_);
v___x_252_ = lean_uint64_to_usize(v___x_251_);
v___x_253_ = lean_usize_of_nat(v___x_241_);
v___x_254_ = ((size_t)1ULL);
v___x_255_ = lean_usize_sub(v___x_253_, v___x_254_);
v___x_256_ = lean_usize_land(v___x_252_, v___x_255_);
v_bkt_257_ = lean_array_uget_borrowed(v_buckets_237_, v___x_256_);
v___x_258_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg(v_a_234_, v_bkt_257_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; lean_object* v_size_x27_260_; lean_object* v___x_261_; lean_object* v_buckets_x27_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_259_ = lean_unsigned_to_nat(1u);
v_size_x27_260_ = lean_nat_add(v_size_236_, v___x_259_);
lean_dec(v_size_236_);
lean_inc(v_bkt_257_);
v___x_261_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_261_, 0, v_a_234_);
lean_ctor_set(v___x_261_, 1, v_b_235_);
lean_ctor_set(v___x_261_, 2, v_bkt_257_);
v_buckets_x27_262_ = lean_array_uset(v_buckets_237_, v___x_256_, v___x_261_);
v___x_263_ = lean_unsigned_to_nat(4u);
v___x_264_ = lean_nat_mul(v_size_x27_260_, v___x_263_);
v___x_265_ = lean_unsigned_to_nat(3u);
v___x_266_ = lean_nat_div(v___x_264_, v___x_265_);
lean_dec(v___x_264_);
v___x_267_ = lean_array_get_size(v_buckets_x27_262_);
v___x_268_ = lean_nat_dec_le(v___x_266_, v___x_267_);
lean_dec(v___x_266_);
if (v___x_268_ == 0)
{
lean_object* v_val_269_; lean_object* v___x_271_; 
v_val_269_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3___redArg(v_buckets_x27_262_);
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 1, v_val_269_);
lean_ctor_set(v___x_239_, 0, v_size_x27_260_);
v___x_271_ = v___x_239_;
goto v_reusejp_270_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v_size_x27_260_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_val_269_);
v___x_271_ = v_reuseFailAlloc_272_;
goto v_reusejp_270_;
}
v_reusejp_270_:
{
return v___x_271_;
}
}
else
{
lean_object* v___x_274_; 
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 1, v_buckets_x27_262_);
lean_ctor_set(v___x_239_, 0, v_size_x27_260_);
v___x_274_ = v___x_239_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_275_; 
v_reuseFailAlloc_275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_275_, 0, v_size_x27_260_);
lean_ctor_set(v_reuseFailAlloc_275_, 1, v_buckets_x27_262_);
v___x_274_ = v_reuseFailAlloc_275_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
return v___x_274_;
}
}
}
else
{
lean_object* v___x_276_; lean_object* v_buckets_x27_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_281_; 
lean_inc(v_bkt_257_);
v___x_276_ = lean_box(0);
v_buckets_x27_277_ = lean_array_uset(v_buckets_237_, v___x_256_, v___x_276_);
v___x_278_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4___redArg(v_a_234_, v_b_235_, v_bkt_257_);
v___x_279_ = lean_array_uset(v_buckets_x27_277_, v___x_256_, v___x_278_);
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 1, v___x_279_);
v___x_281_ = v___x_239_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v_size_236_);
lean_ctor_set(v_reuseFailAlloc_282_, 1, v___x_279_);
v___x_281_ = v_reuseFailAlloc_282_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
return v___x_281_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg(lean_object* v_a_284_, lean_object* v_x_285_){
_start:
{
if (!lean_is_scalar(v_x_285_))
{
lean_object* v_key_287_; lean_object* v_value_288_; lean_object* v_tail_289_; size_t v___x_290_; size_t v___x_291_; uint8_t v___x_292_; 
v_key_287_ = lean_ctor_get(v_x_285_, 0);
v_value_288_ = lean_ctor_get(v_x_285_, 1);
v_tail_289_ = lean_ctor_get(v_x_285_, 2);
v___x_290_ = lean_ptr_addr(v_key_287_);
v___x_291_ = lean_ptr_addr(v_a_284_);
v___x_292_ = lean_usize_dec_eq(v___x_290_, v___x_291_);
if (v___x_292_ == 0)
{
v_x_285_ = v_tail_289_;
goto _start;
}
else
{
lean_object* v___x_294_; 
lean_inc(v_value_288_);
v___x_294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_294_, 0, v_value_288_);
return v___x_294_;
}
}
else
{
lean_object* v___x_286_; 
v___x_286_ = lean_box(0);
return v___x_286_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg___boxed(lean_object* v_a_295_, lean_object* v_x_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg(v_a_295_, v_x_296_);
lean_dec(v_x_296_);
lean_dec_ref(v_a_295_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(lean_object* v_m_298_, lean_object* v_a_299_){
_start:
{
lean_object* v_buckets_300_; lean_object* v___x_301_; size_t v___x_302_; size_t v___x_303_; size_t v___x_304_; uint64_t v___x_305_; uint64_t v___x_306_; uint64_t v___x_307_; uint64_t v_fold_308_; uint64_t v___x_309_; uint64_t v___x_310_; uint64_t v___x_311_; size_t v___x_312_; size_t v___x_313_; size_t v___x_314_; size_t v___x_315_; size_t v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v_buckets_300_ = lean_ctor_get(v_m_298_, 1);
v___x_301_ = lean_array_get_size(v_buckets_300_);
v___x_302_ = lean_ptr_addr(v_a_299_);
v___x_303_ = ((size_t)3ULL);
v___x_304_ = lean_usize_shift_right(v___x_302_, v___x_303_);
v___x_305_ = lean_usize_to_uint64(v___x_304_);
v___x_306_ = 32ULL;
v___x_307_ = lean_uint64_shift_right(v___x_305_, v___x_306_);
v_fold_308_ = lean_uint64_xor(v___x_305_, v___x_307_);
v___x_309_ = 16ULL;
v___x_310_ = lean_uint64_shift_right(v_fold_308_, v___x_309_);
v___x_311_ = lean_uint64_xor(v_fold_308_, v___x_310_);
v___x_312_ = lean_uint64_to_usize(v___x_311_);
v___x_313_ = lean_usize_of_nat(v___x_301_);
v___x_314_ = ((size_t)1ULL);
v___x_315_ = lean_usize_sub(v___x_313_, v___x_314_);
v___x_316_ = lean_usize_land(v___x_312_, v___x_315_);
v___x_317_ = lean_array_uget_borrowed(v_buckets_300_, v___x_316_);
v___x_318_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg(v_a_299_, v___x_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg___boxed(lean_object* v_m_319_, lean_object* v_a_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_m_319_, v_a_320_);
lean_dec_ref(v_a_320_);
lean_dec_ref(v_m_319_);
return v_res_321_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(lean_object* v_e_322_, lean_object* v_k_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
lean_object* v___x_333_; lean_object* v_hasDepLetCache_334_; lean_object* v___x_335_; 
v___x_333_ = lean_st_ref_get(v_a_325_);
v_hasDepLetCache_334_ = lean_ctor_get(v___x_333_, 4);
lean_inc_ref(v_hasDepLetCache_334_);
lean_dec(v___x_333_);
v___x_335_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_hasDepLetCache_334_, v_e_322_);
lean_dec_ref(v_hasDepLetCache_334_);
if (lean_obj_tag(v___x_335_) == 1)
{
lean_object* v_val_336_; uint8_t v_tag_337_; 
lean_dec_ref(v_k_323_);
lean_dec_ref(v_e_322_);
v_val_336_ = lean_ctor_get(v___x_335_, 0);
lean_inc(v_val_336_);
lean_dec_ref_known(v___x_335_, 1);
v_tag_337_ = 0;
struct lean_results_1 _res = {v_val_336_, v_tag_337_};
return _res;
}
else
{
lean_object* v___x_338_; 
lean_dec(v___x_335_);
lean_inc(v_a_331_);
lean_inc_ref(v_a_330_);
lean_inc(v_a_329_);
lean_inc_ref(v_a_328_);
lean_inc(v_a_327_);
lean_inc_ref(v_a_326_);
lean_inc(v_a_325_);
lean_inc_ref(v_a_324_);
v___x_338_ = lean_apply_9(v_k_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, lean_box(0));
if (lean_ptr_tag(v___x_338_) == 0)
{
lean_object* v_a_339_; lean_object* v___x_340_; lean_object* v_visited_341_; lean_object* v_types_342_; lean_object* v_subst_343_; lean_object* v_visitedClosed_344_; lean_object* v_hasDepLetCache_345_; lean_object* v_numConverted_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_356_; 
v_a_339_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_a_339_);
lean_dec_ref_known(v___x_338_, 1);
v___x_340_ = lean_st_ref_take(v_a_325_);
v_visited_341_ = lean_ctor_get(v___x_340_, 0);
v_types_342_ = lean_ctor_get(v___x_340_, 1);
v_subst_343_ = lean_ctor_get(v___x_340_, 2);
v_visitedClosed_344_ = lean_ctor_get(v___x_340_, 3);
v_hasDepLetCache_345_ = lean_ctor_get(v___x_340_, 4);
v_numConverted_346_ = lean_ctor_get(v___x_340_, 5);
v_isSharedCheck_356_ = !lean_is_exclusive(v___x_340_);
if (v_isSharedCheck_356_ == 0)
{
v___x_348_ = v___x_340_;
v_isShared_349_ = v_isSharedCheck_356_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_numConverted_346_);
lean_inc(v_hasDepLetCache_345_);
lean_inc(v_visitedClosed_344_);
lean_inc(v_subst_343_);
lean_inc(v_types_342_);
lean_inc(v_visited_341_);
lean_dec(v___x_340_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_356_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_350_; lean_object* v___x_352_; 
lean_inc(v_a_339_);
v___x_350_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_hasDepLetCache_345_, v_e_322_, v_a_339_);
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 4, v___x_350_);
v___x_352_ = v___x_348_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_visited_341_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v_types_342_);
lean_ctor_set(v_reuseFailAlloc_355_, 2, v_subst_343_);
lean_ctor_set(v_reuseFailAlloc_355_, 3, v_visitedClosed_344_);
lean_ctor_set(v_reuseFailAlloc_355_, 4, v___x_350_);
lean_ctor_set(v_reuseFailAlloc_355_, 5, v_numConverted_346_);
v___x_352_ = v_reuseFailAlloc_355_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
lean_object* v___x_353_; uint8_t v_tag_354_; 
v___x_353_ = lean_st_ref_put(v_a_325_, v___x_352_);
v_tag_354_ = 0;
struct lean_results_1 _res = {v_a_339_, v_tag_354_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_322_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_338_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_338_);
lean_dec_ref(v___x_338_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached___boxed(lean_object* v_e_357_, lean_object* v_k_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_){
_start:
{
lean_object* v_res_368_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_357_, v_k_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
v_res_368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_368_, 0, _res.v0);
}
lean_dec(v_a_366_);
lean_dec_ref(v_a_365_);
lean_dec(v_a_364_);
lean_dec_ref(v_a_363_);
lean_dec(v_a_362_);
lean_dec_ref(v_a_361_);
lean_dec(v_a_360_);
lean_dec_ref(v_a_359_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0(lean_object* v_00_u03b2_369_, lean_object* v_m_370_, lean_object* v_a_371_){
_start:
{
lean_object* v___x_372_; 
v___x_372_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_m_370_, v_a_371_);
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___boxed(lean_object* v_00_u03b2_373_, lean_object* v_m_374_, lean_object* v_a_375_){
_start:
{
lean_object* v_res_376_; 
v_res_376_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0(v_00_u03b2_373_, v_m_374_, v_a_375_);
lean_dec_ref(v_a_375_);
lean_dec_ref(v_m_374_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1(lean_object* v_00_u03b2_377_, lean_object* v_m_378_, lean_object* v_a_379_, lean_object* v_b_380_){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_m_378_, v_a_379_, v_b_380_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0(lean_object* v_00_u03b2_382_, lean_object* v_a_383_, lean_object* v_x_384_){
_start:
{
lean_object* v___x_385_; 
v___x_385_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg(v_a_383_, v_x_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___boxed(lean_object* v_00_u03b2_386_, lean_object* v_a_387_, lean_object* v_x_388_){
_start:
{
lean_object* v_res_389_; 
v_res_389_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0(v_00_u03b2_386_, v_a_387_, v_x_388_);
lean_dec(v_x_388_);
lean_dec_ref(v_a_387_);
return v_res_389_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2(lean_object* v_00_u03b2_390_, lean_object* v_a_391_, lean_object* v_x_392_){
_start:
{
uint8_t v___x_393_; 
v___x_393_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg(v_a_391_, v_x_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___boxed(lean_object* v_00_u03b2_394_, lean_object* v_a_395_, lean_object* v_x_396_){
_start:
{
uint8_t v_res_397_; lean_object* v_r_398_; 
v_res_397_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2(v_00_u03b2_394_, v_a_395_, v_x_396_);
lean_dec(v_x_396_);
lean_dec_ref(v_a_395_);
v_r_398_ = lean_box(v_res_397_);
return v_r_398_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3(lean_object* v_00_u03b2_399_, lean_object* v_data_400_){
_start:
{
lean_object* v___x_401_; 
v___x_401_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3___redArg(v_data_400_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4(lean_object* v_00_u03b2_402_, lean_object* v_a_403_, lean_object* v_b_404_, lean_object* v_x_405_){
_start:
{
lean_object* v___x_406_; 
v___x_406_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4___redArg(v_a_403_, v_b_404_, v_x_405_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_407_, lean_object* v_i_408_, lean_object* v_source_409_, lean_object* v_target_410_){
_start:
{
lean_object* v___x_411_; 
v___x_411_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4___redArg(v_i_408_, v_source_409_, v_target_410_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_412_, lean_object* v_x_413_, lean_object* v_x_414_){
_start:
{
lean_object* v___x_415_; 
v___x_415_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4_spec__5___redArg(v_x_413_, v_x_414_);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__0___boxed(lean_object* v_t_416_, lean_object* v_b_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_){
_start:
{
lean_object* v_res_427_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__0(v_t_416_, v_b_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_);
v_res_427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_427_, 0, _res.v0);
}
lean_dec(v___y_425_);
lean_dec_ref(v___y_424_);
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
return v_res_427_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1(lean_object* v_type_428_, lean_object* v_value_429_, lean_object* v_body_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
lean_object* v___y_440_; uint8_t v___y_441_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_type_428_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
uint8_t v___x_442_; 
v___x_442_ = lean_unbox(v___y_440_);
if (v___x_442_ == 0)
{
lean_object* v___y_443_; uint8_t v___y_444_; 
lean_dec(v___y_440_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_value_429_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
v___y_443_ = _res.v0;
v___y_444_ = _res.v1;
}
if (v___y_444_ == 0)
{
uint8_t v___x_445_; 
v___x_445_ = lean_unbox(v___y_443_);
if (v___x_445_ == 0)
{
lean_dec(v___y_443_);
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_body_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
}
else
{
lean_dec_ref(v_body_430_);
struct lean_results_1 _res = {v___y_443_, v___y_444_};
return _res;
}
}
else
{
lean_dec_ref(v_body_430_);
struct lean_results_1 _res = {v___y_443_, v___y_444_};
return _res;
}
}
else
{
lean_dec_ref(v_body_430_);
lean_dec_ref(v_value_429_);
struct lean_results_1 _res = {v___y_440_, v___y_441_};
return _res;
}
}
else
{
lean_dec_ref(v_body_430_);
lean_dec_ref(v_value_429_);
struct lean_results_1 _res = {v___y_440_, v___y_441_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1___boxed(lean_object* v_type_448_, lean_object* v_value_449_, lean_object* v_body_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_){
_start:
{
lean_object* v_res_460_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1(v_type_448_, v_value_449_, v_body_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_, v___y_458_);
v_res_460_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_460_, 0, _res.v0);
}
lean_dec(v___y_458_);
lean_dec_ref(v___y_457_);
lean_dec(v___y_456_);
lean_dec_ref(v___y_455_);
lean_dec(v___y_454_);
lean_dec_ref(v___y_453_);
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
return v_res_460_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2(lean_object* v_fn_461_, lean_object* v_arg_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_){
_start:
{
lean_object* v___y_472_; uint8_t v___y_473_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_fn_461_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_);
v___y_472_ = _res.v0;
v___y_473_ = _res.v1;
}
if (v___y_473_ == 0)
{
uint8_t v___x_474_; 
v___x_474_ = lean_unbox(v___y_472_);
if (v___x_474_ == 0)
{
lean_dec(v___y_472_);
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_arg_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_);
}
else
{
lean_dec_ref(v_arg_462_);
struct lean_results_1 _res = {v___y_472_, v___y_473_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_462_);
struct lean_results_1 _res = {v___y_472_, v___y_473_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2___boxed(lean_object* v_fn_477_, lean_object* v_arg_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
lean_object* v_res_488_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2(v_fn_477_, v_arg_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_);
v_res_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_488_, 0, _res.v0);
}
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___boxed(lean_object* v_e_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_){
_start:
{
lean_object* v_res_499_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_e_489_, v_a_490_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_, v_a_497_);
v_res_499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_499_, 0, _res.v0);
}
lean_dec(v_a_497_);
lean_dec_ref(v_a_496_);
lean_dec(v_a_495_);
lean_dec_ref(v_a_494_);
lean_dec(v_a_493_);
lean_dec_ref(v_a_492_);
lean_dec(v_a_491_);
lean_dec_ref(v_a_490_);
return v_res_499_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(lean_object* v_e_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_){
_start:
{
lean_object* v_t_511_; lean_object* v_b_512_; lean_object* v___y_513_; lean_object* v___y_514_; lean_object* v___y_515_; lean_object* v___y_516_; lean_object* v___y_517_; lean_object* v___y_518_; lean_object* v___y_519_; lean_object* v___y_520_; 
switch(lean_ptr_tag(v_e_500_))
{
case 8:
{
uint8_t v_nondep_524_; 
v_nondep_524_ = lean_ctor_get_uint8(v_e_500_, sizeof(void*)*4 + 8);
if (v_nondep_524_ == 0)
{
uint8_t v___x_525_; uint8_t v_tag_526_; lean_object* v___x_527_; 
lean_dec_ref_known(v_e_500_, 4);
v___x_525_ = 1;
v_tag_526_ = 0;
v___x_527_ = lean_box(v___x_525_);
struct lean_results_1 _res = {v___x_527_, v_tag_526_};
return _res;
}
else
{
lean_object* v_type_528_; lean_object* v_value_529_; lean_object* v_body_530_; lean_object* v___f_531_; 
v_type_528_ = lean_ctor_get(v_e_500_, 1);
v_value_529_ = lean_ctor_get(v_e_500_, 2);
v_body_530_ = lean_ctor_get(v_e_500_, 3);
lean_inc_ref(v_body_530_);
lean_inc_ref(v_value_529_);
lean_inc_ref(v_type_528_);
v___f_531_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1___boxed), 12, 3);
lean_closure_set(v___f_531_, 0, v_type_528_);
lean_closure_set(v___f_531_, 1, v_value_529_);
lean_closure_set(v___f_531_, 2, v_body_530_);
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_500_, v___f_531_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_);
}
}
case 5:
{
lean_object* v_fn_534_; lean_object* v_arg_535_; lean_object* v___f_536_; 
v_fn_534_ = lean_ctor_get(v_e_500_, 0);
v_arg_535_ = lean_ctor_get(v_e_500_, 1);
lean_inc_ref(v_arg_535_);
lean_inc_ref(v_fn_534_);
v___f_536_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2___boxed), 11, 2);
lean_closure_set(v___f_536_, 0, v_fn_534_);
lean_closure_set(v___f_536_, 1, v_arg_535_);
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_500_, v___f_536_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_);
}
case 6:
{
lean_object* v_binderType_539_; lean_object* v_body_540_; 
v_binderType_539_ = lean_ctor_get(v_e_500_, 1);
v_body_540_ = lean_ctor_get(v_e_500_, 2);
lean_inc_ref(v_body_540_);
lean_inc_ref(v_binderType_539_);
v_t_511_ = v_binderType_539_;
v_b_512_ = v_body_540_;
v___y_513_ = v_a_501_;
v___y_514_ = v_a_502_;
v___y_515_ = v_a_503_;
v___y_516_ = v_a_504_;
v___y_517_ = v_a_505_;
v___y_518_ = v_a_506_;
v___y_519_ = v_a_507_;
v___y_520_ = v_a_508_;
goto v___jp_510_;
}
case 7:
{
lean_object* v_binderType_541_; lean_object* v_body_542_; 
v_binderType_541_ = lean_ctor_get(v_e_500_, 1);
v_body_542_ = lean_ctor_get(v_e_500_, 2);
lean_inc_ref(v_body_542_);
lean_inc_ref(v_binderType_541_);
v_t_511_ = v_binderType_541_;
v_b_512_ = v_body_542_;
v___y_513_ = v_a_501_;
v___y_514_ = v_a_502_;
v___y_515_ = v_a_503_;
v___y_516_ = v_a_504_;
v___y_517_ = v_a_505_;
v___y_518_ = v_a_506_;
v___y_519_ = v_a_507_;
v___y_520_ = v_a_508_;
goto v___jp_510_;
}
case 10:
{
lean_object* v_expr_543_; lean_object* v___x_544_; 
v_expr_543_ = lean_ctor_get(v_e_500_, 1);
lean_inc_ref(v_expr_543_);
v___x_544_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___boxed), 10, 1);
lean_closure_set(v___x_544_, 0, v_expr_543_);
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_500_, v___x_544_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_);
}
case 11:
{
lean_object* v_struct_547_; lean_object* v___x_548_; 
v_struct_547_ = lean_ctor_get(v_e_500_, 2);
lean_inc_ref(v_struct_547_);
v___x_548_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___boxed), 10, 1);
lean_closure_set(v___x_548_, 0, v_struct_547_);
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_500_, v___x_548_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_);
}
default: 
{
uint8_t v___x_551_; uint8_t v_tag_552_; lean_object* v___x_553_; 
lean_dec_ref(v_e_500_);
v___x_551_ = 0;
v_tag_552_ = 0;
v___x_553_ = lean_box(v___x_551_);
struct lean_results_1 _res = {v___x_553_, v_tag_552_};
return _res;
}
}
v___jp_510_:
{
lean_object* v___f_521_; 
v___f_521_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__0___boxed), 11, 2);
lean_closure_set(v___f_521_, 0, v_t_511_);
lean_closure_set(v___f_521_, 1, v_b_512_);
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_500_, v___f_521_, v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__0(lean_object* v_t_554_, lean_object* v_b_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_){
_start:
{
lean_object* v___y_565_; uint8_t v___y_566_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_t_554_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
uint8_t v___x_567_; 
v___x_567_ = lean_unbox(v___y_565_);
if (v___x_567_ == 0)
{
lean_dec(v___y_565_);
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_b_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_);
}
else
{
lean_dec_ref(v_b_555_);
struct lean_results_1 _res = {v___y_565_, v___y_566_};
return _res;
}
}
else
{
lean_dec_ref(v_b_555_);
struct lean_results_1 _res = {v___y_565_, v___y_566_};
return _res;
}
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0(void){
_start:
{
lean_object* v___x_570_; 
v___x_570_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_570_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1(lean_object* v_msg_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_){
_start:
{
lean_object* v___x_579_; lean_object* v___x_8854__overap_580_; lean_object* v___x_581_; 
v___x_579_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0);
v___x_8854__overap_580_ = lean_panic_fn_borrowed(v___x_579_, v_msg_571_);
lean_inc(v___y_577_);
lean_inc_ref(v___y_576_);
lean_inc(v___y_575_);
lean_inc_ref(v___y_574_);
lean_inc(v___y_573_);
lean_inc_ref(v___y_572_);
v___x_581_ = lean_apply_7(v___x_8854__overap_580_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_581_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_581_);
lean_dec_ref(v___x_581_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___boxed(lean_object* v_msg_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
lean_object* v_res_590_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1(v_msg_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_);
v_res_590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_590_, 0, _res.v0);
}
lean_dec(v___y_588_);
lean_dec_ref(v___y_587_);
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1(lean_object* v_f_591_, lean_object* v_a_592_, lean_object* v___y_593_, uint8_t v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_){
_start:
{
lean_object* v___y_598_; lean_object* v___y_599_; 
if (v___y_594_ == 0)
{
v___y_598_ = v___y_593_;
v___y_599_ = v___y_596_;
goto v___jp_597_;
}
else
{
lean_object* v___x_621_; 
v___x_621_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_f_591_, v___y_594_, v___y_595_, v___y_596_);
if (lean_ptr_tag(v___x_621_) == 0)
{
lean_object* v_a_622_; lean_object* v___x_623_; 
v_a_622_ = lean_ctor_get(v___x_621_, 1);
lean_inc(v_a_622_);
lean_dec_ref_known(v___x_621_, 2);
v___x_623_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_a_592_, v___y_594_, v___y_595_, v_a_622_);
if (lean_ptr_tag(v___x_623_) == 0)
{
lean_object* v_a_624_; 
v_a_624_ = lean_ctor_get(v___x_623_, 1);
lean_inc(v_a_624_);
lean_dec_ref_known(v___x_623_, 2);
v___y_598_ = v___y_593_;
v___y_599_ = v_a_624_;
goto v___jp_597_;
}
else
{
lean_object* v_a_625_; lean_object* v_a_626_; lean_object* v___x_628_; uint8_t v_isShared_629_; uint8_t v_isSharedCheck_633_; 
lean_dec_ref(v___y_593_);
lean_dec_ref(v_a_592_);
lean_dec_ref(v_f_591_);
v_a_625_ = lean_ctor_get(v___x_623_, 0);
v_a_626_ = lean_ctor_get(v___x_623_, 1);
v_isSharedCheck_633_ = !lean_is_exclusive(v___x_623_);
if (v_isSharedCheck_633_ == 0)
{
v___x_628_ = v___x_623_;
v_isShared_629_ = v_isSharedCheck_633_;
goto v_resetjp_627_;
}
else
{
lean_inc(v_a_626_);
lean_inc(v_a_625_);
lean_dec(v___x_623_);
v___x_628_ = lean_box(0);
v_isShared_629_ = v_isSharedCheck_633_;
goto v_resetjp_627_;
}
v_resetjp_627_:
{
lean_object* v___x_631_; 
if (v_isShared_629_ == 0)
{
v___x_631_ = v___x_628_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_a_625_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_a_626_);
v___x_631_ = v_reuseFailAlloc_632_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
return v___x_631_;
}
}
}
}
else
{
lean_object* v_a_634_; lean_object* v_a_635_; lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_642_; 
lean_dec_ref(v___y_593_);
lean_dec_ref(v_a_592_);
lean_dec_ref(v_f_591_);
v_a_634_ = lean_ctor_get(v___x_621_, 0);
v_a_635_ = lean_ctor_get(v___x_621_, 1);
v_isSharedCheck_642_ = !lean_is_exclusive(v___x_621_);
if (v_isSharedCheck_642_ == 0)
{
v___x_637_ = v___x_621_;
v_isShared_638_ = v_isSharedCheck_642_;
goto v_resetjp_636_;
}
else
{
lean_inc(v_a_635_);
lean_inc(v_a_634_);
lean_dec(v___x_621_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_642_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___x_640_; 
if (v_isShared_638_ == 0)
{
v___x_640_ = v___x_637_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v_a_634_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_a_635_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
return v___x_640_;
}
}
}
}
v___jp_597_:
{
lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_600_ = l_Lean_Expr_app___override(v_f_591_, v_a_592_);
v___x_601_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_600_, v___y_599_);
if (lean_ptr_tag(v___x_601_) == 0)
{
lean_object* v_a_602_; lean_object* v_a_603_; lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_611_; 
v_a_602_ = lean_ctor_get(v___x_601_, 0);
v_a_603_ = lean_ctor_get(v___x_601_, 1);
v_isSharedCheck_611_ = !lean_is_exclusive(v___x_601_);
if (v_isSharedCheck_611_ == 0)
{
v___x_605_ = v___x_601_;
v_isShared_606_ = v_isSharedCheck_611_;
goto v_resetjp_604_;
}
else
{
lean_inc(v_a_603_);
lean_inc(v_a_602_);
lean_dec(v___x_601_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_611_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
lean_object* v___x_607_; lean_object* v___x_609_; 
v___x_607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_607_, 0, v_a_602_);
lean_ctor_set(v___x_607_, 1, v___y_598_);
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 0, v___x_607_);
v___x_609_ = v___x_605_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_607_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_a_603_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
}
else
{
lean_object* v_a_612_; lean_object* v_a_613_; lean_object* v___x_615_; uint8_t v_isShared_616_; uint8_t v_isSharedCheck_620_; 
lean_dec_ref(v___y_598_);
v_a_612_ = lean_ctor_get(v___x_601_, 0);
v_a_613_ = lean_ctor_get(v___x_601_, 1);
v_isSharedCheck_620_ = !lean_is_exclusive(v___x_601_);
if (v_isSharedCheck_620_ == 0)
{
v___x_615_ = v___x_601_;
v_isShared_616_ = v_isSharedCheck_620_;
goto v_resetjp_614_;
}
else
{
lean_inc(v_a_613_);
lean_inc(v_a_612_);
lean_dec(v___x_601_);
v___x_615_ = lean_box(0);
v_isShared_616_ = v_isSharedCheck_620_;
goto v_resetjp_614_;
}
v_resetjp_614_:
{
lean_object* v___x_618_; 
if (v_isShared_616_ == 0)
{
v___x_618_ = v___x_615_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v_a_612_);
lean_ctor_set(v_reuseFailAlloc_619_, 1, v_a_613_);
v___x_618_ = v_reuseFailAlloc_619_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
return v___x_618_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1___boxed(lean_object* v_f_643_, lean_object* v_a_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_){
_start:
{
uint8_t v___y_21269__boxed_649_; lean_object* v_res_650_; 
v___y_21269__boxed_649_ = lean_unbox(v___y_646_);
v_res_650_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1(v_f_643_, v_a_644_, v___y_645_, v___y_21269__boxed_649_, v___y_647_, v___y_648_);
lean_dec_ref(v___y_647_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(lean_object* v_a_651_, lean_object* v_x_652_){
_start:
{
if (!lean_is_scalar(v_x_652_))
{
lean_object* v_key_654_; lean_object* v_value_655_; lean_object* v_tail_656_; lean_object* v_fst_657_; lean_object* v_snd_658_; lean_object* v_fst_659_; lean_object* v_snd_660_; size_t v___x_661_; size_t v___x_662_; uint8_t v___x_663_; 
v_key_654_ = lean_ctor_get(v_x_652_, 0);
v_value_655_ = lean_ctor_get(v_x_652_, 1);
v_tail_656_ = lean_ctor_get(v_x_652_, 2);
v_fst_657_ = lean_ctor_get(v_key_654_, 0);
v_snd_658_ = lean_ctor_get(v_key_654_, 1);
v_fst_659_ = lean_ctor_get(v_a_651_, 0);
v_snd_660_ = lean_ctor_get(v_a_651_, 1);
v___x_661_ = lean_ptr_addr(v_fst_657_);
v___x_662_ = lean_ptr_addr(v_fst_659_);
v___x_663_ = lean_usize_dec_eq(v___x_661_, v___x_662_);
if (v___x_663_ == 0)
{
v_x_652_ = v_tail_656_;
goto _start;
}
else
{
uint8_t v___x_665_; 
v___x_665_ = lean_nat_dec_eq(v_snd_658_, v_snd_660_);
if (v___x_665_ == 0)
{
v_x_652_ = v_tail_656_;
goto _start;
}
else
{
lean_object* v___x_667_; 
lean_inc(v_value_655_);
v___x_667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_667_, 0, v_value_655_);
return v___x_667_;
}
}
}
else
{
lean_object* v___x_653_; 
v___x_653_ = lean_box(0);
return v___x_653_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg___boxed(lean_object* v_a_668_, lean_object* v_x_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_668_, v_x_669_);
lean_dec(v_x_669_);
lean_dec_ref(v_a_668_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg(lean_object* v_m_671_, lean_object* v_a_672_){
_start:
{
lean_object* v_buckets_673_; lean_object* v_fst_674_; lean_object* v_snd_675_; lean_object* v___x_676_; size_t v___x_677_; size_t v___x_678_; size_t v___x_679_; uint64_t v___x_680_; uint64_t v___x_681_; uint64_t v___x_682_; uint64_t v___x_683_; uint64_t v___x_684_; uint64_t v_fold_685_; uint64_t v___x_686_; uint64_t v___x_687_; uint64_t v___x_688_; size_t v___x_689_; size_t v___x_690_; size_t v___x_691_; size_t v___x_692_; size_t v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
v_buckets_673_ = lean_ctor_get(v_m_671_, 1);
v_fst_674_ = lean_ctor_get(v_a_672_, 0);
v_snd_675_ = lean_ctor_get(v_a_672_, 1);
v___x_676_ = lean_array_get_size(v_buckets_673_);
v___x_677_ = lean_ptr_addr(v_fst_674_);
v___x_678_ = ((size_t)3ULL);
v___x_679_ = lean_usize_shift_right(v___x_677_, v___x_678_);
v___x_680_ = lean_usize_to_uint64(v___x_679_);
v___x_681_ = lean_uint64_of_nat(v_snd_675_);
v___x_682_ = lean_uint64_mix_hash(v___x_680_, v___x_681_);
v___x_683_ = 32ULL;
v___x_684_ = lean_uint64_shift_right(v___x_682_, v___x_683_);
v_fold_685_ = lean_uint64_xor(v___x_682_, v___x_684_);
v___x_686_ = 16ULL;
v___x_687_ = lean_uint64_shift_right(v_fold_685_, v___x_686_);
v___x_688_ = lean_uint64_xor(v_fold_685_, v___x_687_);
v___x_689_ = lean_uint64_to_usize(v___x_688_);
v___x_690_ = lean_usize_of_nat(v___x_676_);
v___x_691_ = ((size_t)1ULL);
v___x_692_ = lean_usize_sub(v___x_690_, v___x_691_);
v___x_693_ = lean_usize_land(v___x_689_, v___x_692_);
v___x_694_ = lean_array_uget_borrowed(v_buckets_673_, v___x_693_);
v___x_695_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_672_, v___x_694_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_m_696_, lean_object* v_a_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg(v_m_696_, v_a_697_);
lean_dec_ref(v_a_697_);
lean_dec_ref(v_m_696_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7(lean_object* v_msg_706_, lean_object* v___y_707_, uint8_t v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_){
_start:
{
lean_object* v___f_711_; lean_object* v___f_712_; lean_object* v___f_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___f_723_; lean_object* v___f_724_; lean_object* v___f_725_; lean_object* v___f_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_20783__overap_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v___f_711_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__0));
v___f_712_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__1));
v___f_713_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__2));
v___x_714_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__3));
v___x_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_715_, 0, v___x_714_);
lean_ctor_set(v___x_715_, 1, v___f_711_);
v___x_716_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__4));
v___x_717_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__5));
v___x_718_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_718_, 0, v___x_715_);
lean_ctor_set(v___x_718_, 1, v___x_716_);
lean_ctor_set(v___x_718_, 2, v___f_712_);
lean_ctor_set(v___x_718_, 3, v___f_713_);
lean_ctor_set(v___x_718_, 4, v___x_717_);
v___x_719_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__6));
v___x_720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_720_, 0, v___x_718_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
v___x_721_ = l_ReaderT_instMonad___redArg(v___x_720_);
v___x_722_ = l_ReaderT_instMonad___redArg(v___x_721_);
lean_inc_ref_n(v___x_722_, 6);
v___f_723_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_723_, 0, v___x_722_);
v___f_724_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_724_, 0, v___x_722_);
v___f_725_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_725_, 0, v___x_722_);
v___f_726_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_726_, 0, v___x_722_);
v___x_727_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_727_, 0, lean_box(0));
lean_closure_set(v___x_727_, 1, lean_box(0));
lean_closure_set(v___x_727_, 2, v___x_722_);
v___x_728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_728_, 0, v___x_727_);
lean_ctor_set(v___x_728_, 1, v___f_723_);
v___x_729_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_729_, 0, lean_box(0));
lean_closure_set(v___x_729_, 1, lean_box(0));
lean_closure_set(v___x_729_, 2, v___x_722_);
v___x_730_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_730_, 0, v___x_728_);
lean_ctor_set(v___x_730_, 1, v___x_729_);
lean_ctor_set(v___x_730_, 2, v___f_724_);
lean_ctor_set(v___x_730_, 3, v___f_725_);
lean_ctor_set(v___x_730_, 4, v___f_726_);
v___x_731_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_731_, 0, lean_box(0));
lean_closure_set(v___x_731_, 1, lean_box(0));
lean_closure_set(v___x_731_, 2, v___x_722_);
v___x_732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_732_, 0, v___x_730_);
lean_ctor_set(v___x_732_, 1, v___x_731_);
v___x_733_ = l_Lean_instInhabitedExpr;
v___x_734_ = l_instInhabitedOfMonad___redArg(v___x_732_, v___x_733_);
v___x_20783__overap_735_ = lean_panic_fn_borrowed(v___x_734_, v_msg_706_);
lean_dec(v___x_734_);
v___x_736_ = lean_box(v___y_708_);
lean_inc_ref(v___y_709_);
v___x_737_ = lean_apply_4(v___x_20783__overap_735_, v___y_707_, v___x_736_, v___y_709_, v___y_710_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___boxed(lean_object* v_msg_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_){
_start:
{
uint8_t v___y_21466__boxed_743_; lean_object* v_res_744_; 
v___y_21466__boxed_743_ = lean_unbox(v___y_740_);
v_res_744_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7(v_msg_738_, v___y_739_, v___y_21466__boxed_743_, v___y_741_, v___y_742_);
lean_dec_ref(v___y_741_);
return v_res_744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__6(lean_object* v_structName_745_, lean_object* v_idx_746_, lean_object* v_struct_747_, lean_object* v___y_748_, uint8_t v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_){
_start:
{
lean_object* v___y_753_; lean_object* v___y_754_; 
if (v___y_749_ == 0)
{
v___y_753_ = v___y_748_;
v___y_754_ = v___y_751_;
goto v___jp_752_;
}
else
{
lean_object* v___x_776_; 
v___x_776_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_struct_747_, v___y_749_, v___y_750_, v___y_751_);
if (lean_ptr_tag(v___x_776_) == 0)
{
lean_object* v_a_777_; 
v_a_777_ = lean_ctor_get(v___x_776_, 1);
lean_inc(v_a_777_);
lean_dec_ref_known(v___x_776_, 2);
v___y_753_ = v___y_748_;
v___y_754_ = v_a_777_;
goto v___jp_752_;
}
else
{
lean_object* v_a_778_; lean_object* v_a_779_; lean_object* v___x_781_; uint8_t v_isShared_782_; uint8_t v_isSharedCheck_786_; 
lean_dec_ref(v___y_748_);
lean_dec_ref(v_struct_747_);
lean_dec(v_idx_746_);
lean_dec(v_structName_745_);
v_a_778_ = lean_ctor_get(v___x_776_, 0);
v_a_779_ = lean_ctor_get(v___x_776_, 1);
v_isSharedCheck_786_ = !lean_is_exclusive(v___x_776_);
if (v_isSharedCheck_786_ == 0)
{
v___x_781_ = v___x_776_;
v_isShared_782_ = v_isSharedCheck_786_;
goto v_resetjp_780_;
}
else
{
lean_inc(v_a_779_);
lean_inc(v_a_778_);
lean_dec(v___x_776_);
v___x_781_ = lean_box(0);
v_isShared_782_ = v_isSharedCheck_786_;
goto v_resetjp_780_;
}
v_resetjp_780_:
{
lean_object* v___x_784_; 
if (v_isShared_782_ == 0)
{
v___x_784_ = v___x_781_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_a_778_);
lean_ctor_set(v_reuseFailAlloc_785_, 1, v_a_779_);
v___x_784_ = v_reuseFailAlloc_785_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
return v___x_784_;
}
}
}
}
v___jp_752_:
{
lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_755_ = l_Lean_Expr_proj___override(v_structName_745_, v_idx_746_, v_struct_747_);
v___x_756_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_755_, v___y_754_);
if (lean_ptr_tag(v___x_756_) == 0)
{
lean_object* v_a_757_; lean_object* v_a_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_766_; 
v_a_757_ = lean_ctor_get(v___x_756_, 0);
v_a_758_ = lean_ctor_get(v___x_756_, 1);
v_isSharedCheck_766_ = !lean_is_exclusive(v___x_756_);
if (v_isSharedCheck_766_ == 0)
{
v___x_760_ = v___x_756_;
v_isShared_761_ = v_isSharedCheck_766_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_a_758_);
lean_inc(v_a_757_);
lean_dec(v___x_756_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_766_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
lean_object* v___x_762_; lean_object* v___x_764_; 
v___x_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_762_, 0, v_a_757_);
lean_ctor_set(v___x_762_, 1, v___y_753_);
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 0, v___x_762_);
v___x_764_ = v___x_760_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v___x_762_);
lean_ctor_set(v_reuseFailAlloc_765_, 1, v_a_758_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
return v___x_764_;
}
}
}
else
{
lean_object* v_a_767_; lean_object* v_a_768_; lean_object* v___x_770_; uint8_t v_isShared_771_; uint8_t v_isSharedCheck_775_; 
lean_dec_ref(v___y_753_);
v_a_767_ = lean_ctor_get(v___x_756_, 0);
v_a_768_ = lean_ctor_get(v___x_756_, 1);
v_isSharedCheck_775_ = !lean_is_exclusive(v___x_756_);
if (v_isSharedCheck_775_ == 0)
{
v___x_770_ = v___x_756_;
v_isShared_771_ = v_isSharedCheck_775_;
goto v_resetjp_769_;
}
else
{
lean_inc(v_a_768_);
lean_inc(v_a_767_);
lean_dec(v___x_756_);
v___x_770_ = lean_box(0);
v_isShared_771_ = v_isSharedCheck_775_;
goto v_resetjp_769_;
}
v_resetjp_769_:
{
lean_object* v___x_773_; 
if (v_isShared_771_ == 0)
{
v___x_773_ = v___x_770_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v_a_767_);
lean_ctor_set(v_reuseFailAlloc_774_, 1, v_a_768_);
v___x_773_ = v_reuseFailAlloc_774_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
return v___x_773_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__6___boxed(lean_object* v_structName_787_, lean_object* v_idx_788_, lean_object* v_struct_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_){
_start:
{
uint8_t v___y_21537__boxed_794_; lean_object* v_res_795_; 
v___y_21537__boxed_794_ = lean_unbox(v___y_791_);
v_res_795_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__6(v_structName_787_, v_idx_788_, v_struct_789_, v___y_790_, v___y_21537__boxed_794_, v___y_792_, v___y_793_);
lean_dec_ref(v___y_792_);
return v_res_795_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4(lean_object* v_x_796_, lean_object* v_t_797_, lean_object* v_v_798_, lean_object* v_b_799_, uint8_t v_nondep_800_, lean_object* v___y_801_, uint8_t v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_){
_start:
{
lean_object* v___y_806_; lean_object* v___y_807_; 
if (v___y_802_ == 0)
{
v___y_806_ = v___y_801_;
v___y_807_ = v___y_804_;
goto v___jp_805_;
}
else
{
lean_object* v___x_829_; 
v___x_829_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_797_, v___y_802_, v___y_803_, v___y_804_);
if (lean_ptr_tag(v___x_829_) == 0)
{
lean_object* v_a_830_; lean_object* v___x_831_; 
v_a_830_ = lean_ctor_get(v___x_829_, 1);
lean_inc(v_a_830_);
lean_dec_ref_known(v___x_829_, 2);
v___x_831_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_v_798_, v___y_802_, v___y_803_, v_a_830_);
if (lean_ptr_tag(v___x_831_) == 0)
{
lean_object* v_a_832_; lean_object* v___x_833_; 
v_a_832_ = lean_ctor_get(v___x_831_, 1);
lean_inc(v_a_832_);
lean_dec_ref_known(v___x_831_, 2);
v___x_833_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_799_, v___y_802_, v___y_803_, v_a_832_);
if (lean_ptr_tag(v___x_833_) == 0)
{
lean_object* v_a_834_; 
v_a_834_ = lean_ctor_get(v___x_833_, 1);
lean_inc(v_a_834_);
lean_dec_ref_known(v___x_833_, 2);
v___y_806_ = v___y_801_;
v___y_807_ = v_a_834_;
goto v___jp_805_;
}
else
{
lean_object* v_a_835_; lean_object* v_a_836_; lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_843_; 
lean_dec_ref(v___y_801_);
lean_dec_ref(v_b_799_);
lean_dec_ref(v_v_798_);
lean_dec_ref(v_t_797_);
lean_dec(v_x_796_);
v_a_835_ = lean_ctor_get(v___x_833_, 0);
v_a_836_ = lean_ctor_get(v___x_833_, 1);
v_isSharedCheck_843_ = !lean_is_exclusive(v___x_833_);
if (v_isSharedCheck_843_ == 0)
{
v___x_838_ = v___x_833_;
v_isShared_839_ = v_isSharedCheck_843_;
goto v_resetjp_837_;
}
else
{
lean_inc(v_a_836_);
lean_inc(v_a_835_);
lean_dec(v___x_833_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_843_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v___x_841_; 
if (v_isShared_839_ == 0)
{
v___x_841_ = v___x_838_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_a_835_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_a_836_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
return v___x_841_;
}
}
}
}
else
{
lean_object* v_a_844_; lean_object* v_a_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_852_; 
lean_dec_ref(v___y_801_);
lean_dec_ref(v_b_799_);
lean_dec_ref(v_v_798_);
lean_dec_ref(v_t_797_);
lean_dec(v_x_796_);
v_a_844_ = lean_ctor_get(v___x_831_, 0);
v_a_845_ = lean_ctor_get(v___x_831_, 1);
v_isSharedCheck_852_ = !lean_is_exclusive(v___x_831_);
if (v_isSharedCheck_852_ == 0)
{
v___x_847_ = v___x_831_;
v_isShared_848_ = v_isSharedCheck_852_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_a_845_);
lean_inc(v_a_844_);
lean_dec(v___x_831_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_852_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_850_; 
if (v_isShared_848_ == 0)
{
v___x_850_ = v___x_847_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v_a_844_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v_a_845_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
}
}
else
{
lean_object* v_a_853_; lean_object* v_a_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_861_; 
lean_dec_ref(v___y_801_);
lean_dec_ref(v_b_799_);
lean_dec_ref(v_v_798_);
lean_dec_ref(v_t_797_);
lean_dec(v_x_796_);
v_a_853_ = lean_ctor_get(v___x_829_, 0);
v_a_854_ = lean_ctor_get(v___x_829_, 1);
v_isSharedCheck_861_ = !lean_is_exclusive(v___x_829_);
if (v_isSharedCheck_861_ == 0)
{
v___x_856_ = v___x_829_;
v_isShared_857_ = v_isSharedCheck_861_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_a_854_);
lean_inc(v_a_853_);
lean_dec(v___x_829_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_861_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
lean_object* v___x_859_; 
if (v_isShared_857_ == 0)
{
v___x_859_ = v___x_856_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v_a_853_);
lean_ctor_set(v_reuseFailAlloc_860_, 1, v_a_854_);
v___x_859_ = v_reuseFailAlloc_860_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
return v___x_859_;
}
}
}
}
v___jp_805_:
{
lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_808_ = l_Lean_Expr_letE___override(v_x_796_, v_t_797_, v_v_798_, v_b_799_, v_nondep_800_);
v___x_809_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_808_, v___y_807_);
if (lean_ptr_tag(v___x_809_) == 0)
{
lean_object* v_a_810_; lean_object* v_a_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_819_; 
v_a_810_ = lean_ctor_get(v___x_809_, 0);
v_a_811_ = lean_ctor_get(v___x_809_, 1);
v_isSharedCheck_819_ = !lean_is_exclusive(v___x_809_);
if (v_isSharedCheck_819_ == 0)
{
v___x_813_ = v___x_809_;
v_isShared_814_ = v_isSharedCheck_819_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_a_811_);
lean_inc(v_a_810_);
lean_dec(v___x_809_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_819_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_815_; lean_object* v___x_817_; 
v___x_815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_815_, 0, v_a_810_);
lean_ctor_set(v___x_815_, 1, v___y_806_);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 0, v___x_815_);
v___x_817_ = v___x_813_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_818_; 
v_reuseFailAlloc_818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_818_, 0, v___x_815_);
lean_ctor_set(v_reuseFailAlloc_818_, 1, v_a_811_);
v___x_817_ = v_reuseFailAlloc_818_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
return v___x_817_;
}
}
}
else
{
lean_object* v_a_820_; lean_object* v_a_821_; lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_828_; 
lean_dec_ref(v___y_806_);
v_a_820_ = lean_ctor_get(v___x_809_, 0);
v_a_821_ = lean_ctor_get(v___x_809_, 1);
v_isSharedCheck_828_ = !lean_is_exclusive(v___x_809_);
if (v_isSharedCheck_828_ == 0)
{
v___x_823_ = v___x_809_;
v_isShared_824_ = v_isSharedCheck_828_;
goto v_resetjp_822_;
}
else
{
lean_inc(v_a_821_);
lean_inc(v_a_820_);
lean_dec(v___x_809_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_828_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
lean_object* v___x_826_; 
if (v_isShared_824_ == 0)
{
v___x_826_ = v___x_823_;
goto v_reusejp_825_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v_a_820_);
lean_ctor_set(v_reuseFailAlloc_827_, 1, v_a_821_);
v___x_826_ = v_reuseFailAlloc_827_;
goto v_reusejp_825_;
}
v_reusejp_825_:
{
return v___x_826_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4___boxed(lean_object* v_x_862_, lean_object* v_t_863_, lean_object* v_v_864_, lean_object* v_b_865_, lean_object* v_nondep_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
uint8_t v_nondep_boxed_871_; uint8_t v___y_21620__boxed_872_; lean_object* v_res_873_; 
v_nondep_boxed_871_ = lean_unbox(v_nondep_866_);
v___y_21620__boxed_872_ = lean_unbox(v___y_868_);
v_res_873_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4(v_x_862_, v_t_863_, v_v_864_, v_b_865_, v_nondep_boxed_871_, v___y_867_, v___y_21620__boxed_872_, v___y_869_, v___y_870_);
lean_dec_ref(v___y_869_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2(lean_object* v_x_874_, uint8_t v_bi_875_, lean_object* v_t_876_, lean_object* v_b_877_, lean_object* v___y_878_, uint8_t v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_){
_start:
{
lean_object* v___y_883_; lean_object* v___y_884_; 
if (v___y_879_ == 0)
{
v___y_883_ = v___y_878_;
v___y_884_ = v___y_881_;
goto v___jp_882_;
}
else
{
lean_object* v___x_906_; 
v___x_906_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_876_, v___y_879_, v___y_880_, v___y_881_);
if (lean_ptr_tag(v___x_906_) == 0)
{
lean_object* v_a_907_; lean_object* v___x_908_; 
v_a_907_ = lean_ctor_get(v___x_906_, 1);
lean_inc(v_a_907_);
lean_dec_ref_known(v___x_906_, 2);
v___x_908_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_877_, v___y_879_, v___y_880_, v_a_907_);
if (lean_ptr_tag(v___x_908_) == 0)
{
lean_object* v_a_909_; 
v_a_909_ = lean_ctor_get(v___x_908_, 1);
lean_inc(v_a_909_);
lean_dec_ref_known(v___x_908_, 2);
v___y_883_ = v___y_878_;
v___y_884_ = v_a_909_;
goto v___jp_882_;
}
else
{
lean_object* v_a_910_; lean_object* v_a_911_; lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_918_; 
lean_dec_ref(v___y_878_);
lean_dec_ref(v_b_877_);
lean_dec_ref(v_t_876_);
lean_dec(v_x_874_);
v_a_910_ = lean_ctor_get(v___x_908_, 0);
v_a_911_ = lean_ctor_get(v___x_908_, 1);
v_isSharedCheck_918_ = !lean_is_exclusive(v___x_908_);
if (v_isSharedCheck_918_ == 0)
{
v___x_913_ = v___x_908_;
v_isShared_914_ = v_isSharedCheck_918_;
goto v_resetjp_912_;
}
else
{
lean_inc(v_a_911_);
lean_inc(v_a_910_);
lean_dec(v___x_908_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_918_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
lean_object* v___x_916_; 
if (v_isShared_914_ == 0)
{
v___x_916_ = v___x_913_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v_a_910_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v_a_911_);
v___x_916_ = v_reuseFailAlloc_917_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
return v___x_916_;
}
}
}
}
else
{
lean_object* v_a_919_; lean_object* v_a_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_927_; 
lean_dec_ref(v___y_878_);
lean_dec_ref(v_b_877_);
lean_dec_ref(v_t_876_);
lean_dec(v_x_874_);
v_a_919_ = lean_ctor_get(v___x_906_, 0);
v_a_920_ = lean_ctor_get(v___x_906_, 1);
v_isSharedCheck_927_ = !lean_is_exclusive(v___x_906_);
if (v_isSharedCheck_927_ == 0)
{
v___x_922_ = v___x_906_;
v_isShared_923_ = v_isSharedCheck_927_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_a_920_);
lean_inc(v_a_919_);
lean_dec(v___x_906_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_927_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v___x_925_; 
if (v_isShared_923_ == 0)
{
v___x_925_ = v___x_922_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_926_; 
v_reuseFailAlloc_926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_926_, 0, v_a_919_);
lean_ctor_set(v_reuseFailAlloc_926_, 1, v_a_920_);
v___x_925_ = v_reuseFailAlloc_926_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
return v___x_925_;
}
}
}
}
v___jp_882_:
{
lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_885_ = l_Lean_Expr_lam___override(v_x_874_, v_t_876_, v_b_877_, v_bi_875_);
v___x_886_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_885_, v___y_884_);
if (lean_ptr_tag(v___x_886_) == 0)
{
lean_object* v_a_887_; lean_object* v_a_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_896_; 
v_a_887_ = lean_ctor_get(v___x_886_, 0);
v_a_888_ = lean_ctor_get(v___x_886_, 1);
v_isSharedCheck_896_ = !lean_is_exclusive(v___x_886_);
if (v_isSharedCheck_896_ == 0)
{
v___x_890_ = v___x_886_;
v_isShared_891_ = v_isSharedCheck_896_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_a_888_);
lean_inc(v_a_887_);
lean_dec(v___x_886_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_896_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v___x_892_; lean_object* v___x_894_; 
v___x_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_892_, 0, v_a_887_);
lean_ctor_set(v___x_892_, 1, v___y_883_);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 0, v___x_892_);
v___x_894_ = v___x_890_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v___x_892_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v_a_888_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
}
else
{
lean_object* v_a_897_; lean_object* v_a_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_905_; 
lean_dec_ref(v___y_883_);
v_a_897_ = lean_ctor_get(v___x_886_, 0);
v_a_898_ = lean_ctor_get(v___x_886_, 1);
v_isSharedCheck_905_ = !lean_is_exclusive(v___x_886_);
if (v_isSharedCheck_905_ == 0)
{
v___x_900_ = v___x_886_;
v_isShared_901_ = v_isSharedCheck_905_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_a_898_);
lean_inc(v_a_897_);
lean_dec(v___x_886_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_905_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_903_; 
if (v_isShared_901_ == 0)
{
v___x_903_ = v___x_900_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_a_897_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v_a_898_);
v___x_903_ = v_reuseFailAlloc_904_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
return v___x_903_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2___boxed(lean_object* v_x_928_, lean_object* v_bi_929_, lean_object* v_t_930_, lean_object* v_b_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_){
_start:
{
uint8_t v_bi_boxed_936_; uint8_t v___y_21749__boxed_937_; lean_object* v_res_938_; 
v_bi_boxed_936_ = lean_unbox(v_bi_929_);
v___y_21749__boxed_937_ = lean_unbox(v___y_933_);
v_res_938_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2(v_x_928_, v_bi_boxed_936_, v_t_930_, v_b_931_, v___y_932_, v___y_21749__boxed_937_, v___y_934_, v___y_935_);
lean_dec_ref(v___y_934_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__5(lean_object* v_d_939_, lean_object* v_e_940_, lean_object* v___y_941_, uint8_t v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
lean_object* v___y_946_; lean_object* v___y_947_; 
if (v___y_942_ == 0)
{
v___y_946_ = v___y_941_;
v___y_947_ = v___y_944_;
goto v___jp_945_;
}
else
{
lean_object* v___x_969_; 
v___x_969_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_e_940_, v___y_942_, v___y_943_, v___y_944_);
if (lean_ptr_tag(v___x_969_) == 0)
{
lean_object* v_a_970_; 
v_a_970_ = lean_ctor_get(v___x_969_, 1);
lean_inc(v_a_970_);
lean_dec_ref_known(v___x_969_, 2);
v___y_946_ = v___y_941_;
v___y_947_ = v_a_970_;
goto v___jp_945_;
}
else
{
lean_object* v_a_971_; lean_object* v_a_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_979_; 
lean_dec_ref(v___y_941_);
lean_dec_ref(v_e_940_);
lean_dec(v_d_939_);
v_a_971_ = lean_ctor_get(v___x_969_, 0);
v_a_972_ = lean_ctor_get(v___x_969_, 1);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_969_);
if (v_isSharedCheck_979_ == 0)
{
v___x_974_ = v___x_969_;
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_a_972_);
lean_inc(v_a_971_);
lean_dec(v___x_969_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v___x_977_; 
if (v_isShared_975_ == 0)
{
v___x_977_ = v___x_974_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_a_971_);
lean_ctor_set(v_reuseFailAlloc_978_, 1, v_a_972_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
}
v___jp_945_:
{
lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_948_ = l_Lean_Expr_mdata___override(v_d_939_, v_e_940_);
v___x_949_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_948_, v___y_947_);
if (lean_ptr_tag(v___x_949_) == 0)
{
lean_object* v_a_950_; lean_object* v_a_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_959_; 
v_a_950_ = lean_ctor_get(v___x_949_, 0);
v_a_951_ = lean_ctor_get(v___x_949_, 1);
v_isSharedCheck_959_ = !lean_is_exclusive(v___x_949_);
if (v_isSharedCheck_959_ == 0)
{
v___x_953_ = v___x_949_;
v_isShared_954_ = v_isSharedCheck_959_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_a_951_);
lean_inc(v_a_950_);
lean_dec(v___x_949_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_959_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_955_; lean_object* v___x_957_; 
v___x_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_955_, 0, v_a_950_);
lean_ctor_set(v___x_955_, 1, v___y_946_);
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 0, v___x_955_);
v___x_957_ = v___x_953_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v___x_955_);
lean_ctor_set(v_reuseFailAlloc_958_, 1, v_a_951_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
return v___x_957_;
}
}
}
else
{
lean_object* v_a_960_; lean_object* v_a_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_968_; 
lean_dec_ref(v___y_946_);
v_a_960_ = lean_ctor_get(v___x_949_, 0);
v_a_961_ = lean_ctor_get(v___x_949_, 1);
v_isSharedCheck_968_ = !lean_is_exclusive(v___x_949_);
if (v_isSharedCheck_968_ == 0)
{
v___x_963_ = v___x_949_;
v_isShared_964_ = v_isSharedCheck_968_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_a_961_);
lean_inc(v_a_960_);
lean_dec(v___x_949_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_968_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_966_; 
if (v_isShared_964_ == 0)
{
v___x_966_ = v___x_963_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_a_960_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_a_961_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__5___boxed(lean_object* v_d_980_, lean_object* v_e_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_){
_start:
{
uint8_t v___y_21855__boxed_986_; lean_object* v_res_987_; 
v___y_21855__boxed_986_ = lean_unbox(v___y_983_);
v_res_987_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__5(v_d_980_, v_e_981_, v___y_982_, v___y_21855__boxed_986_, v___y_984_, v___y_985_);
lean_dec_ref(v___y_984_);
return v_res_987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3(lean_object* v_x_988_, uint8_t v_bi_989_, lean_object* v_t_990_, lean_object* v_b_991_, lean_object* v___y_992_, uint8_t v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_){
_start:
{
lean_object* v___y_997_; lean_object* v___y_998_; 
if (v___y_993_ == 0)
{
v___y_997_ = v___y_992_;
v___y_998_ = v___y_995_;
goto v___jp_996_;
}
else
{
lean_object* v___x_1020_; 
v___x_1020_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_990_, v___y_993_, v___y_994_, v___y_995_);
if (lean_ptr_tag(v___x_1020_) == 0)
{
lean_object* v_a_1021_; lean_object* v___x_1022_; 
v_a_1021_ = lean_ctor_get(v___x_1020_, 1);
lean_inc(v_a_1021_);
lean_dec_ref_known(v___x_1020_, 2);
v___x_1022_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_991_, v___y_993_, v___y_994_, v_a_1021_);
if (lean_ptr_tag(v___x_1022_) == 0)
{
lean_object* v_a_1023_; 
v_a_1023_ = lean_ctor_get(v___x_1022_, 1);
lean_inc(v_a_1023_);
lean_dec_ref_known(v___x_1022_, 2);
v___y_997_ = v___y_992_;
v___y_998_ = v_a_1023_;
goto v___jp_996_;
}
else
{
lean_object* v_a_1024_; lean_object* v_a_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1032_; 
lean_dec_ref(v___y_992_);
lean_dec_ref(v_b_991_);
lean_dec_ref(v_t_990_);
lean_dec(v_x_988_);
v_a_1024_ = lean_ctor_get(v___x_1022_, 0);
v_a_1025_ = lean_ctor_get(v___x_1022_, 1);
v_isSharedCheck_1032_ = !lean_is_exclusive(v___x_1022_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1027_ = v___x_1022_;
v_isShared_1028_ = v_isSharedCheck_1032_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_a_1025_);
lean_inc(v_a_1024_);
lean_dec(v___x_1022_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1032_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v___x_1030_; 
if (v_isShared_1028_ == 0)
{
v___x_1030_ = v___x_1027_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v_a_1024_);
lean_ctor_set(v_reuseFailAlloc_1031_, 1, v_a_1025_);
v___x_1030_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
return v___x_1030_;
}
}
}
}
else
{
lean_object* v_a_1033_; lean_object* v_a_1034_; lean_object* v___x_1036_; uint8_t v_isShared_1037_; uint8_t v_isSharedCheck_1041_; 
lean_dec_ref(v___y_992_);
lean_dec_ref(v_b_991_);
lean_dec_ref(v_t_990_);
lean_dec(v_x_988_);
v_a_1033_ = lean_ctor_get(v___x_1020_, 0);
v_a_1034_ = lean_ctor_get(v___x_1020_, 1);
v_isSharedCheck_1041_ = !lean_is_exclusive(v___x_1020_);
if (v_isSharedCheck_1041_ == 0)
{
v___x_1036_ = v___x_1020_;
v_isShared_1037_ = v_isSharedCheck_1041_;
goto v_resetjp_1035_;
}
else
{
lean_inc(v_a_1034_);
lean_inc(v_a_1033_);
lean_dec(v___x_1020_);
v___x_1036_ = lean_box(0);
v_isShared_1037_ = v_isSharedCheck_1041_;
goto v_resetjp_1035_;
}
v_resetjp_1035_:
{
lean_object* v___x_1039_; 
if (v_isShared_1037_ == 0)
{
v___x_1039_ = v___x_1036_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v_a_1033_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v_a_1034_);
v___x_1039_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
return v___x_1039_;
}
}
}
}
v___jp_996_:
{
lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_999_ = l_Lean_Expr_forallE___override(v_x_988_, v_t_990_, v_b_991_, v_bi_989_);
v___x_1000_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_999_, v___y_998_);
if (lean_ptr_tag(v___x_1000_) == 0)
{
lean_object* v_a_1001_; lean_object* v_a_1002_; lean_object* v___x_1004_; uint8_t v_isShared_1005_; uint8_t v_isSharedCheck_1010_; 
v_a_1001_ = lean_ctor_get(v___x_1000_, 0);
v_a_1002_ = lean_ctor_get(v___x_1000_, 1);
v_isSharedCheck_1010_ = !lean_is_exclusive(v___x_1000_);
if (v_isSharedCheck_1010_ == 0)
{
v___x_1004_ = v___x_1000_;
v_isShared_1005_ = v_isSharedCheck_1010_;
goto v_resetjp_1003_;
}
else
{
lean_inc(v_a_1002_);
lean_inc(v_a_1001_);
lean_dec(v___x_1000_);
v___x_1004_ = lean_box(0);
v_isShared_1005_ = v_isSharedCheck_1010_;
goto v_resetjp_1003_;
}
v_resetjp_1003_:
{
lean_object* v___x_1006_; lean_object* v___x_1008_; 
v___x_1006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1006_, 0, v_a_1001_);
lean_ctor_set(v___x_1006_, 1, v___y_997_);
if (v_isShared_1005_ == 0)
{
lean_ctor_set(v___x_1004_, 0, v___x_1006_);
v___x_1008_ = v___x_1004_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v___x_1006_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v_a_1002_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
}
}
}
else
{
lean_object* v_a_1011_; lean_object* v_a_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1019_; 
lean_dec_ref(v___y_997_);
v_a_1011_ = lean_ctor_get(v___x_1000_, 0);
v_a_1012_ = lean_ctor_get(v___x_1000_, 1);
v_isSharedCheck_1019_ = !lean_is_exclusive(v___x_1000_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_1014_ = v___x_1000_;
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_a_1012_);
lean_inc(v_a_1011_);
lean_dec(v___x_1000_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1017_; 
if (v_isShared_1015_ == 0)
{
v___x_1017_ = v___x_1014_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_a_1011_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v_a_1012_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
return v___x_1017_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3___boxed(lean_object* v_x_1042_, lean_object* v_bi_1043_, lean_object* v_t_1044_, lean_object* v_b_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_){
_start:
{
uint8_t v_bi_boxed_1050_; uint8_t v___y_21938__boxed_1051_; lean_object* v_res_1052_; 
v_bi_boxed_1050_ = lean_unbox(v_bi_1043_);
v___y_21938__boxed_1051_ = lean_unbox(v___y_1047_);
v_res_1052_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3(v_x_1042_, v_bi_boxed_1050_, v_t_1044_, v_b_1045_, v___y_1046_, v___y_21938__boxed_1051_, v___y_1048_, v___y_1049_);
lean_dec_ref(v___y_1048_);
return v_res_1052_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1056_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_1057_ = lean_unsigned_to_nat(67u);
v___x_1058_ = lean_unsigned_to_nat(35u);
v___x_1059_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__1));
v___x_1060_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__0));
v___x_1061_ = l_mkPanicMessageWithDecl(v___x_1060_, v___x_1059_, v___x_1058_, v___x_1057_, v___x_1056_);
return v___x_1061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0(lean_object* v___x_1062_, lean_object* v___x_1063_, lean_object* v_e_1064_, lean_object* v_offset_1065_, lean_object* v_a_1066_, uint8_t v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_){
_start:
{
switch(lean_ptr_tag(v_e_1064_))
{
case 5:
{
lean_object* v_fn_1070_; lean_object* v_arg_1071_; lean_object* v___x_1072_; 
v_fn_1070_ = lean_ctor_get(v_e_1064_, 0);
v_arg_1071_ = lean_ctor_get(v_e_1064_, 1);
lean_inc(v_offset_1065_);
lean_inc_ref(v_fn_1070_);
v___x_1072_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1062_, v___x_1063_, v_fn_1070_, v_offset_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
if (lean_ptr_tag(v___x_1072_) == 0)
{
lean_object* v_a_1073_; lean_object* v_a_1074_; lean_object* v_fst_1075_; lean_object* v_snd_1076_; lean_object* v___x_1077_; 
v_a_1073_ = lean_ctor_get(v___x_1072_, 0);
lean_inc(v_a_1073_);
v_a_1074_ = lean_ctor_get(v___x_1072_, 1);
lean_inc(v_a_1074_);
lean_dec_ref_known(v___x_1072_, 2);
v_fst_1075_ = lean_ctor_get(v_a_1073_, 0);
lean_inc(v_fst_1075_);
v_snd_1076_ = lean_ctor_get(v_a_1073_, 1);
lean_inc(v_snd_1076_);
lean_dec(v_a_1073_);
lean_inc_ref(v_arg_1071_);
v___x_1077_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1062_, v___x_1063_, v_arg_1071_, v_offset_1065_, v_snd_1076_, v_a_1067_, v_a_1068_, v_a_1074_);
if (lean_ptr_tag(v___x_1077_) == 0)
{
lean_object* v_a_1078_; lean_object* v_a_1079_; lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1103_; 
v_a_1078_ = lean_ctor_get(v___x_1077_, 0);
v_a_1079_ = lean_ctor_get(v___x_1077_, 1);
v_isSharedCheck_1103_ = !lean_is_exclusive(v___x_1077_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1081_ = v___x_1077_;
v_isShared_1082_ = v_isSharedCheck_1103_;
goto v_resetjp_1080_;
}
else
{
lean_inc(v_a_1079_);
lean_inc(v_a_1078_);
lean_dec(v___x_1077_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1103_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
lean_object* v_fst_1083_; lean_object* v_snd_1084_; lean_object* v___x_1086_; uint8_t v_isShared_1087_; uint8_t v_isSharedCheck_1102_; 
v_fst_1083_ = lean_ctor_get(v_a_1078_, 0);
v_snd_1084_ = lean_ctor_get(v_a_1078_, 1);
v_isSharedCheck_1102_ = !lean_is_exclusive(v_a_1078_);
if (v_isSharedCheck_1102_ == 0)
{
v___x_1086_ = v_a_1078_;
v_isShared_1087_ = v_isSharedCheck_1102_;
goto v_resetjp_1085_;
}
else
{
lean_inc(v_snd_1084_);
lean_inc(v_fst_1083_);
lean_dec(v_a_1078_);
v___x_1086_ = lean_box(0);
v_isShared_1087_ = v_isSharedCheck_1102_;
goto v_resetjp_1085_;
}
v_resetjp_1085_:
{
size_t v___x_1088_; size_t v___x_1089_; uint8_t v___x_1090_; 
v___x_1088_ = lean_ptr_addr(v_fn_1070_);
v___x_1089_ = lean_ptr_addr(v_fst_1075_);
v___x_1090_ = lean_usize_dec_eq(v___x_1088_, v___x_1089_);
if (v___x_1090_ == 0)
{
lean_object* v___x_1091_; 
lean_del_object(v___x_1086_);
lean_del_object(v___x_1081_);
lean_dec_ref_known(v_e_1064_, 2);
v___x_1091_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1(v_fst_1075_, v_fst_1083_, v_snd_1084_, v_a_1067_, v_a_1068_, v_a_1079_);
return v___x_1091_;
}
else
{
size_t v___x_1092_; size_t v___x_1093_; uint8_t v___x_1094_; 
v___x_1092_ = lean_ptr_addr(v_arg_1071_);
v___x_1093_ = lean_ptr_addr(v_fst_1083_);
v___x_1094_ = lean_usize_dec_eq(v___x_1092_, v___x_1093_);
if (v___x_1094_ == 0)
{
lean_object* v___x_1095_; 
lean_del_object(v___x_1086_);
lean_del_object(v___x_1081_);
lean_dec_ref_known(v_e_1064_, 2);
v___x_1095_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1(v_fst_1075_, v_fst_1083_, v_snd_1084_, v_a_1067_, v_a_1068_, v_a_1079_);
return v___x_1095_;
}
else
{
lean_object* v___x_1097_; 
lean_dec(v_fst_1083_);
lean_dec(v_fst_1075_);
if (v_isShared_1087_ == 0)
{
lean_ctor_set(v___x_1086_, 0, v_e_1064_);
v___x_1097_ = v___x_1086_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v_e_1064_);
lean_ctor_set(v_reuseFailAlloc_1101_, 1, v_snd_1084_);
v___x_1097_ = v_reuseFailAlloc_1101_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
lean_object* v___x_1099_; 
if (v_isShared_1082_ == 0)
{
lean_ctor_set(v___x_1081_, 0, v___x_1097_);
v___x_1099_ = v___x_1081_;
goto v_reusejp_1098_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v___x_1097_);
lean_ctor_set(v_reuseFailAlloc_1100_, 1, v_a_1079_);
v___x_1099_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1098_;
}
v_reusejp_1098_:
{
return v___x_1099_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1075_);
lean_dec_ref_known(v_e_1064_, 2);
return v___x_1077_;
}
}
else
{
lean_dec_ref_known(v_e_1064_, 2);
lean_dec(v_offset_1065_);
return v___x_1072_;
}
}
case 6:
{
lean_object* v_binderName_1104_; lean_object* v_binderType_1105_; lean_object* v_body_1106_; uint8_t v_binderInfo_1107_; lean_object* v___x_1108_; 
v_binderName_1104_ = lean_ctor_get(v_e_1064_, 0);
v_binderType_1105_ = lean_ctor_get(v_e_1064_, 1);
v_body_1106_ = lean_ctor_get(v_e_1064_, 2);
v_binderInfo_1107_ = lean_ctor_get_uint8(v_e_1064_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1065_);
lean_inc_ref(v_binderType_1105_);
v___x_1108_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1062_, v___x_1063_, v_binderType_1105_, v_offset_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
if (lean_ptr_tag(v___x_1108_) == 0)
{
lean_object* v_a_1109_; lean_object* v_a_1110_; lean_object* v_fst_1111_; lean_object* v_snd_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; 
v_a_1109_ = lean_ctor_get(v___x_1108_, 0);
lean_inc(v_a_1109_);
v_a_1110_ = lean_ctor_get(v___x_1108_, 1);
lean_inc(v_a_1110_);
lean_dec_ref_known(v___x_1108_, 2);
v_fst_1111_ = lean_ctor_get(v_a_1109_, 0);
lean_inc(v_fst_1111_);
v_snd_1112_ = lean_ctor_get(v_a_1109_, 1);
lean_inc(v_snd_1112_);
lean_dec(v_a_1109_);
v___x_1113_ = lean_unsigned_to_nat(1u);
v___x_1114_ = lean_nat_add(v_offset_1065_, v___x_1113_);
lean_dec(v_offset_1065_);
lean_inc_ref(v_body_1106_);
v___x_1115_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1062_, v___x_1063_, v_body_1106_, v___x_1114_, v_snd_1112_, v_a_1067_, v_a_1068_, v_a_1110_);
if (lean_ptr_tag(v___x_1115_) == 0)
{
lean_object* v_a_1116_; lean_object* v_a_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1141_; 
v_a_1116_ = lean_ctor_get(v___x_1115_, 0);
v_a_1117_ = lean_ctor_get(v___x_1115_, 1);
v_isSharedCheck_1141_ = !lean_is_exclusive(v___x_1115_);
if (v_isSharedCheck_1141_ == 0)
{
v___x_1119_ = v___x_1115_;
v_isShared_1120_ = v_isSharedCheck_1141_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_a_1117_);
lean_inc(v_a_1116_);
lean_dec(v___x_1115_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1141_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v_fst_1121_; lean_object* v_snd_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1140_; 
v_fst_1121_ = lean_ctor_get(v_a_1116_, 0);
v_snd_1122_ = lean_ctor_get(v_a_1116_, 1);
v_isSharedCheck_1140_ = !lean_is_exclusive(v_a_1116_);
if (v_isSharedCheck_1140_ == 0)
{
v___x_1124_ = v_a_1116_;
v_isShared_1125_ = v_isSharedCheck_1140_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_snd_1122_);
lean_inc(v_fst_1121_);
lean_dec(v_a_1116_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1140_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
size_t v___x_1126_; size_t v___x_1127_; uint8_t v___x_1128_; 
v___x_1126_ = lean_ptr_addr(v_binderType_1105_);
v___x_1127_ = lean_ptr_addr(v_fst_1111_);
v___x_1128_ = lean_usize_dec_eq(v___x_1126_, v___x_1127_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; 
lean_inc(v_binderName_1104_);
lean_del_object(v___x_1124_);
lean_del_object(v___x_1119_);
lean_dec_ref_known(v_e_1064_, 3);
v___x_1129_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2(v_binderName_1104_, v_binderInfo_1107_, v_fst_1111_, v_fst_1121_, v_snd_1122_, v_a_1067_, v_a_1068_, v_a_1117_);
return v___x_1129_;
}
else
{
size_t v___x_1130_; size_t v___x_1131_; uint8_t v___x_1132_; 
v___x_1130_ = lean_ptr_addr(v_body_1106_);
v___x_1131_ = lean_ptr_addr(v_fst_1121_);
v___x_1132_ = lean_usize_dec_eq(v___x_1130_, v___x_1131_);
if (v___x_1132_ == 0)
{
lean_object* v___x_1133_; 
lean_inc(v_binderName_1104_);
lean_del_object(v___x_1124_);
lean_del_object(v___x_1119_);
lean_dec_ref_known(v_e_1064_, 3);
v___x_1133_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2(v_binderName_1104_, v_binderInfo_1107_, v_fst_1111_, v_fst_1121_, v_snd_1122_, v_a_1067_, v_a_1068_, v_a_1117_);
return v___x_1133_;
}
else
{
lean_object* v___x_1135_; 
lean_dec(v_fst_1121_);
lean_dec(v_fst_1111_);
if (v_isShared_1125_ == 0)
{
lean_ctor_set(v___x_1124_, 0, v_e_1064_);
v___x_1135_ = v___x_1124_;
goto v_reusejp_1134_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v_e_1064_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v_snd_1122_);
v___x_1135_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1134_;
}
v_reusejp_1134_:
{
lean_object* v___x_1137_; 
if (v_isShared_1120_ == 0)
{
lean_ctor_set(v___x_1119_, 0, v___x_1135_);
v___x_1137_ = v___x_1119_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1138_; 
v_reuseFailAlloc_1138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1138_, 0, v___x_1135_);
lean_ctor_set(v_reuseFailAlloc_1138_, 1, v_a_1117_);
v___x_1137_ = v_reuseFailAlloc_1138_;
goto v_reusejp_1136_;
}
v_reusejp_1136_:
{
return v___x_1137_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1111_);
lean_dec_ref_known(v_e_1064_, 3);
return v___x_1115_;
}
}
else
{
lean_dec_ref_known(v_e_1064_, 3);
lean_dec(v_offset_1065_);
return v___x_1108_;
}
}
case 7:
{
lean_object* v_binderName_1142_; lean_object* v_binderType_1143_; lean_object* v_body_1144_; uint8_t v_binderInfo_1145_; lean_object* v___x_1146_; 
v_binderName_1142_ = lean_ctor_get(v_e_1064_, 0);
v_binderType_1143_ = lean_ctor_get(v_e_1064_, 1);
v_body_1144_ = lean_ctor_get(v_e_1064_, 2);
v_binderInfo_1145_ = lean_ctor_get_uint8(v_e_1064_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1065_);
lean_inc_ref(v_binderType_1143_);
v___x_1146_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1062_, v___x_1063_, v_binderType_1143_, v_offset_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
if (lean_ptr_tag(v___x_1146_) == 0)
{
lean_object* v_a_1147_; lean_object* v_a_1148_; lean_object* v_fst_1149_; lean_object* v_snd_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; 
v_a_1147_ = lean_ctor_get(v___x_1146_, 0);
lean_inc(v_a_1147_);
v_a_1148_ = lean_ctor_get(v___x_1146_, 1);
lean_inc(v_a_1148_);
lean_dec_ref_known(v___x_1146_, 2);
v_fst_1149_ = lean_ctor_get(v_a_1147_, 0);
lean_inc(v_fst_1149_);
v_snd_1150_ = lean_ctor_get(v_a_1147_, 1);
lean_inc(v_snd_1150_);
lean_dec(v_a_1147_);
v___x_1151_ = lean_unsigned_to_nat(1u);
v___x_1152_ = lean_nat_add(v_offset_1065_, v___x_1151_);
lean_dec(v_offset_1065_);
lean_inc_ref(v_body_1144_);
v___x_1153_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1062_, v___x_1063_, v_body_1144_, v___x_1152_, v_snd_1150_, v_a_1067_, v_a_1068_, v_a_1148_);
if (lean_ptr_tag(v___x_1153_) == 0)
{
lean_object* v_a_1154_; lean_object* v_a_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1179_; 
v_a_1154_ = lean_ctor_get(v___x_1153_, 0);
v_a_1155_ = lean_ctor_get(v___x_1153_, 1);
v_isSharedCheck_1179_ = !lean_is_exclusive(v___x_1153_);
if (v_isSharedCheck_1179_ == 0)
{
v___x_1157_ = v___x_1153_;
v_isShared_1158_ = v_isSharedCheck_1179_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_a_1155_);
lean_inc(v_a_1154_);
lean_dec(v___x_1153_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1179_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v_fst_1159_; lean_object* v_snd_1160_; lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1178_; 
v_fst_1159_ = lean_ctor_get(v_a_1154_, 0);
v_snd_1160_ = lean_ctor_get(v_a_1154_, 1);
v_isSharedCheck_1178_ = !lean_is_exclusive(v_a_1154_);
if (v_isSharedCheck_1178_ == 0)
{
v___x_1162_ = v_a_1154_;
v_isShared_1163_ = v_isSharedCheck_1178_;
goto v_resetjp_1161_;
}
else
{
lean_inc(v_snd_1160_);
lean_inc(v_fst_1159_);
lean_dec(v_a_1154_);
v___x_1162_ = lean_box(0);
v_isShared_1163_ = v_isSharedCheck_1178_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
size_t v___x_1164_; size_t v___x_1165_; uint8_t v___x_1166_; 
v___x_1164_ = lean_ptr_addr(v_binderType_1143_);
v___x_1165_ = lean_ptr_addr(v_fst_1149_);
v___x_1166_ = lean_usize_dec_eq(v___x_1164_, v___x_1165_);
if (v___x_1166_ == 0)
{
lean_object* v___x_1167_; 
lean_inc(v_binderName_1142_);
lean_del_object(v___x_1162_);
lean_del_object(v___x_1157_);
lean_dec_ref_known(v_e_1064_, 3);
v___x_1167_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3(v_binderName_1142_, v_binderInfo_1145_, v_fst_1149_, v_fst_1159_, v_snd_1160_, v_a_1067_, v_a_1068_, v_a_1155_);
return v___x_1167_;
}
else
{
size_t v___x_1168_; size_t v___x_1169_; uint8_t v___x_1170_; 
v___x_1168_ = lean_ptr_addr(v_body_1144_);
v___x_1169_ = lean_ptr_addr(v_fst_1159_);
v___x_1170_ = lean_usize_dec_eq(v___x_1168_, v___x_1169_);
if (v___x_1170_ == 0)
{
lean_object* v___x_1171_; 
lean_inc(v_binderName_1142_);
lean_del_object(v___x_1162_);
lean_del_object(v___x_1157_);
lean_dec_ref_known(v_e_1064_, 3);
v___x_1171_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3(v_binderName_1142_, v_binderInfo_1145_, v_fst_1149_, v_fst_1159_, v_snd_1160_, v_a_1067_, v_a_1068_, v_a_1155_);
return v___x_1171_;
}
else
{
lean_object* v___x_1173_; 
lean_dec(v_fst_1159_);
lean_dec(v_fst_1149_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 0, v_e_1064_);
v___x_1173_ = v___x_1162_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v_e_1064_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v_snd_1160_);
v___x_1173_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
lean_object* v___x_1175_; 
if (v_isShared_1158_ == 0)
{
lean_ctor_set(v___x_1157_, 0, v___x_1173_);
v___x_1175_ = v___x_1157_;
goto v_reusejp_1174_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v___x_1173_);
lean_ctor_set(v_reuseFailAlloc_1176_, 1, v_a_1155_);
v___x_1175_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1174_;
}
v_reusejp_1174_:
{
return v___x_1175_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1149_);
lean_dec_ref_known(v_e_1064_, 3);
return v___x_1153_;
}
}
else
{
lean_dec_ref_known(v_e_1064_, 3);
lean_dec(v_offset_1065_);
return v___x_1146_;
}
}
case 8:
{
lean_object* v_declName_1180_; lean_object* v_type_1181_; lean_object* v_value_1182_; lean_object* v_body_1183_; uint8_t v_nondep_1184_; lean_object* v___x_1185_; 
v_declName_1180_ = lean_ctor_get(v_e_1064_, 0);
v_type_1181_ = lean_ctor_get(v_e_1064_, 1);
v_value_1182_ = lean_ctor_get(v_e_1064_, 2);
v_body_1183_ = lean_ctor_get(v_e_1064_, 3);
v_nondep_1184_ = lean_ctor_get_uint8(v_e_1064_, sizeof(void*)*4 + 8);
lean_inc(v_offset_1065_);
lean_inc_ref(v_type_1181_);
v___x_1185_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1062_, v___x_1063_, v_type_1181_, v_offset_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
if (lean_ptr_tag(v___x_1185_) == 0)
{
lean_object* v_a_1186_; lean_object* v_a_1187_; lean_object* v_fst_1188_; lean_object* v_snd_1189_; lean_object* v___x_1190_; 
v_a_1186_ = lean_ctor_get(v___x_1185_, 0);
lean_inc(v_a_1186_);
v_a_1187_ = lean_ctor_get(v___x_1185_, 1);
lean_inc(v_a_1187_);
lean_dec_ref_known(v___x_1185_, 2);
v_fst_1188_ = lean_ctor_get(v_a_1186_, 0);
lean_inc(v_fst_1188_);
v_snd_1189_ = lean_ctor_get(v_a_1186_, 1);
lean_inc(v_snd_1189_);
lean_dec(v_a_1186_);
lean_inc(v_offset_1065_);
lean_inc_ref(v_value_1182_);
v___x_1190_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1062_, v___x_1063_, v_value_1182_, v_offset_1065_, v_snd_1189_, v_a_1067_, v_a_1068_, v_a_1187_);
if (lean_ptr_tag(v___x_1190_) == 0)
{
lean_object* v_a_1191_; lean_object* v_a_1192_; lean_object* v_fst_1193_; lean_object* v_snd_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; 
v_a_1191_ = lean_ctor_get(v___x_1190_, 0);
lean_inc(v_a_1191_);
v_a_1192_ = lean_ctor_get(v___x_1190_, 1);
lean_inc(v_a_1192_);
lean_dec_ref_known(v___x_1190_, 2);
v_fst_1193_ = lean_ctor_get(v_a_1191_, 0);
lean_inc(v_fst_1193_);
v_snd_1194_ = lean_ctor_get(v_a_1191_, 1);
lean_inc(v_snd_1194_);
lean_dec(v_a_1191_);
v___x_1195_ = lean_unsigned_to_nat(1u);
v___x_1196_ = lean_nat_add(v_offset_1065_, v___x_1195_);
lean_dec(v_offset_1065_);
lean_inc_ref(v_body_1183_);
v___x_1197_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1062_, v___x_1063_, v_body_1183_, v___x_1196_, v_snd_1194_, v_a_1067_, v_a_1068_, v_a_1192_);
if (lean_ptr_tag(v___x_1197_) == 0)
{
lean_object* v_a_1198_; lean_object* v_a_1199_; lean_object* v___x_1201_; uint8_t v_isShared_1202_; uint8_t v_isSharedCheck_1227_; 
v_a_1198_ = lean_ctor_get(v___x_1197_, 0);
v_a_1199_ = lean_ctor_get(v___x_1197_, 1);
v_isSharedCheck_1227_ = !lean_is_exclusive(v___x_1197_);
if (v_isSharedCheck_1227_ == 0)
{
v___x_1201_ = v___x_1197_;
v_isShared_1202_ = v_isSharedCheck_1227_;
goto v_resetjp_1200_;
}
else
{
lean_inc(v_a_1199_);
lean_inc(v_a_1198_);
lean_dec(v___x_1197_);
v___x_1201_ = lean_box(0);
v_isShared_1202_ = v_isSharedCheck_1227_;
goto v_resetjp_1200_;
}
v_resetjp_1200_:
{
lean_object* v_fst_1203_; lean_object* v_snd_1204_; lean_object* v___x_1206_; uint8_t v_isShared_1207_; uint8_t v_isSharedCheck_1226_; 
v_fst_1203_ = lean_ctor_get(v_a_1198_, 0);
v_snd_1204_ = lean_ctor_get(v_a_1198_, 1);
v_isSharedCheck_1226_ = !lean_is_exclusive(v_a_1198_);
if (v_isSharedCheck_1226_ == 0)
{
v___x_1206_ = v_a_1198_;
v_isShared_1207_ = v_isSharedCheck_1226_;
goto v_resetjp_1205_;
}
else
{
lean_inc(v_snd_1204_);
lean_inc(v_fst_1203_);
lean_dec(v_a_1198_);
v___x_1206_ = lean_box(0);
v_isShared_1207_ = v_isSharedCheck_1226_;
goto v_resetjp_1205_;
}
v_resetjp_1205_:
{
size_t v___x_1208_; size_t v___x_1209_; uint8_t v___x_1210_; 
v___x_1208_ = lean_ptr_addr(v_type_1181_);
v___x_1209_ = lean_ptr_addr(v_fst_1188_);
v___x_1210_ = lean_usize_dec_eq(v___x_1208_, v___x_1209_);
if (v___x_1210_ == 0)
{
lean_object* v___x_1211_; 
lean_inc(v_declName_1180_);
lean_del_object(v___x_1206_);
lean_del_object(v___x_1201_);
lean_dec_ref_known(v_e_1064_, 4);
v___x_1211_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4(v_declName_1180_, v_fst_1188_, v_fst_1193_, v_fst_1203_, v_nondep_1184_, v_snd_1204_, v_a_1067_, v_a_1068_, v_a_1199_);
return v___x_1211_;
}
else
{
size_t v___x_1212_; size_t v___x_1213_; uint8_t v___x_1214_; 
v___x_1212_ = lean_ptr_addr(v_value_1182_);
v___x_1213_ = lean_ptr_addr(v_fst_1193_);
v___x_1214_ = lean_usize_dec_eq(v___x_1212_, v___x_1213_);
if (v___x_1214_ == 0)
{
lean_object* v___x_1215_; 
lean_inc(v_declName_1180_);
lean_del_object(v___x_1206_);
lean_del_object(v___x_1201_);
lean_dec_ref_known(v_e_1064_, 4);
v___x_1215_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4(v_declName_1180_, v_fst_1188_, v_fst_1193_, v_fst_1203_, v_nondep_1184_, v_snd_1204_, v_a_1067_, v_a_1068_, v_a_1199_);
return v___x_1215_;
}
else
{
size_t v___x_1216_; size_t v___x_1217_; uint8_t v___x_1218_; 
v___x_1216_ = lean_ptr_addr(v_body_1183_);
v___x_1217_ = lean_ptr_addr(v_fst_1203_);
v___x_1218_ = lean_usize_dec_eq(v___x_1216_, v___x_1217_);
if (v___x_1218_ == 0)
{
lean_object* v___x_1219_; 
lean_inc(v_declName_1180_);
lean_del_object(v___x_1206_);
lean_del_object(v___x_1201_);
lean_dec_ref_known(v_e_1064_, 4);
v___x_1219_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4(v_declName_1180_, v_fst_1188_, v_fst_1193_, v_fst_1203_, v_nondep_1184_, v_snd_1204_, v_a_1067_, v_a_1068_, v_a_1199_);
return v___x_1219_;
}
else
{
lean_object* v___x_1221_; 
lean_dec(v_fst_1203_);
lean_dec(v_fst_1193_);
lean_dec(v_fst_1188_);
if (v_isShared_1207_ == 0)
{
lean_ctor_set(v___x_1206_, 0, v_e_1064_);
v___x_1221_ = v___x_1206_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v_e_1064_);
lean_ctor_set(v_reuseFailAlloc_1225_, 1, v_snd_1204_);
v___x_1221_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
lean_object* v___x_1223_; 
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 0, v___x_1221_);
v___x_1223_ = v___x_1201_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v___x_1221_);
lean_ctor_set(v_reuseFailAlloc_1224_, 1, v_a_1199_);
v___x_1223_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
return v___x_1223_;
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
lean_dec(v_fst_1193_);
lean_dec(v_fst_1188_);
lean_dec_ref_known(v_e_1064_, 4);
return v___x_1197_;
}
}
else
{
lean_dec(v_fst_1188_);
lean_dec_ref_known(v_e_1064_, 4);
lean_dec(v_offset_1065_);
return v___x_1190_;
}
}
else
{
lean_dec_ref_known(v_e_1064_, 4);
lean_dec(v_offset_1065_);
return v___x_1185_;
}
}
case 10:
{
lean_object* v_data_1228_; lean_object* v_expr_1229_; lean_object* v___x_1230_; 
v_data_1228_ = lean_ctor_get(v_e_1064_, 0);
v_expr_1229_ = lean_ctor_get(v_e_1064_, 1);
lean_inc_ref(v_expr_1229_);
v___x_1230_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1062_, v___x_1063_, v_expr_1229_, v_offset_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
if (lean_ptr_tag(v___x_1230_) == 0)
{
lean_object* v_a_1231_; lean_object* v_a_1232_; lean_object* v___x_1234_; uint8_t v_isShared_1235_; uint8_t v_isSharedCheck_1252_; 
v_a_1231_ = lean_ctor_get(v___x_1230_, 0);
v_a_1232_ = lean_ctor_get(v___x_1230_, 1);
v_isSharedCheck_1252_ = !lean_is_exclusive(v___x_1230_);
if (v_isSharedCheck_1252_ == 0)
{
v___x_1234_ = v___x_1230_;
v_isShared_1235_ = v_isSharedCheck_1252_;
goto v_resetjp_1233_;
}
else
{
lean_inc(v_a_1232_);
lean_inc(v_a_1231_);
lean_dec(v___x_1230_);
v___x_1234_ = lean_box(0);
v_isShared_1235_ = v_isSharedCheck_1252_;
goto v_resetjp_1233_;
}
v_resetjp_1233_:
{
lean_object* v_fst_1236_; lean_object* v_snd_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1251_; 
v_fst_1236_ = lean_ctor_get(v_a_1231_, 0);
v_snd_1237_ = lean_ctor_get(v_a_1231_, 1);
v_isSharedCheck_1251_ = !lean_is_exclusive(v_a_1231_);
if (v_isSharedCheck_1251_ == 0)
{
v___x_1239_ = v_a_1231_;
v_isShared_1240_ = v_isSharedCheck_1251_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_snd_1237_);
lean_inc(v_fst_1236_);
lean_dec(v_a_1231_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1251_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
size_t v___x_1241_; size_t v___x_1242_; uint8_t v___x_1243_; 
v___x_1241_ = lean_ptr_addr(v_expr_1229_);
v___x_1242_ = lean_ptr_addr(v_fst_1236_);
v___x_1243_ = lean_usize_dec_eq(v___x_1241_, v___x_1242_);
if (v___x_1243_ == 0)
{
lean_object* v___x_1244_; 
lean_inc(v_data_1228_);
lean_del_object(v___x_1239_);
lean_del_object(v___x_1234_);
lean_dec_ref_known(v_e_1064_, 2);
v___x_1244_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__5(v_data_1228_, v_fst_1236_, v_snd_1237_, v_a_1067_, v_a_1068_, v_a_1232_);
return v___x_1244_;
}
else
{
lean_object* v___x_1246_; 
lean_dec(v_fst_1236_);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 0, v_e_1064_);
v___x_1246_ = v___x_1239_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v_e_1064_);
lean_ctor_set(v_reuseFailAlloc_1250_, 1, v_snd_1237_);
v___x_1246_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
lean_object* v___x_1248_; 
if (v_isShared_1235_ == 0)
{
lean_ctor_set(v___x_1234_, 0, v___x_1246_);
v___x_1248_ = v___x_1234_;
goto v_reusejp_1247_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v___x_1246_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_a_1232_);
v___x_1248_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1247_;
}
v_reusejp_1247_:
{
return v___x_1248_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1064_, 2);
return v___x_1230_;
}
}
case 11:
{
lean_object* v_typeName_1253_; lean_object* v_idx_1254_; lean_object* v_struct_1255_; lean_object* v___x_1256_; 
v_typeName_1253_ = lean_ctor_get(v_e_1064_, 0);
v_idx_1254_ = lean_ctor_get(v_e_1064_, 1);
v_struct_1255_ = lean_ctor_get(v_e_1064_, 2);
lean_inc_ref(v_struct_1255_);
v___x_1256_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1062_, v___x_1063_, v_struct_1255_, v_offset_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
if (lean_ptr_tag(v___x_1256_) == 0)
{
lean_object* v_a_1257_; lean_object* v_a_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1278_; 
v_a_1257_ = lean_ctor_get(v___x_1256_, 0);
v_a_1258_ = lean_ctor_get(v___x_1256_, 1);
v_isSharedCheck_1278_ = !lean_is_exclusive(v___x_1256_);
if (v_isSharedCheck_1278_ == 0)
{
v___x_1260_ = v___x_1256_;
v_isShared_1261_ = v_isSharedCheck_1278_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_a_1258_);
lean_inc(v_a_1257_);
lean_dec(v___x_1256_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1278_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
lean_object* v_fst_1262_; lean_object* v_snd_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1277_; 
v_fst_1262_ = lean_ctor_get(v_a_1257_, 0);
v_snd_1263_ = lean_ctor_get(v_a_1257_, 1);
v_isSharedCheck_1277_ = !lean_is_exclusive(v_a_1257_);
if (v_isSharedCheck_1277_ == 0)
{
v___x_1265_ = v_a_1257_;
v_isShared_1266_ = v_isSharedCheck_1277_;
goto v_resetjp_1264_;
}
else
{
lean_inc(v_snd_1263_);
lean_inc(v_fst_1262_);
lean_dec(v_a_1257_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1277_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
size_t v___x_1267_; size_t v___x_1268_; uint8_t v___x_1269_; 
v___x_1267_ = lean_ptr_addr(v_struct_1255_);
v___x_1268_ = lean_ptr_addr(v_fst_1262_);
v___x_1269_ = lean_usize_dec_eq(v___x_1267_, v___x_1268_);
if (v___x_1269_ == 0)
{
lean_object* v___x_1270_; 
lean_inc(v_idx_1254_);
lean_inc(v_typeName_1253_);
lean_del_object(v___x_1265_);
lean_del_object(v___x_1260_);
lean_dec_ref_known(v_e_1064_, 3);
v___x_1270_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__6(v_typeName_1253_, v_idx_1254_, v_fst_1262_, v_snd_1263_, v_a_1067_, v_a_1068_, v_a_1258_);
return v___x_1270_;
}
else
{
lean_object* v___x_1272_; 
lean_dec(v_fst_1262_);
if (v_isShared_1266_ == 0)
{
lean_ctor_set(v___x_1265_, 0, v_e_1064_);
v___x_1272_ = v___x_1265_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v_e_1064_);
lean_ctor_set(v_reuseFailAlloc_1276_, 1, v_snd_1263_);
v___x_1272_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
lean_object* v___x_1274_; 
if (v_isShared_1261_ == 0)
{
lean_ctor_set(v___x_1260_, 0, v___x_1272_);
v___x_1274_ = v___x_1260_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v___x_1272_);
lean_ctor_set(v_reuseFailAlloc_1275_, 1, v_a_1258_);
v___x_1274_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
return v___x_1274_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1064_, 3);
return v___x_1256_;
}
}
default: 
{
lean_object* v___x_1279_; lean_object* v___x_1280_; 
lean_dec(v_offset_1065_);
lean_dec_ref(v_e_1064_);
v___x_1279_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__3, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__3_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__3);
v___x_1280_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7(v___x_1279_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
return v___x_1280_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(lean_object* v___x_1281_, lean_object* v___x_1282_, lean_object* v_e_1283_, lean_object* v_offset_1284_, lean_object* v_a_1285_, uint8_t v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_){
_start:
{
lean_object* v_key_1289_; lean_object* v___x_1290_; 
lean_inc(v_offset_1284_);
lean_inc_ref(v_e_1283_);
v_key_1289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_1289_, 0, v_e_1283_);
lean_ctor_set(v_key_1289_, 1, v_offset_1284_);
v___x_1290_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg(v_a_1285_, v_key_1289_);
if (lean_obj_tag(v___x_1290_) == 1)
{
lean_object* v_val_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; 
lean_dec_ref_known(v_key_1289_, 2);
lean_dec(v_offset_1284_);
lean_dec_ref(v_e_1283_);
v_val_1291_ = lean_ctor_get(v___x_1290_, 0);
lean_inc(v_val_1291_);
lean_dec_ref_known(v___x_1290_, 1);
v___x_1292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1292_, 0, v_val_1291_);
lean_ctor_set(v___x_1292_, 1, v_a_1285_);
v___x_1293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
lean_ctor_set(v___x_1293_, 1, v_a_1288_);
return v___x_1293_;
}
else
{
lean_dec(v___x_1290_);
switch(lean_ptr_tag(v_e_1283_))
{
case 0:
{
lean_object* v_deBruijnIndex_1294_; uint8_t v___x_1295_; 
v_deBruijnIndex_1294_ = lean_ctor_get(v_e_1283_, 0);
v___x_1295_ = lean_nat_dec_le(v_offset_1284_, v_deBruijnIndex_1294_);
if (v___x_1295_ == 0)
{
lean_object* v___x_1296_; 
lean_dec(v_offset_1284_);
v___x_1296_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1296_;
}
else
{
lean_object* v_size_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; uint8_t v___x_1303_; 
lean_inc(v_deBruijnIndex_1294_);
lean_dec_ref_known(v_e_1283_, 1);
v_size_1297_ = lean_ctor_get(v___x_1282_, 2);
v___x_1298_ = l_Lean_instInhabitedExpr;
v___x_1299_ = lean_nat_sub(v_deBruijnIndex_1294_, v_offset_1284_);
lean_dec(v_offset_1284_);
lean_dec(v_deBruijnIndex_1294_);
v___x_1300_ = lean_nat_sub(v___x_1281_, v___x_1299_);
lean_dec(v___x_1299_);
v___x_1301_ = lean_unsigned_to_nat(1u);
v___x_1302_ = lean_nat_sub(v___x_1300_, v___x_1301_);
lean_dec(v___x_1300_);
v___x_1303_ = lean_nat_dec_lt(v___x_1302_, v_size_1297_);
if (v___x_1303_ == 0)
{
lean_object* v___x_1304_; lean_object* v___x_1305_; 
lean_dec(v___x_1302_);
v___x_1304_ = l_outOfBounds___redArg(v___x_1298_);
v___x_1305_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v___x_1304_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1305_;
}
else
{
lean_object* v___x_1306_; lean_object* v___x_1307_; 
v___x_1306_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1298_, v___x_1282_, v___x_1302_);
lean_dec(v___x_1302_);
v___x_1307_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v___x_1306_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1307_;
}
}
}
case 9:
{
lean_object* v___x_1308_; 
lean_dec(v_offset_1284_);
v___x_1308_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1308_;
}
case 2:
{
lean_object* v___x_1309_; 
lean_dec(v_offset_1284_);
v___x_1309_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1309_;
}
case 1:
{
lean_object* v___x_1310_; 
lean_dec(v_offset_1284_);
v___x_1310_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1310_;
}
case 4:
{
lean_object* v___x_1311_; 
lean_dec(v_offset_1284_);
v___x_1311_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1311_;
}
case 3:
{
lean_object* v___x_1312_; 
lean_dec(v_offset_1284_);
v___x_1312_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1312_;
}
default: 
{
lean_object* v___x_1313_; uint8_t v___x_1314_; 
v___x_1313_ = l_Lean_Expr_looseBVarRange(v_e_1283_);
v___x_1314_ = lean_nat_dec_le(v___x_1313_, v_offset_1284_);
lean_dec(v___x_1313_);
if (v___x_1314_ == 0)
{
switch(lean_ptr_tag(v_e_1283_))
{
case 9:
{
lean_object* v___x_1315_; 
lean_dec(v_offset_1284_);
v___x_1315_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1315_;
}
case 2:
{
lean_object* v___x_1316_; 
lean_dec(v_offset_1284_);
v___x_1316_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1316_;
}
case 0:
{
lean_object* v___x_1317_; 
lean_dec(v_offset_1284_);
v___x_1317_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1317_;
}
case 1:
{
lean_object* v___x_1318_; 
lean_dec(v_offset_1284_);
v___x_1318_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1318_;
}
case 4:
{
lean_object* v___x_1319_; 
lean_dec(v_offset_1284_);
v___x_1319_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1319_;
}
case 3:
{
lean_object* v___x_1320_; 
lean_dec(v_offset_1284_);
v___x_1320_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1320_;
}
default: 
{
lean_object* v___x_1321_; 
v___x_1321_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0(v___x_1281_, v___x_1282_, v_e_1283_, v_offset_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
if (lean_ptr_tag(v___x_1321_) == 0)
{
lean_object* v_a_1322_; lean_object* v_a_1323_; lean_object* v_fst_1324_; lean_object* v_snd_1325_; lean_object* v___x_1326_; 
v_a_1322_ = lean_ctor_get(v___x_1321_, 0);
lean_inc(v_a_1322_);
v_a_1323_ = lean_ctor_get(v___x_1321_, 1);
lean_inc(v_a_1323_);
lean_dec_ref_known(v___x_1321_, 2);
v_fst_1324_ = lean_ctor_get(v_a_1322_, 0);
lean_inc(v_fst_1324_);
v_snd_1325_ = lean_ctor_get(v_a_1322_, 1);
lean_inc(v_snd_1325_);
lean_dec(v_a_1322_);
v___x_1326_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_fst_1324_, v_snd_1325_, v_a_1286_, v_a_1287_, v_a_1323_);
return v___x_1326_;
}
else
{
lean_dec_ref_known(v_key_1289_, 2);
return v___x_1321_;
}
}
}
}
else
{
lean_object* v___x_1327_; 
lean_dec(v_offset_1284_);
v___x_1327_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1289_, v_e_1283_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1327_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0___boxed(lean_object* v___x_1328_, lean_object* v___x_1329_, lean_object* v_e_1330_, lean_object* v_offset_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_){
_start:
{
uint8_t v_a_boxed_1336_; lean_object* v_res_1337_; 
v_a_boxed_1336_ = lean_unbox(v_a_1333_);
v_res_1337_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1328_, v___x_1329_, v_e_1330_, v_offset_1331_, v_a_1332_, v_a_boxed_1336_, v_a_1334_, v_a_1335_);
lean_dec_ref(v_a_1334_);
lean_dec_ref(v___x_1329_);
lean_dec(v___x_1328_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___boxed(lean_object* v___x_1338_, lean_object* v___x_1339_, lean_object* v_e_1340_, lean_object* v_offset_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_){
_start:
{
uint8_t v_a_boxed_1346_; lean_object* v_res_1347_; 
v_a_boxed_1346_ = lean_unbox(v_a_1343_);
v_res_1347_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0(v___x_1338_, v___x_1339_, v_e_1340_, v_offset_1341_, v_a_1342_, v_a_boxed_1346_, v_a_1344_, v_a_1345_);
lean_dec_ref(v_a_1344_);
lean_dec_ref(v___x_1339_);
lean_dec(v___x_1338_);
return v_res_1347_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1348_ = lean_box(0);
v___x_1349_ = lean_unsigned_to_nat(16u);
v___x_1350_ = lean_mk_array(v___x_1349_, v___x_1348_);
return v___x_1350_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___x_1351_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__0, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__0);
v___x_1352_ = lean_unsigned_to_nat(0u);
v___x_1353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1352_);
lean_ctor_set(v___x_1353_, 1, v___x_1351_);
return v___x_1353_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0(lean_object* v_e_1354_, lean_object* v_size_1355_, lean_object* v___x_1356_, lean_object* v_xs_1357_, uint8_t v_debug_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_){
_start:
{
lean_object* v___x_1361_; 
v___x_1361_ = lean_unsigned_to_nat(0u);
switch(lean_ptr_tag(v_e_1354_))
{
case 0:
{
lean_object* v_deBruijnIndex_1362_; uint8_t v___x_1363_; 
v_deBruijnIndex_1362_ = lean_ctor_get(v_e_1354_, 0);
v___x_1363_ = lean_nat_dec_le(v___x_1361_, v_deBruijnIndex_1362_);
if (v___x_1363_ == 0)
{
lean_object* v___x_1364_; 
v___x_1364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1364_, 0, v_e_1354_);
lean_ctor_set(v___x_1364_, 1, v___y_1360_);
return v___x_1364_;
}
else
{
lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; 
lean_inc(v_deBruijnIndex_1362_);
lean_dec_ref_known(v_e_1354_, 1);
v___x_1365_ = lean_nat_sub(v_size_1355_, v_deBruijnIndex_1362_);
lean_dec(v_deBruijnIndex_1362_);
v___x_1366_ = lean_unsigned_to_nat(1u);
v___x_1367_ = lean_nat_sub(v___x_1365_, v___x_1366_);
lean_dec(v___x_1365_);
v___x_1368_ = lean_nat_dec_lt(v___x_1367_, v_size_1355_);
if (v___x_1368_ == 0)
{
lean_object* v___x_1369_; lean_object* v___x_1370_; 
lean_dec(v___x_1367_);
v___x_1369_ = l_outOfBounds___redArg(v___x_1356_);
v___x_1370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1369_);
lean_ctor_set(v___x_1370_, 1, v___y_1360_);
return v___x_1370_;
}
else
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1371_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1356_, v_xs_1357_, v___x_1367_);
lean_dec(v___x_1367_);
v___x_1372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1371_);
lean_ctor_set(v___x_1372_, 1, v___y_1360_);
return v___x_1372_;
}
}
}
case 9:
{
lean_object* v___x_1373_; 
v___x_1373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1373_, 0, v_e_1354_);
lean_ctor_set(v___x_1373_, 1, v___y_1360_);
return v___x_1373_;
}
case 2:
{
lean_object* v___x_1374_; 
v___x_1374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1374_, 0, v_e_1354_);
lean_ctor_set(v___x_1374_, 1, v___y_1360_);
return v___x_1374_;
}
case 1:
{
lean_object* v___x_1375_; 
v___x_1375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1375_, 0, v_e_1354_);
lean_ctor_set(v___x_1375_, 1, v___y_1360_);
return v___x_1375_;
}
case 4:
{
lean_object* v___x_1376_; 
v___x_1376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1376_, 0, v_e_1354_);
lean_ctor_set(v___x_1376_, 1, v___y_1360_);
return v___x_1376_;
}
case 3:
{
lean_object* v___x_1377_; 
v___x_1377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1377_, 0, v_e_1354_);
lean_ctor_set(v___x_1377_, 1, v___y_1360_);
return v___x_1377_;
}
default: 
{
lean_object* v___x_1378_; uint8_t v___x_1379_; 
v___x_1378_ = l_Lean_Expr_looseBVarRange(v_e_1354_);
v___x_1379_ = lean_nat_dec_le(v___x_1378_, v___x_1361_);
lean_dec(v___x_1378_);
if (v___x_1379_ == 0)
{
switch(lean_ptr_tag(v_e_1354_))
{
case 9:
{
lean_object* v___x_1380_; 
v___x_1380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1380_, 0, v_e_1354_);
lean_ctor_set(v___x_1380_, 1, v___y_1360_);
return v___x_1380_;
}
case 2:
{
lean_object* v___x_1381_; 
v___x_1381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1381_, 0, v_e_1354_);
lean_ctor_set(v___x_1381_, 1, v___y_1360_);
return v___x_1381_;
}
case 0:
{
lean_object* v___x_1382_; 
v___x_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1382_, 0, v_e_1354_);
lean_ctor_set(v___x_1382_, 1, v___y_1360_);
return v___x_1382_;
}
case 1:
{
lean_object* v___x_1383_; 
v___x_1383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1383_, 0, v_e_1354_);
lean_ctor_set(v___x_1383_, 1, v___y_1360_);
return v___x_1383_;
}
case 4:
{
lean_object* v___x_1384_; 
v___x_1384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1384_, 0, v_e_1354_);
lean_ctor_set(v___x_1384_, 1, v___y_1360_);
return v___x_1384_;
}
case 3:
{
lean_object* v___x_1385_; 
v___x_1385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1385_, 0, v_e_1354_);
lean_ctor_set(v___x_1385_, 1, v___y_1360_);
return v___x_1385_;
}
default: 
{
lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1386_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__1);
v___x_1387_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0(v_size_1355_, v_xs_1357_, v_e_1354_, v___x_1361_, v___x_1386_, v_debug_1358_, v___y_1359_, v___y_1360_);
if (lean_ptr_tag(v___x_1387_) == 0)
{
lean_object* v_a_1388_; lean_object* v_a_1389_; lean_object* v___x_1391_; uint8_t v_isShared_1392_; uint8_t v_isSharedCheck_1397_; 
v_a_1388_ = lean_ctor_get(v___x_1387_, 0);
v_a_1389_ = lean_ctor_get(v___x_1387_, 1);
v_isSharedCheck_1397_ = !lean_is_exclusive(v___x_1387_);
if (v_isSharedCheck_1397_ == 0)
{
v___x_1391_ = v___x_1387_;
v_isShared_1392_ = v_isSharedCheck_1397_;
goto v_resetjp_1390_;
}
else
{
lean_inc(v_a_1389_);
lean_inc(v_a_1388_);
lean_dec(v___x_1387_);
v___x_1391_ = lean_box(0);
v_isShared_1392_ = v_isSharedCheck_1397_;
goto v_resetjp_1390_;
}
v_resetjp_1390_:
{
lean_object* v_fst_1393_; lean_object* v___x_1395_; 
v_fst_1393_ = lean_ctor_get(v_a_1388_, 0);
lean_inc(v_fst_1393_);
lean_dec(v_a_1388_);
if (v_isShared_1392_ == 0)
{
lean_ctor_set(v___x_1391_, 0, v_fst_1393_);
v___x_1395_ = v___x_1391_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v_fst_1393_);
lean_ctor_set(v_reuseFailAlloc_1396_, 1, v_a_1389_);
v___x_1395_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
return v___x_1395_;
}
}
}
else
{
lean_object* v_a_1398_; lean_object* v_a_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1406_; 
v_a_1398_ = lean_ctor_get(v___x_1387_, 0);
v_a_1399_ = lean_ctor_get(v___x_1387_, 1);
v_isSharedCheck_1406_ = !lean_is_exclusive(v___x_1387_);
if (v_isSharedCheck_1406_ == 0)
{
v___x_1401_ = v___x_1387_;
v_isShared_1402_ = v_isSharedCheck_1406_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_a_1399_);
lean_inc(v_a_1398_);
lean_dec(v___x_1387_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1406_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v___x_1404_; 
if (v_isShared_1402_ == 0)
{
v___x_1404_ = v___x_1401_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v_a_1398_);
lean_ctor_set(v_reuseFailAlloc_1405_, 1, v_a_1399_);
v___x_1404_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
return v___x_1404_;
}
}
}
}
}
}
else
{
lean_object* v___x_1407_; 
v___x_1407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1407_, 0, v_e_1354_);
lean_ctor_set(v___x_1407_, 1, v___y_1360_);
return v___x_1407_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___boxed(lean_object* v_e_1408_, lean_object* v_size_1409_, lean_object* v___x_1410_, lean_object* v_xs_1411_, lean_object* v_debug_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_){
_start:
{
uint8_t v_debug_boxed_1415_; lean_object* v_res_1416_; 
v_debug_boxed_1415_ = lean_unbox(v_debug_1412_);
v_res_1416_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0(v_e_1408_, v_size_1409_, v___x_1410_, v_xs_1411_, v_debug_boxed_1415_, v___y_1413_, v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec_ref(v_xs_1411_);
lean_dec_ref(v___x_1410_);
lean_dec(v_size_1409_);
return v_res_1416_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__2(void){
_start:
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1419_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_1420_ = lean_unsigned_to_nat(16u);
v___x_1421_ = lean_unsigned_to_nat(62u);
v___x_1422_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__1));
v___x_1423_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__0));
v___x_1424_ = l_mkPanicMessageWithDecl(v___x_1423_, v___x_1422_, v___x_1421_, v___x_1420_, v___x_1419_);
return v___x_1424_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(lean_object* v_e_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_){
_start:
{
lean_object* v_a_1436_; uint8_t v___x_1454_; 
v___x_1454_ = l_Lean_Expr_hasLooseBVars(v_e_1425_);
if (v___x_1454_ == 0)
{
uint8_t v_tag_1455_; 
v_tag_1455_ = 0;
struct lean_results_1 _res = {v_e_1425_, v_tag_1455_};
return _res;
}
else
{
lean_object* v___x_1456_; uint8_t v___x_1457_; lean_object* v___x_1458_; lean_object* v_subst_1459_; lean_object* v___x_1460_; 
v___x_1456_ = l_Lean_instInhabitedExpr;
v___x_1457_ = 0;
v___x_1458_ = lean_st_ref_get(v_a_1427_);
v_subst_1459_ = lean_ctor_get(v___x_1458_, 2);
lean_inc_ref(v_subst_1459_);
lean_dec(v___x_1458_);
v___x_1460_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_subst_1459_, v_e_1425_);
lean_dec_ref(v_subst_1459_);
if (lean_obj_tag(v___x_1460_) == 1)
{
lean_object* v_val_1461_; uint8_t v_tag_1462_; 
lean_dec_ref(v_e_1425_);
v_val_1461_ = lean_ctor_get(v___x_1460_, 0);
lean_inc(v_val_1461_);
lean_dec_ref_known(v___x_1460_, 1);
v_tag_1462_ = 0;
struct lean_results_1 _res = {v_val_1461_, v_tag_1462_};
return _res;
}
else
{
lean_object* v_xs_1463_; lean_object* v_size_1464_; lean_object* v___x_1465_; uint8_t v_debug_1466_; lean_object* v___x_1467_; lean_object* v___f_1468_; lean_object* v___x_1469_; lean_object* v_env_1470_; lean_object* v___x_1471_; lean_object* v___y_1472_; uint8_t v___y_1473_; 
lean_dec(v___x_1460_);
v_xs_1463_ = lean_ctor_get(v_a_1426_, 0);
v_size_1464_ = lean_ctor_get(v_xs_1463_, 2);
v___x_1465_ = lean_st_ref_get(v_a_1429_);
v_debug_1466_ = lean_ctor_get_uint8(v___x_1465_, sizeof(void*)*13);
lean_dec(v___x_1465_);
v___x_1467_ = lean_box(v_debug_1466_);
lean_inc_ref(v_xs_1463_);
lean_inc(v_size_1464_);
lean_inc_ref(v_e_1425_);
v___f_1468_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___boxed), 7, 5);
lean_closure_set(v___f_1468_, 0, v_e_1425_);
lean_closure_set(v___f_1468_, 1, v_size_1464_);
lean_closure_set(v___f_1468_, 2, v___x_1456_);
lean_closure_set(v___f_1468_, 3, v_xs_1463_);
lean_closure_set(v___f_1468_, 4, v___x_1467_);
v___x_1469_ = lean_st_ref_get(v_a_1433_);
v_env_1470_ = lean_ctor_get(v___x_1469_, 0);
lean_inc_ref(v_env_1470_);
lean_dec(v___x_1469_);
v___x_1471_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1471_, 0, v_env_1470_);
lean_ctor_set_uint8(v___x_1471_, sizeof(void*)*1, v___x_1457_);
lean_ctor_set_uint8(v___x_1471_, sizeof(void*)*1 + 1, v___x_1457_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_1468_, v___x_1471_, v_a_1429_);
v___y_1472_ = _res.v0;
v___y_1473_ = _res.v1;
}
if (v___y_1473_ == 0)
{
if (lean_obj_tag(v___y_1472_) == 0)
{
lean_object* v___x_1474_; lean_object* v___y_1475_; uint8_t v___y_1476_; 
lean_dec_ref_known(v___y_1472_, 1);
v___x_1474_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__2, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__2_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1(v___x_1474_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_);
v___y_1475_ = _res.v0;
v___y_1476_ = _res.v1;
}
if (v___y_1476_ == 0)
{
v_a_1436_ = v___y_1475_;
goto v___jp_1435_;
}
else
{
lean_dec_ref(v_e_1425_);
struct lean_results_1 _res = {v___y_1475_, v___y_1476_};
return _res;
}
}
else
{
lean_object* v_a_1477_; 
v_a_1477_ = lean_ctor_get(v___y_1472_, 0);
lean_inc(v_a_1477_);
lean_dec_ref_known(v___y_1472_, 1);
v_a_1436_ = v_a_1477_;
goto v___jp_1435_;
}
}
else
{
uint8_t v_tag_1478_; 
lean_dec_ref(v_e_1425_);
v_tag_1478_ = 1;
struct lean_results_1 _res = {v___y_1472_, v_tag_1478_};
return _res;
}
}
}
v___jp_1435_:
{
lean_object* v___x_1437_; lean_object* v_visited_1438_; lean_object* v_types_1439_; lean_object* v_subst_1440_; lean_object* v_visitedClosed_1441_; lean_object* v_hasDepLetCache_1442_; lean_object* v_numConverted_1443_; lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1453_; 
v___x_1437_ = lean_st_ref_take(v_a_1427_);
v_visited_1438_ = lean_ctor_get(v___x_1437_, 0);
v_types_1439_ = lean_ctor_get(v___x_1437_, 1);
v_subst_1440_ = lean_ctor_get(v___x_1437_, 2);
v_visitedClosed_1441_ = lean_ctor_get(v___x_1437_, 3);
v_hasDepLetCache_1442_ = lean_ctor_get(v___x_1437_, 4);
v_numConverted_1443_ = lean_ctor_get(v___x_1437_, 5);
v_isSharedCheck_1453_ = !lean_is_exclusive(v___x_1437_);
if (v_isSharedCheck_1453_ == 0)
{
v___x_1445_ = v___x_1437_;
v_isShared_1446_ = v_isSharedCheck_1453_;
goto v_resetjp_1444_;
}
else
{
lean_inc(v_numConverted_1443_);
lean_inc(v_hasDepLetCache_1442_);
lean_inc(v_visitedClosed_1441_);
lean_inc(v_subst_1440_);
lean_inc(v_types_1439_);
lean_inc(v_visited_1438_);
lean_dec(v___x_1437_);
v___x_1445_ = lean_box(0);
v_isShared_1446_ = v_isSharedCheck_1453_;
goto v_resetjp_1444_;
}
v_resetjp_1444_:
{
lean_object* v___x_1447_; lean_object* v___x_1449_; 
lean_inc_ref(v_a_1436_);
v___x_1447_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_subst_1440_, v_e_1425_, v_a_1436_);
if (v_isShared_1446_ == 0)
{
lean_ctor_set(v___x_1445_, 2, v___x_1447_);
v___x_1449_ = v___x_1445_;
goto v_reusejp_1448_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v_visited_1438_);
lean_ctor_set(v_reuseFailAlloc_1452_, 1, v_types_1439_);
lean_ctor_set(v_reuseFailAlloc_1452_, 2, v___x_1447_);
lean_ctor_set(v_reuseFailAlloc_1452_, 3, v_visitedClosed_1441_);
lean_ctor_set(v_reuseFailAlloc_1452_, 4, v_hasDepLetCache_1442_);
lean_ctor_set(v_reuseFailAlloc_1452_, 5, v_numConverted_1443_);
v___x_1449_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1448_;
}
v_reusejp_1448_:
{
lean_object* v___x_1450_; uint8_t v_tag_1451_; 
v___x_1450_ = lean_st_ref_put(v_a_1427_, v___x_1449_);
v_tag_1451_ = 0;
struct lean_results_1 _res = {v_a_1436_, v_tag_1451_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___boxed(lean_object* v_e_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_){
_start:
{
lean_object* v_res_1489_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_e_1479_, v_a_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_);
v_res_1489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1489_, 0, _res.v0);
}
lean_dec(v_a_1487_);
lean_dec_ref(v_a_1486_);
lean_dec(v_a_1485_);
lean_dec_ref(v_a_1484_);
lean_dec(v_a_1483_);
lean_dec_ref(v_a_1482_);
lean_dec(v_a_1481_);
lean_dec_ref(v_a_1480_);
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1490_, lean_object* v_m_1491_, lean_object* v_a_1492_){
_start:
{
lean_object* v___x_1493_; 
v___x_1493_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg(v_m_1491_, v_a_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1494_, lean_object* v_m_1495_, lean_object* v_a_1496_){
_start:
{
lean_object* v_res_1497_; 
v_res_1497_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2(v_00_u03b2_1494_, v_m_1495_, v_a_1496_);
lean_dec_ref(v_a_1496_);
lean_dec_ref(v_m_1495_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10(lean_object* v_00_u03b2_1498_, lean_object* v_a_1499_, lean_object* v_x_1500_){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_1499_, v_x_1500_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___boxed(lean_object* v_00_u03b2_1502_, lean_object* v_a_1503_, lean_object* v_x_1504_){
_start:
{
lean_object* v_res_1505_; 
v_res_1505_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10(v_00_u03b2_1502_, v_a_1503_, v_x_1504_);
lean_dec(v_x_1504_);
lean_dec_ref(v_a_1503_);
return v_res_1505_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0(lean_object* v_msgData_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v___x_1512_; lean_object* v_env_1513_; uint8_t v___x_1514_; lean_object* v_env_1515_; lean_object* v___x_1516_; lean_object* v_toCold_1517_; lean_object* v_mctx_1518_; lean_object* v_lctx_1519_; lean_object* v_options_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; uint8_t v_tag_1523_; 
v___x_1512_ = lean_st_ref_get(v___y_1510_);
v_env_1513_ = lean_ctor_get(v___x_1512_, 0);
lean_inc_ref(v_env_1513_);
lean_dec(v___x_1512_);
v___x_1514_ = 0;
v_env_1515_ = l_Lean_Environment_setRecordingDeps(v_env_1513_, v___x_1514_);
v___x_1516_ = lean_st_ref_get(v___y_1508_);
v_toCold_1517_ = lean_ctor_get(v___y_1509_, 0);
v_mctx_1518_ = lean_ctor_get(v___x_1516_, 0);
lean_inc_ref(v_mctx_1518_);
lean_dec(v___x_1516_);
v_lctx_1519_ = lean_ctor_get(v___y_1507_, 2);
v_options_1520_ = lean_ctor_get(v_toCold_1517_, 2);
lean_inc_ref(v_options_1520_);
lean_inc_ref(v_lctx_1519_);
v___x_1521_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1521_, 0, v_env_1515_);
lean_ctor_set(v___x_1521_, 1, v_mctx_1518_);
lean_ctor_set(v___x_1521_, 2, v_lctx_1519_);
lean_ctor_set(v___x_1521_, 3, v_options_1520_);
v___x_1522_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1521_);
lean_ctor_set(v___x_1522_, 1, v_msgData_1506_);
v_tag_1523_ = 0;
struct lean_results_1 _res = {v___x_1522_, v_tag_1523_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0___boxed(lean_object* v_msgData_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_){
_start:
{
lean_object* v_res_1530_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0(v_msgData_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(lean_object* v_msg_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_){
_start:
{
lean_object* v_ref_1537_; lean_object* v___y_1538_; uint8_t v___y_1539_; lean_object* v___x_1540_; uint8_t v_tag_1541_; 
v_ref_1537_ = lean_ctor_get(v___y_1534_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0(v_msg_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_);
v___y_1538_ = _res.v0;
v___y_1539_ = _res.v1;
}
lean_inc(v_ref_1537_);
v___x_1540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1540_, 0, v_ref_1537_);
lean_ctor_set(v___x_1540_, 1, v___y_1538_);
v_tag_1541_ = 1;
struct lean_results_1 _res = {v___x_1540_, v_tag_1541_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg___boxed(lean_object* v_msg_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_){
_start:
{
lean_object* v_res_1548_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(v_msg_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_);
v_res_1548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1548_, 0, _res.v0);
}
lean_dec(v___y_1546_);
lean_dec_ref(v___y_1545_);
lean_dec(v___y_1544_);
lean_dec_ref(v___y_1543_);
return v_res_1548_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1(void){
_start:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; 
v___x_1550_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__0));
v___x_1551_ = l_Lean_stringToMessageData(v___x_1550_);
return v___x_1551_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3(void){
_start:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; 
v___x_1553_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__2));
v___x_1554_ = l_Lean_stringToMessageData(v___x_1553_);
return v___x_1554_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(lean_object* v_t_1555_, lean_object* v_s_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_, lean_object* v_a_1559_, lean_object* v_a_1560_, lean_object* v_a_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_){
_start:
{
size_t v___x_1566_; size_t v___x_1567_; uint8_t v___x_1568_; 
v___x_1566_ = lean_ptr_addr(v_t_1555_);
v___x_1567_ = lean_ptr_addr(v_s_1556_);
v___x_1568_ = lean_usize_dec_eq(v___x_1566_, v___x_1567_);
if (v___x_1568_ == 0)
{
lean_object* v___y_1569_; uint8_t v___y_1570_; 
lean_inc_ref(v_s_1556_);
lean_inc_ref(v_t_1555_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_t_1555_, v_s_1556_, v_a_1561_, v_a_1562_, v_a_1563_, v_a_1564_);
v___y_1569_ = _res.v0;
v___y_1570_ = _res.v1;
}
if (v___y_1570_ == 0)
{
uint8_t v___x_1571_; 
v___x_1571_ = lean_unbox(v___y_1569_);
lean_dec(v___y_1569_);
if (v___x_1571_ == 0)
{
lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1572_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1);
v___x_1573_ = l_Lean_indentExpr(v_t_1555_);
v___x_1574_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1572_);
lean_ctor_set(v___x_1574_, 1, v___x_1573_);
v___x_1575_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3);
v___x_1576_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1574_);
lean_ctor_set(v___x_1576_, 1, v___x_1575_);
v___x_1577_ = l_Lean_indentExpr(v_s_1556_);
v___x_1578_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1576_);
lean_ctor_set(v___x_1578_, 1, v___x_1577_);
return l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(v___x_1578_, v_a_1561_, v_a_1562_, v_a_1563_, v_a_1564_);
}
else
{
lean_object* v___x_1581_; uint8_t v_tag_1582_; 
lean_dec_ref(v_s_1556_);
lean_dec_ref(v_t_1555_);
v___x_1581_ = lean_box(0);
v_tag_1582_ = 0;
struct lean_results_1 _res = {v___x_1581_, v_tag_1582_};
return _res;
}
}
else
{
uint8_t v_tag_1583_; 
lean_dec_ref(v_s_1556_);
lean_dec_ref(v_t_1555_);
v_tag_1583_ = 1;
struct lean_results_1 _res = {v___y_1569_, v_tag_1583_};
return _res;
}
}
else
{
lean_object* v___x_1584_; uint8_t v_tag_1585_; 
lean_dec_ref(v_s_1556_);
lean_dec_ref(v_t_1555_);
v___x_1584_ = lean_box(0);
v_tag_1585_ = 0;
struct lean_results_1 _res = {v___x_1584_, v_tag_1585_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___boxed(lean_object* v_t_1586_, lean_object* v_s_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_){
_start:
{
lean_object* v_res_1597_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(v_t_1586_, v_s_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_, v_a_1594_, v_a_1595_);
v_res_1597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1597_, 0, _res.v0);
}
lean_dec(v_a_1595_);
lean_dec_ref(v_a_1594_);
lean_dec(v_a_1593_);
lean_dec_ref(v_a_1592_);
lean_dec(v_a_1591_);
lean_dec_ref(v_a_1590_);
lean_dec(v_a_1589_);
lean_dec_ref(v_a_1588_);
return v_res_1597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0(lean_object* v_00_u03b1_1598_, lean_object* v_msg_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(v_msg_1599_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___boxed(lean_object* v_00_u03b1_1611_, lean_object* v_msg_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_){
_start:
{
lean_object* v_res_1622_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0(v_00_u03b1_1611_, v_msg_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_);
v_res_1622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1622_, 0, _res.v0);
}
lean_dec(v___y_1620_);
lean_dec_ref(v___y_1619_);
lean_dec(v___y_1618_);
lean_dec_ref(v___y_1617_);
lean_dec(v___y_1616_);
lean_dec_ref(v___y_1615_);
lean_dec(v___y_1614_);
lean_dec_ref(v___y_1613_);
return v_res_1622_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1(void){
_start:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1624_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__0));
v___x_1625_ = l_Lean_stringToMessageData(v___x_1624_);
return v___x_1625_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(lean_object* v_type_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_){
_start:
{
uint8_t v___x_1634_; 
v___x_1634_ = l_Lean_Expr_isForall(v_type_1626_);
if (v___x_1634_ == 0)
{
lean_object* v___x_1635_; 
v___x_1635_ = lean_whnf(v_type_1626_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_);
if (lean_ptr_tag(v___x_1635_) == 0)
{
lean_object* v_a_1636_; uint8_t v___x_1637_; 
v_a_1636_ = lean_ctor_get(v___x_1635_, 0);
lean_inc(v_a_1636_);
lean_dec_ref_known(v___x_1635_, 1);
v___x_1637_ = l_Lean_Expr_isForall(v_a_1636_);
if (v___x_1637_ == 0)
{
lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___y_1641_; uint8_t v___y_1642_; uint8_t v_tag_1643_; 
v___x_1638_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1);
v___x_1639_ = l_Lean_indentExpr(v_a_1636_);
v___x_1640_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1638_);
lean_ctor_set(v___x_1640_, 1, v___x_1639_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(v___x_1640_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_);
v___y_1641_ = _res.v0;
v___y_1642_ = _res.v1;
}
v_tag_1643_ = 1;
struct lean_results_1 _res = {v___y_1641_, v_tag_1643_};
return _res;
}
else
{
return l_Lean_Meta_Sym_shareCommon(v_a_1636_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_);
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1635_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1635_);
lean_dec_ref(v___x_1635_);
return _res;
}
}
else
{
uint8_t v_tag_1646_; 
v_tag_1646_ = 0;
struct lean_results_1 _res = {v_type_1626_, v_tag_1646_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___boxed(lean_object* v_type_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_){
_start:
{
lean_object* v_res_1655_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(v_type_1647_, v_a_1648_, v_a_1649_, v_a_1650_, v_a_1651_, v_a_1652_, v_a_1653_);
v_res_1655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1655_, 0, _res.v0);
}
lean_dec(v_a_1653_);
lean_dec_ref(v_a_1652_);
lean_dec(v_a_1651_);
lean_dec_ref(v_a_1650_);
lean_dec(v_a_1649_);
lean_dec_ref(v_a_1648_);
return v_res_1655_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall(lean_object* v_type_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_){
_start:
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(v_type_1656_, v_a_1659_, v_a_1660_, v_a_1661_, v_a_1662_, v_a_1663_, v_a_1664_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___boxed(lean_object* v_type_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_){
_start:
{
lean_object* v_res_1678_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall(v_type_1668_, v_a_1669_, v_a_1670_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_, v_a_1675_, v_a_1676_);
v_res_1678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1678_, 0, _res.v0);
}
lean_dec(v_a_1676_);
lean_dec_ref(v_a_1675_);
lean_dec(v_a_1674_);
lean_dec_ref(v_a_1673_);
lean_dec(v_a_1672_);
lean_dec_ref(v_a_1671_);
lean_dec(v_a_1670_);
lean_dec_ref(v_a_1669_);
return v_res_1678_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_isClean(lean_object* v_e_1679_, lean_object* v_ctx_1680_){
_start:
{
lean_object* v_cleanSuffix_1681_; lean_object* v___x_1682_; uint8_t v___x_1683_; 
v_cleanSuffix_1681_ = lean_ctor_get(v_ctx_1680_, 2);
v___x_1682_ = l_Lean_Expr_looseBVarRange(v_e_1679_);
v___x_1683_ = lean_nat_dec_le(v___x_1682_, v_cleanSuffix_1681_);
lean_dec(v___x_1682_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_isClean___boxed(lean_object* v_e_1684_, lean_object* v_ctx_1685_){
_start:
{
uint8_t v_res_1686_; lean_object* v_r_1687_; 
v_res_1686_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_isClean(v_e_1684_, v_ctx_1685_);
lean_dec_ref(v_ctx_1685_);
lean_dec_ref(v_e_1684_);
v_r_1687_ = lean_box(v_res_1686_);
return v_r_1687_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback(lean_object* v_e_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_){
_start:
{
lean_object* v___y_1698_; uint8_t v___y_1699_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_e_1688_, v_a_1689_, v_a_1690_, v_a_1691_, v_a_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_);
v___y_1698_ = _res.v0;
v___y_1699_ = _res.v1;
}
if (v___y_1699_ == 0)
{
lean_object* v_keyedConfig_1700_; uint8_t v_trackZetaDelta_1701_; lean_object* v_zetaDeltaSet_1702_; lean_object* v_lctx_1703_; lean_object* v_localInstances_1704_; lean_object* v_defEqCtx_x3f_1705_; lean_object* v_synthPendingDepth_1706_; lean_object* v_customCanUnfoldPredicate_x3f_1707_; uint8_t v_univApprox_1708_; uint8_t v_inTypeClassResolution_1709_; uint8_t v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v_keyedConfig_1700_ = lean_ctor_get(v_a_1693_, 0);
v_trackZetaDelta_1701_ = lean_ctor_get_uint8(v_a_1693_, sizeof(void*)*7);
v_zetaDeltaSet_1702_ = lean_ctor_get(v_a_1693_, 1);
v_lctx_1703_ = lean_ctor_get(v_a_1693_, 2);
v_localInstances_1704_ = lean_ctor_get(v_a_1693_, 3);
v_defEqCtx_x3f_1705_ = lean_ctor_get(v_a_1693_, 4);
v_synthPendingDepth_1706_ = lean_ctor_get(v_a_1693_, 5);
v_customCanUnfoldPredicate_x3f_1707_ = lean_ctor_get(v_a_1693_, 6);
v_univApprox_1708_ = lean_ctor_get_uint8(v_a_1693_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1709_ = lean_ctor_get_uint8(v_a_1693_, sizeof(void*)*7 + 2);
v___x_1710_ = 0;
lean_inc(v_customCanUnfoldPredicate_x3f_1707_);
lean_inc(v_synthPendingDepth_1706_);
lean_inc(v_defEqCtx_x3f_1705_);
lean_inc_ref(v_localInstances_1704_);
lean_inc_ref(v_lctx_1703_);
lean_inc(v_zetaDeltaSet_1702_);
lean_inc_ref(v_keyedConfig_1700_);
v___x_1711_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1711_, 0, v_keyedConfig_1700_);
lean_ctor_set(v___x_1711_, 1, v_zetaDeltaSet_1702_);
lean_ctor_set(v___x_1711_, 2, v_lctx_1703_);
lean_ctor_set(v___x_1711_, 3, v_localInstances_1704_);
lean_ctor_set(v___x_1711_, 4, v_defEqCtx_x3f_1705_);
lean_ctor_set(v___x_1711_, 5, v_synthPendingDepth_1706_);
lean_ctor_set(v___x_1711_, 6, v_customCanUnfoldPredicate_x3f_1707_);
lean_ctor_set_uint8(v___x_1711_, sizeof(void*)*7, v_trackZetaDelta_1701_);
lean_ctor_set_uint8(v___x_1711_, sizeof(void*)*7 + 1, v_univApprox_1708_);
lean_ctor_set_uint8(v___x_1711_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1709_);
lean_ctor_set_uint8(v___x_1711_, sizeof(void*)*7 + 3, v___x_1710_);
v___x_1712_ = lean_infer_type(v___y_1698_, v___x_1711_, v_a_1694_, v_a_1695_, v_a_1696_);
lean_dec_ref_known(v___x_1711_, 7);
if (lean_ptr_tag(v___x_1712_) == 0)
{
lean_object* v_a_1713_; 
v_a_1713_ = lean_ctor_get(v___x_1712_, 0);
lean_inc(v_a_1713_);
lean_dec_ref_known(v___x_1712_, 1);
return l_Lean_Meta_Sym_shareCommon(v_a_1713_, v_a_1691_, v_a_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_);
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1712_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1712_);
lean_dec_ref(v___x_1712_);
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1698_, v___y_1699_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback___boxed(lean_object* v_e_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_){
_start:
{
lean_object* v_res_1726_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback(v_e_1716_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_);
v_res_1726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1726_, 0, _res.v0);
}
lean_dec(v_a_1724_);
lean_dec_ref(v_a_1723_);
lean_dec(v_a_1722_);
lean_dec_ref(v_a_1721_);
lean_dec(v_a_1720_);
lean_dec_ref(v_a_1719_);
lean_dec(v_a_1718_);
lean_dec_ref(v_a_1717_);
return v_res_1726_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1727_; 
v___x_1727_ = l_instMonadEIO___redArg();
return v___x_1727_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0(lean_object* v_msg_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_){
_start:
{
lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v_toApplicative_1744_; lean_object* v___x_1746_; uint8_t v_isShared_1747_; uint8_t v_isSharedCheck_1809_; 
v___x_1742_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0);
v___x_1743_ = l_StateRefT_x27_instMonad___redArg(v___x_1742_);
v_toApplicative_1744_ = lean_ctor_get(v___x_1743_, 0);
v_isSharedCheck_1809_ = !lean_is_exclusive(v___x_1743_);
if (v_isSharedCheck_1809_ == 0)
{
lean_object* v_unused_1810_; 
v_unused_1810_ = lean_ctor_get(v___x_1743_, 1);
lean_dec(v_unused_1810_);
v___x_1746_ = v___x_1743_;
v_isShared_1747_ = v_isSharedCheck_1809_;
goto v_resetjp_1745_;
}
else
{
lean_inc(v_toApplicative_1744_);
lean_dec(v___x_1743_);
v___x_1746_ = lean_box(0);
v_isShared_1747_ = v_isSharedCheck_1809_;
goto v_resetjp_1745_;
}
v_resetjp_1745_:
{
lean_object* v_toFunctor_1748_; lean_object* v_toSeq_1749_; lean_object* v_toSeqLeft_1750_; lean_object* v_toSeqRight_1751_; lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1807_; 
v_toFunctor_1748_ = lean_ctor_get(v_toApplicative_1744_, 0);
v_toSeq_1749_ = lean_ctor_get(v_toApplicative_1744_, 2);
v_toSeqLeft_1750_ = lean_ctor_get(v_toApplicative_1744_, 3);
v_toSeqRight_1751_ = lean_ctor_get(v_toApplicative_1744_, 4);
v_isSharedCheck_1807_ = !lean_is_exclusive(v_toApplicative_1744_);
if (v_isSharedCheck_1807_ == 0)
{
lean_object* v_unused_1808_; 
v_unused_1808_ = lean_ctor_get(v_toApplicative_1744_, 1);
lean_dec(v_unused_1808_);
v___x_1753_ = v_toApplicative_1744_;
v_isShared_1754_ = v_isSharedCheck_1807_;
goto v_resetjp_1752_;
}
else
{
lean_inc(v_toSeqRight_1751_);
lean_inc(v_toSeqLeft_1750_);
lean_inc(v_toSeq_1749_);
lean_inc(v_toFunctor_1748_);
lean_dec(v_toApplicative_1744_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1807_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v___f_1755_; lean_object* v___f_1756_; lean_object* v___f_1757_; lean_object* v___f_1758_; lean_object* v___x_1759_; lean_object* v___f_1760_; lean_object* v___f_1761_; lean_object* v___f_1762_; lean_object* v___x_1764_; 
v___f_1755_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__1));
v___f_1756_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1748_);
v___f_1757_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1757_, 0, v_toFunctor_1748_);
v___f_1758_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1758_, 0, v_toFunctor_1748_);
v___x_1759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1759_, 0, v___f_1757_);
lean_ctor_set(v___x_1759_, 1, v___f_1758_);
v___f_1760_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1760_, 0, v_toSeqRight_1751_);
v___f_1761_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1761_, 0, v_toSeqLeft_1750_);
v___f_1762_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1762_, 0, v_toSeq_1749_);
if (v_isShared_1754_ == 0)
{
lean_ctor_set(v___x_1753_, 4, v___f_1760_);
lean_ctor_set(v___x_1753_, 3, v___f_1761_);
lean_ctor_set(v___x_1753_, 2, v___f_1762_);
lean_ctor_set(v___x_1753_, 1, v___f_1755_);
lean_ctor_set(v___x_1753_, 0, v___x_1759_);
v___x_1764_ = v___x_1753_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1806_; 
v_reuseFailAlloc_1806_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1806_, 0, v___x_1759_);
lean_ctor_set(v_reuseFailAlloc_1806_, 1, v___f_1755_);
lean_ctor_set(v_reuseFailAlloc_1806_, 2, v___f_1762_);
lean_ctor_set(v_reuseFailAlloc_1806_, 3, v___f_1761_);
lean_ctor_set(v_reuseFailAlloc_1806_, 4, v___f_1760_);
v___x_1764_ = v_reuseFailAlloc_1806_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
lean_object* v___x_1766_; 
if (v_isShared_1747_ == 0)
{
lean_ctor_set(v___x_1746_, 1, v___f_1756_);
lean_ctor_set(v___x_1746_, 0, v___x_1764_);
v___x_1766_ = v___x_1746_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v___x_1764_);
lean_ctor_set(v_reuseFailAlloc_1805_, 1, v___f_1756_);
v___x_1766_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
lean_object* v___x_1767_; lean_object* v_toApplicative_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1803_; 
v___x_1767_ = l_StateRefT_x27_instMonad___redArg(v___x_1766_);
v_toApplicative_1768_ = lean_ctor_get(v___x_1767_, 0);
v_isSharedCheck_1803_ = !lean_is_exclusive(v___x_1767_);
if (v_isSharedCheck_1803_ == 0)
{
lean_object* v_unused_1804_; 
v_unused_1804_ = lean_ctor_get(v___x_1767_, 1);
lean_dec(v_unused_1804_);
v___x_1770_ = v___x_1767_;
v_isShared_1771_ = v_isSharedCheck_1803_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_toApplicative_1768_);
lean_dec(v___x_1767_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1803_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
lean_object* v_toFunctor_1772_; lean_object* v_toSeq_1773_; lean_object* v_toSeqLeft_1774_; lean_object* v_toSeqRight_1775_; lean_object* v___x_1777_; uint8_t v_isShared_1778_; uint8_t v_isSharedCheck_1801_; 
v_toFunctor_1772_ = lean_ctor_get(v_toApplicative_1768_, 0);
v_toSeq_1773_ = lean_ctor_get(v_toApplicative_1768_, 2);
v_toSeqLeft_1774_ = lean_ctor_get(v_toApplicative_1768_, 3);
v_toSeqRight_1775_ = lean_ctor_get(v_toApplicative_1768_, 4);
v_isSharedCheck_1801_ = !lean_is_exclusive(v_toApplicative_1768_);
if (v_isSharedCheck_1801_ == 0)
{
lean_object* v_unused_1802_; 
v_unused_1802_ = lean_ctor_get(v_toApplicative_1768_, 1);
lean_dec(v_unused_1802_);
v___x_1777_ = v_toApplicative_1768_;
v_isShared_1778_ = v_isSharedCheck_1801_;
goto v_resetjp_1776_;
}
else
{
lean_inc(v_toSeqRight_1775_);
lean_inc(v_toSeqLeft_1774_);
lean_inc(v_toSeq_1773_);
lean_inc(v_toFunctor_1772_);
lean_dec(v_toApplicative_1768_);
v___x_1777_ = lean_box(0);
v_isShared_1778_ = v_isSharedCheck_1801_;
goto v_resetjp_1776_;
}
v_resetjp_1776_:
{
lean_object* v___f_1779_; lean_object* v___f_1780_; lean_object* v___f_1781_; lean_object* v___f_1782_; lean_object* v___x_1783_; lean_object* v___f_1784_; lean_object* v___f_1785_; lean_object* v___f_1786_; lean_object* v___x_1788_; 
v___f_1779_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__3));
v___f_1780_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__4));
lean_inc_ref(v_toFunctor_1772_);
v___f_1781_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1781_, 0, v_toFunctor_1772_);
v___f_1782_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1782_, 0, v_toFunctor_1772_);
v___x_1783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1783_, 0, v___f_1781_);
lean_ctor_set(v___x_1783_, 1, v___f_1782_);
v___f_1784_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1784_, 0, v_toSeqRight_1775_);
v___f_1785_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1785_, 0, v_toSeqLeft_1774_);
v___f_1786_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1786_, 0, v_toSeq_1773_);
if (v_isShared_1778_ == 0)
{
lean_ctor_set(v___x_1777_, 4, v___f_1784_);
lean_ctor_set(v___x_1777_, 3, v___f_1785_);
lean_ctor_set(v___x_1777_, 2, v___f_1786_);
lean_ctor_set(v___x_1777_, 1, v___f_1779_);
lean_ctor_set(v___x_1777_, 0, v___x_1783_);
v___x_1788_ = v___x_1777_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1800_; 
v_reuseFailAlloc_1800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1800_, 0, v___x_1783_);
lean_ctor_set(v_reuseFailAlloc_1800_, 1, v___f_1779_);
lean_ctor_set(v_reuseFailAlloc_1800_, 2, v___f_1786_);
lean_ctor_set(v_reuseFailAlloc_1800_, 3, v___f_1785_);
lean_ctor_set(v_reuseFailAlloc_1800_, 4, v___f_1784_);
v___x_1788_ = v_reuseFailAlloc_1800_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
lean_object* v___x_1790_; 
if (v_isShared_1771_ == 0)
{
lean_ctor_set(v___x_1770_, 1, v___f_1780_);
lean_ctor_set(v___x_1770_, 0, v___x_1788_);
v___x_1790_ = v___x_1770_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1799_; 
v_reuseFailAlloc_1799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1799_, 0, v___x_1788_);
lean_ctor_set(v_reuseFailAlloc_1799_, 1, v___f_1780_);
v___x_1790_ = v_reuseFailAlloc_1799_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___f_1796_; lean_object* v___x_10377__overap_1797_; lean_object* v___x_1798_; 
v___x_1791_ = l_StateRefT_x27_instMonad___redArg(v___x_1790_);
v___x_1792_ = l_ReaderT_instMonad___redArg(v___x_1791_);
v___x_1793_ = l_StateRefT_x27_instMonad___redArg(v___x_1792_);
v___x_1794_ = l_Lean_instInhabitedExpr;
v___x_1795_ = l_instInhabitedOfMonad___redArg(v___x_1793_, v___x_1794_);
v___f_1796_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1796_, 0, v___x_1795_);
v___x_10377__overap_1797_ = lean_panic_fn_borrowed(v___f_1796_, v_msg_1732_);
lean_dec_ref(v___f_1796_);
lean_inc(v___y_1740_);
lean_inc_ref(v___y_1739_);
lean_inc(v___y_1738_);
lean_inc_ref(v___y_1737_);
lean_inc(v___y_1736_);
lean_inc_ref(v___y_1735_);
lean_inc(v___y_1734_);
lean_inc_ref(v___y_1733_);
v___x_1798_ = lean_apply_9(v___x_10377__overap_1797_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1798_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1798_);
lean_dec_ref(v___x_1798_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___boxed(lean_object* v_msg_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_){
_start:
{
lean_object* v_res_1821_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0(v_msg_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
v_res_1821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1821_, 0, _res.v0);
}
lean_dec(v___y_1819_);
lean_dec_ref(v___y_1818_);
lean_dec(v___y_1817_);
lean_dec_ref(v___y_1816_);
lean_dec(v___y_1815_);
lean_dec_ref(v___y_1814_);
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
return v_res_1821_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2(void){
_start:
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___x_1824_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_1825_ = lean_unsigned_to_nat(44u);
v___x_1826_ = lean_unsigned_to_nat(367u);
v___x_1827_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__1));
v___x_1828_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0));
v___x_1829_ = l_mkPanicMessageWithDecl(v___x_1828_, v___x_1827_, v___x_1826_, v___x_1825_, v___x_1824_);
return v___x_1829_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(lean_object* v_e_1830_, lean_object* v_a_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_){
_start:
{
lean_object* v_type_1841_; lean_object* v___y_1842_; uint8_t v___x_1860_; 
v___x_1860_ = l_Lean_Expr_hasLooseBVars(v_e_1830_);
if (v___x_1860_ == 0)
{
return l_Lean_Meta_Sym_inferType(v_e_1830_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_);
}
else
{
lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___y_1866_; lean_object* v_types_1870_; lean_object* v___x_1871_; 
v___x_1863_ = l_Lean_instInhabitedExpr;
v___x_1864_ = lean_st_ref_get(v_a_1832_);
v_types_1870_ = lean_ctor_get(v___x_1864_, 1);
lean_inc_ref(v_types_1870_);
lean_dec(v___x_1864_);
v___x_1871_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_types_1870_, v_e_1830_);
lean_dec_ref(v_types_1870_);
if (lean_obj_tag(v___x_1871_) == 1)
{
lean_object* v_val_1872_; uint8_t v_tag_1873_; 
lean_dec_ref(v_e_1830_);
v_val_1872_ = lean_ctor_get(v___x_1871_, 0);
lean_inc(v_val_1872_);
lean_dec_ref_known(v___x_1871_, 1);
v_tag_1873_ = 0;
struct lean_results_1 _res = {v_val_1872_, v_tag_1873_};
return _res;
}
else
{
lean_dec(v___x_1871_);
switch(lean_ptr_tag(v_e_1830_))
{
case 0:
{
lean_object* v_xs_1874_; lean_object* v_deBruijnIndex_1875_; lean_object* v_size_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; uint8_t v___x_1880_; 
v_xs_1874_ = lean_ctor_get(v_a_1831_, 0);
v_deBruijnIndex_1875_ = lean_ctor_get(v_e_1830_, 0);
v_size_1876_ = lean_ctor_get(v_xs_1874_, 2);
v___x_1877_ = lean_nat_sub(v_size_1876_, v_deBruijnIndex_1875_);
v___x_1878_ = lean_unsigned_to_nat(1u);
v___x_1879_ = lean_nat_sub(v___x_1877_, v___x_1878_);
lean_dec(v___x_1877_);
v___x_1880_ = lean_nat_dec_lt(v___x_1879_, v_size_1876_);
if (v___x_1880_ == 0)
{
lean_object* v___x_1881_; 
lean_dec(v___x_1879_);
v___x_1881_ = l_outOfBounds___redArg(v___x_1863_);
v___y_1866_ = v___x_1881_;
goto v___jp_1865_;
}
else
{
lean_object* v___x_1882_; 
v___x_1882_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1863_, v_xs_1874_, v___x_1879_);
lean_dec(v___x_1879_);
v___y_1866_ = v___x_1882_;
goto v___jp_1865_;
}
}
case 10:
{
lean_object* v_expr_1883_; lean_object* v___y_1884_; uint8_t v___y_1885_; 
v_expr_1883_ = lean_ctor_get(v_e_1830_, 1);
lean_inc_ref(v_expr_1883_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_expr_1883_, v_a_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_);
v___y_1884_ = _res.v0;
v___y_1885_ = _res.v1;
}
if (v___y_1885_ == 0)
{
v_type_1841_ = v___y_1884_;
v___y_1842_ = v_a_1832_;
goto v___jp_1840_;
}
else
{
lean_dec_ref_known(v_e_1830_, 2);
struct lean_results_1 _res = {v___y_1884_, v___y_1885_};
return _res;
}
}
case 5:
{
lean_object* v_fn_1886_; lean_object* v_arg_1887_; lean_object* v___y_1888_; uint8_t v___y_1889_; 
v_fn_1886_ = lean_ctor_get(v_e_1830_, 0);
v_arg_1887_ = lean_ctor_get(v_e_1830_, 1);
lean_inc_ref(v_fn_1886_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_fn_1886_, v_a_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_);
v___y_1888_ = _res.v0;
v___y_1889_ = _res.v1;
}
if (v___y_1889_ == 0)
{
lean_object* v___y_1890_; uint8_t v___y_1891_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(v___y_1888_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_);
v___y_1890_ = _res.v0;
v___y_1891_ = _res.v1;
}
if (v___y_1891_ == 0)
{
if (lean_obj_tag(v___y_1890_) == 7)
{
lean_object* v_body_1892_; uint8_t v___x_1893_; 
v_body_1892_ = lean_ctor_get(v___y_1890_, 2);
lean_inc_ref(v_body_1892_);
lean_dec_ref_known(v___y_1890_, 3);
v___x_1893_ = l_Lean_Expr_hasLooseBVars(v_body_1892_);
if (v___x_1893_ == 0)
{
v_type_1841_ = v_body_1892_;
v___y_1842_ = v_a_1832_;
goto v___jp_1840_;
}
else
{
lean_object* v___y_1894_; uint8_t v___y_1895_; 
lean_inc_ref(v_arg_1887_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_arg_1887_, v_a_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_);
v___y_1894_ = _res.v0;
v___y_1895_ = _res.v1;
}
if (v___y_1895_ == 0)
{
lean_object* v___x_1896_; lean_object* v___y_1897_; uint8_t v___y_1898_; 
v___x_1896_ = lean_expr_instantiate1(v_body_1892_, v___y_1894_);
lean_dec(v___y_1894_);
lean_dec_ref(v_body_1892_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1896_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_);
v___y_1897_ = _res.v0;
v___y_1898_ = _res.v1;
}
if (v___y_1898_ == 0)
{
v_type_1841_ = v___y_1897_;
v___y_1842_ = v_a_1832_;
goto v___jp_1840_;
}
else
{
lean_dec_ref_known(v_e_1830_, 2);
struct lean_results_1 _res = {v___y_1897_, v___y_1898_};
return _res;
}
}
else
{
lean_dec_ref(v_body_1892_);
lean_dec_ref_known(v_e_1830_, 2);
struct lean_results_1 _res = {v___y_1894_, v___y_1895_};
return _res;
}
}
}
else
{
lean_object* v___x_1899_; lean_object* v___y_1900_; uint8_t v___y_1901_; 
lean_dec(v___y_1890_);
v___x_1899_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0(v___x_1899_, v_a_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_);
v___y_1900_ = _res.v0;
v___y_1901_ = _res.v1;
}
if (v___y_1901_ == 0)
{
v_type_1841_ = v___y_1900_;
v___y_1842_ = v_a_1832_;
goto v___jp_1840_;
}
else
{
lean_dec_ref_known(v_e_1830_, 2);
struct lean_results_1 _res = {v___y_1900_, v___y_1901_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_e_1830_, 2);
struct lean_results_1 _res = {v___y_1890_, v___y_1891_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_1830_, 2);
struct lean_results_1 _res = {v___y_1888_, v___y_1889_};
return _res;
}
}
default: 
{
lean_object* v___y_1902_; uint8_t v___y_1903_; 
lean_inc_ref(v_e_1830_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback(v_e_1830_, v_a_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_);
v___y_1902_ = _res.v0;
v___y_1903_ = _res.v1;
}
if (v___y_1903_ == 0)
{
v_type_1841_ = v___y_1902_;
v___y_1842_ = v_a_1832_;
goto v___jp_1840_;
}
else
{
lean_dec_ref(v_e_1830_);
struct lean_results_1 _res = {v___y_1902_, v___y_1903_};
return _res;
}
}
}
}
v___jp_1865_:
{
lean_object* v_lctx_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; 
v_lctx_1867_ = lean_ctor_get(v_a_1835_, 2);
v___x_1868_ = l_Lean_LocalContext_getFVar_x21(v_lctx_1867_, v___y_1866_);
lean_dec_ref(v___y_1866_);
v___x_1869_ = l_Lean_LocalDecl_type(v___x_1868_);
lean_dec_ref(v___x_1868_);
v_type_1841_ = v___x_1869_;
v___y_1842_ = v_a_1832_;
goto v___jp_1840_;
}
}
v___jp_1840_:
{
lean_object* v___x_1843_; lean_object* v_visited_1844_; lean_object* v_types_1845_; lean_object* v_subst_1846_; lean_object* v_visitedClosed_1847_; lean_object* v_hasDepLetCache_1848_; lean_object* v_numConverted_1849_; lean_object* v___x_1851_; uint8_t v_isShared_1852_; uint8_t v_isSharedCheck_1859_; 
v___x_1843_ = lean_st_ref_take(v___y_1842_);
v_visited_1844_ = lean_ctor_get(v___x_1843_, 0);
v_types_1845_ = lean_ctor_get(v___x_1843_, 1);
v_subst_1846_ = lean_ctor_get(v___x_1843_, 2);
v_visitedClosed_1847_ = lean_ctor_get(v___x_1843_, 3);
v_hasDepLetCache_1848_ = lean_ctor_get(v___x_1843_, 4);
v_numConverted_1849_ = lean_ctor_get(v___x_1843_, 5);
v_isSharedCheck_1859_ = !lean_is_exclusive(v___x_1843_);
if (v_isSharedCheck_1859_ == 0)
{
v___x_1851_ = v___x_1843_;
v_isShared_1852_ = v_isSharedCheck_1859_;
goto v_resetjp_1850_;
}
else
{
lean_inc(v_numConverted_1849_);
lean_inc(v_hasDepLetCache_1848_);
lean_inc(v_visitedClosed_1847_);
lean_inc(v_subst_1846_);
lean_inc(v_types_1845_);
lean_inc(v_visited_1844_);
lean_dec(v___x_1843_);
v___x_1851_ = lean_box(0);
v_isShared_1852_ = v_isSharedCheck_1859_;
goto v_resetjp_1850_;
}
v_resetjp_1850_:
{
lean_object* v___x_1853_; lean_object* v___x_1855_; 
lean_inc_ref(v_type_1841_);
v___x_1853_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_types_1845_, v_e_1830_, v_type_1841_);
if (v_isShared_1852_ == 0)
{
lean_ctor_set(v___x_1851_, 1, v___x_1853_);
v___x_1855_ = v___x_1851_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v_visited_1844_);
lean_ctor_set(v_reuseFailAlloc_1858_, 1, v___x_1853_);
lean_ctor_set(v_reuseFailAlloc_1858_, 2, v_subst_1846_);
lean_ctor_set(v_reuseFailAlloc_1858_, 3, v_visitedClosed_1847_);
lean_ctor_set(v_reuseFailAlloc_1858_, 4, v_hasDepLetCache_1848_);
lean_ctor_set(v_reuseFailAlloc_1858_, 5, v_numConverted_1849_);
v___x_1855_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
lean_object* v___x_1856_; uint8_t v_tag_1857_; 
v___x_1856_ = lean_st_ref_put(v___y_1842_, v___x_1855_);
v_tag_1857_ = 0;
struct lean_results_1 _res = {v_type_1841_, v_tag_1857_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___boxed(lean_object* v_e_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_){
_start:
{
lean_object* v_res_1914_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_e_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_, v_a_1912_);
v_res_1914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1914_, 0, _res.v0);
}
lean_dec(v_a_1912_);
lean_dec_ref(v_a_1911_);
lean_dec(v_a_1910_);
lean_dec_ref(v_a_1909_);
lean_dec(v_a_1908_);
lean_dec_ref(v_a_1907_);
lean_dec(v_a_1906_);
lean_dec_ref(v_a_1905_);
return v_res_1914_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg(lean_object* v_fvarId_1915_, lean_object* v___y_1916_){
_start:
{
lean_object* v___x_1918_; 
v___x_1918_ = l_Lean_Expr_fvar___override(v_fvarId_1915_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1918_, v___y_1916_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg___boxed(lean_object* v_fvarId_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_){
_start:
{
lean_object* v_res_1924_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg(v_fvarId_1921_, v___y_1922_);
v_res_1924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1924_, 0, _res.v0);
}
lean_dec(v___y_1922_);
return v_res_1924_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1(lean_object* v_fvarId_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg(v_fvarId_1925_, v___y_1929_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___boxed(lean_object* v_fvarId_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_){
_start:
{
lean_object* v_res_1947_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1(v_fvarId_1937_, v___y_1938_, v___y_1939_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_);
v_res_1947_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1947_, 0, _res.v0);
}
lean_dec(v___y_1945_);
lean_dec_ref(v___y_1944_);
lean_dec(v___y_1943_);
lean_dec_ref(v___y_1942_);
lean_dec(v___y_1941_);
lean_dec_ref(v___y_1940_);
lean_dec(v___y_1939_);
lean_dec_ref(v___y_1938_);
return v_res_1947_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0(lean_object* v_x_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_){
_start:
{
lean_object* v___x_1958_; 
lean_inc(v___y_1952_);
lean_inc_ref(v___y_1951_);
lean_inc(v___y_1950_);
lean_inc_ref(v___y_1949_);
v___x_1958_ = lean_apply_9(v_x_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1958_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1958_);
lean_dec_ref(v___x_1958_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0___boxed(lean_object* v_x_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_){
_start:
{
lean_object* v_res_1969_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0(v_x_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_, v___y_1967_);
v_res_1969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1969_, 0, _res.v0);
}
lean_dec(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec(v___y_1961_);
lean_dec_ref(v___y_1960_);
return v_res_1969_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg(lean_object* v_lctx_1970_, lean_object* v_localInsts_1971_, lean_object* v_x_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_){
_start:
{
lean_object* v___f_1982_; lean_object* v___y_1983_; uint8_t v___y_1984_; 
lean_inc(v___y_1976_);
lean_inc_ref(v___y_1975_);
lean_inc(v___y_1974_);
lean_inc_ref(v___y_1973_);
v___f_1982_ = lean_alloc_closure((void*)(l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_1982_, 0, v_x_1972_);
lean_closure_set(v___f_1982_, 1, v___y_1973_);
lean_closure_set(v___f_1982_, 2, v___y_1974_);
lean_closure_set(v___f_1982_, 3, v___y_1975_);
lean_closure_set(v___f_1982_, 4, v___y_1976_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_1970_, v_localInsts_1971_, v___f_1982_, v___y_1977_, v___y_1978_, v___y_1979_, v___y_1980_);
v___y_1983_ = _res.v0;
v___y_1984_ = _res.v1;
}
if (v___y_1984_ == 0)
{
struct lean_results_1 _res = {v___y_1983_, v___y_1984_};
return _res;
}
else
{
uint8_t v_tag_1985_; 
v_tag_1985_ = 1;
struct lean_results_1 _res = {v___y_1983_, v_tag_1985_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___boxed(lean_object* v_lctx_1986_, lean_object* v_localInsts_1987_, lean_object* v_x_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_){
_start:
{
lean_object* v_res_1998_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg(v_lctx_1986_, v_localInsts_1987_, v_x_1988_, v___y_1989_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v_res_1998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1998_, 0, _res.v0);
}
lean_dec(v___y_1996_);
lean_dec_ref(v___y_1995_);
lean_dec(v___y_1994_);
lean_dec_ref(v___y_1993_);
lean_dec(v___y_1992_);
lean_dec_ref(v___y_1991_);
lean_dec(v___y_1990_);
lean_dec_ref(v___y_1989_);
return v_res_1998_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2(lean_object* v_00_u03b1_1999_, lean_object* v_lctx_2000_, lean_object* v_localInsts_2001_, lean_object* v_x_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_){
_start:
{
return l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg(v_lctx_2000_, v_localInsts_2001_, v_x_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_, v___y_2009_, v___y_2010_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___boxed(lean_object* v_00_u03b1_2014_, lean_object* v_lctx_2015_, lean_object* v_localInsts_2016_, lean_object* v_x_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_){
_start:
{
lean_object* v_res_2027_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2(v_00_u03b1_2014_, v_lctx_2015_, v_localInsts_2016_, v_x_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_);
v_res_2027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2027_, 0, _res.v0);
}
lean_dec(v___y_2025_);
lean_dec_ref(v___y_2024_);
lean_dec(v___y_2023_);
lean_dec_ref(v___y_2022_);
lean_dec(v___y_2021_);
lean_dec_ref(v___y_2020_);
lean_dec(v___y_2019_);
lean_dec_ref(v___y_2018_);
return v_res_2027_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0(lean_object* v___y_2028_, lean_object* v_visited_2029_, lean_object* v_types_2030_, lean_object* v_subst_2031_, lean_object* v_a_x3f_2032_){
_start:
{
lean_object* v___x_2034_; lean_object* v_visitedClosed_2035_; lean_object* v_hasDepLetCache_2036_; lean_object* v_numConverted_2037_; lean_object* v___x_2039_; uint8_t v_isShared_2040_; uint8_t v_isSharedCheck_2047_; 
v___x_2034_ = lean_st_ref_take(v___y_2028_);
v_visitedClosed_2035_ = lean_ctor_get(v___x_2034_, 3);
v_hasDepLetCache_2036_ = lean_ctor_get(v___x_2034_, 4);
v_numConverted_2037_ = lean_ctor_get(v___x_2034_, 5);
v_isSharedCheck_2047_ = !lean_is_exclusive(v___x_2034_);
if (v_isSharedCheck_2047_ == 0)
{
lean_object* v_unused_2048_; lean_object* v_unused_2049_; lean_object* v_unused_2050_; 
v_unused_2048_ = lean_ctor_get(v___x_2034_, 2);
lean_dec(v_unused_2048_);
v_unused_2049_ = lean_ctor_get(v___x_2034_, 1);
lean_dec(v_unused_2049_);
v_unused_2050_ = lean_ctor_get(v___x_2034_, 0);
lean_dec(v_unused_2050_);
v___x_2039_ = v___x_2034_;
v_isShared_2040_ = v_isSharedCheck_2047_;
goto v_resetjp_2038_;
}
else
{
lean_inc(v_numConverted_2037_);
lean_inc(v_hasDepLetCache_2036_);
lean_inc(v_visitedClosed_2035_);
lean_dec(v___x_2034_);
v___x_2039_ = lean_box(0);
v_isShared_2040_ = v_isSharedCheck_2047_;
goto v_resetjp_2038_;
}
v_resetjp_2038_:
{
lean_object* v___x_2041_; lean_object* v___x_2043_; 
v___x_2041_ = lean_box(0);
if (v_isShared_2040_ == 0)
{
lean_ctor_set(v___x_2039_, 2, v_subst_2031_);
lean_ctor_set(v___x_2039_, 1, v_types_2030_);
lean_ctor_set(v___x_2039_, 0, v_visited_2029_);
v___x_2043_ = v___x_2039_;
goto v_reusejp_2042_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_visited_2029_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v_types_2030_);
lean_ctor_set(v_reuseFailAlloc_2046_, 2, v_subst_2031_);
lean_ctor_set(v_reuseFailAlloc_2046_, 3, v_visitedClosed_2035_);
lean_ctor_set(v_reuseFailAlloc_2046_, 4, v_hasDepLetCache_2036_);
lean_ctor_set(v_reuseFailAlloc_2046_, 5, v_numConverted_2037_);
v___x_2043_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2042_;
}
v_reusejp_2042_:
{
lean_object* v___x_2044_; uint8_t v_tag_2045_; 
v___x_2044_ = lean_st_ref_put(v___y_2028_, v___x_2043_);
v_tag_2045_ = 0;
struct lean_results_1 _res = {v___x_2041_, v_tag_2045_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0___boxed(lean_object* v___y_2051_, lean_object* v_visited_2052_, lean_object* v_types_2053_, lean_object* v_subst_2054_, lean_object* v_a_x3f_2055_, lean_object* v___y_2056_){
_start:
{
lean_object* v_res_2057_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0(v___y_2051_, v_visited_2052_, v_types_2053_, v_subst_2054_, v_a_x3f_2055_);
v_res_2057_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2057_, 0, _res.v0);
}
lean_dec(v_a_x3f_2055_);
lean_dec(v___y_2051_);
return v_res_2057_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1(lean_object* v_k_2058_, lean_object* v_a_2059_, uint8_t v_tainted_2060_, uint8_t v_isCandidate_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
lean_object* v___y_2072_; lean_object* v_xs_2106_; lean_object* v_numCandidates_2107_; lean_object* v_cleanSuffix_2108_; lean_object* v___x_2110_; uint8_t v_isShared_2111_; uint8_t v_isSharedCheck_2127_; 
v_xs_2106_ = lean_ctor_get(v___y_2062_, 0);
v_numCandidates_2107_ = lean_ctor_get(v___y_2062_, 1);
v_cleanSuffix_2108_ = lean_ctor_get(v___y_2062_, 2);
v_isSharedCheck_2127_ = !lean_is_exclusive(v___y_2062_);
if (v_isSharedCheck_2127_ == 0)
{
v___x_2110_ = v___y_2062_;
v_isShared_2111_ = v_isSharedCheck_2127_;
goto v_resetjp_2109_;
}
else
{
lean_inc(v_cleanSuffix_2108_);
lean_inc(v_numCandidates_2107_);
lean_inc(v_xs_2106_);
lean_dec(v___y_2062_);
v___x_2110_ = lean_box(0);
v_isShared_2111_ = v_isSharedCheck_2127_;
goto v_resetjp_2109_;
}
v___jp_2071_:
{
lean_object* v___x_2073_; lean_object* v_visited_2074_; lean_object* v_types_2075_; lean_object* v_subst_2076_; lean_object* v_visitedClosed_2077_; lean_object* v_hasDepLetCache_2078_; lean_object* v_numConverted_2079_; lean_object* v___x_2081_; uint8_t v_isShared_2082_; uint8_t v_isSharedCheck_2105_; 
v___x_2073_ = lean_st_ref_take(v___y_2063_);
v_visited_2074_ = lean_ctor_get(v___x_2073_, 0);
v_types_2075_ = lean_ctor_get(v___x_2073_, 1);
v_subst_2076_ = lean_ctor_get(v___x_2073_, 2);
v_visitedClosed_2077_ = lean_ctor_get(v___x_2073_, 3);
v_hasDepLetCache_2078_ = lean_ctor_get(v___x_2073_, 4);
v_numConverted_2079_ = lean_ctor_get(v___x_2073_, 5);
v_isSharedCheck_2105_ = !lean_is_exclusive(v___x_2073_);
if (v_isSharedCheck_2105_ == 0)
{
v___x_2081_ = v___x_2073_;
v_isShared_2082_ = v_isSharedCheck_2105_;
goto v_resetjp_2080_;
}
else
{
lean_inc(v_numConverted_2079_);
lean_inc(v_hasDepLetCache_2078_);
lean_inc(v_visitedClosed_2077_);
lean_inc(v_subst_2076_);
lean_inc(v_types_2075_);
lean_inc(v_visited_2074_);
lean_dec(v___x_2073_);
v___x_2081_ = lean_box(0);
v_isShared_2082_ = v_isSharedCheck_2105_;
goto v_resetjp_2080_;
}
v_resetjp_2080_:
{
lean_object* v___x_2083_; lean_object* v___x_2085_; 
v___x_2083_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1);
if (v_isShared_2082_ == 0)
{
lean_ctor_set(v___x_2081_, 2, v___x_2083_);
lean_ctor_set(v___x_2081_, 1, v___x_2083_);
lean_ctor_set(v___x_2081_, 0, v___x_2083_);
v___x_2085_ = v___x_2081_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2104_; 
v_reuseFailAlloc_2104_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2104_, 0, v___x_2083_);
lean_ctor_set(v_reuseFailAlloc_2104_, 1, v___x_2083_);
lean_ctor_set(v_reuseFailAlloc_2104_, 2, v___x_2083_);
lean_ctor_set(v_reuseFailAlloc_2104_, 3, v_visitedClosed_2077_);
lean_ctor_set(v_reuseFailAlloc_2104_, 4, v_hasDepLetCache_2078_);
lean_ctor_set(v_reuseFailAlloc_2104_, 5, v_numConverted_2079_);
v___x_2085_ = v_reuseFailAlloc_2104_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
lean_object* v___x_2086_; lean_object* v_r_2087_; 
v___x_2086_ = lean_st_ref_put(v___y_2063_, v___x_2085_);
lean_inc(v___y_2069_);
lean_inc_ref(v___y_2068_);
lean_inc(v___y_2067_);
lean_inc_ref(v___y_2066_);
lean_inc(v___y_2065_);
lean_inc_ref(v___y_2064_);
lean_inc(v___y_2063_);
v_r_2087_ = lean_apply_10(v_k_2058_, v_a_2059_, v___y_2072_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, lean_box(0));
if (lean_ptr_tag(v_r_2087_) == 0)
{
lean_object* v_a_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2098_; 
v_a_2088_ = lean_ctor_get(v_r_2087_, 0);
v_isSharedCheck_2098_ = !lean_is_exclusive(v_r_2087_);
if (v_isSharedCheck_2098_ == 0)
{
v___x_2090_ = v_r_2087_;
v_isShared_2091_ = v_isSharedCheck_2098_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_a_2088_);
lean_dec(v_r_2087_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2098_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___x_2093_; 
lean_inc(v_a_2088_);
if (v_isShared_2091_ == 0)
{
lean_ctor_set_tag(v___x_2090_, 1);
v___x_2093_ = v___x_2090_;
goto v_reusejp_2092_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v_a_2088_);
v___x_2093_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2092_;
}
v_reusejp_2092_:
{
lean_object* v___y_2094_; uint8_t v___y_2095_; uint8_t v_tag_2096_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0(v___y_2063_, v_visited_2074_, v_types_2075_, v_subst_2076_, v___x_2093_);
v___y_2094_ = _res.v0;
v___y_2095_ = _res.v1;
}
lean_dec_ref(v___x_2093_);
lean_dec(v___y_2094_);
v_tag_2096_ = 0;
struct lean_results_1 _res = {v_a_2088_, v_tag_2096_};
return _res;
}
}
}
else
{
lean_object* v_a_2099_; lean_object* v___x_2100_; lean_object* v___y_2101_; uint8_t v___y_2102_; uint8_t v_tag_2103_; 
v_a_2099_ = lean_ctor_get(v_r_2087_, 0);
lean_inc(v_a_2099_);
lean_dec_ref_known(v_r_2087_, 1);
v___x_2100_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0(v___y_2063_, v_visited_2074_, v_types_2075_, v_subst_2076_, v___x_2100_);
v___y_2101_ = _res.v0;
v___y_2102_ = _res.v1;
}
lean_dec(v___y_2101_);
v_tag_2103_ = 1;
struct lean_results_1 _res = {v_a_2099_, v_tag_2103_};
return _res;
}
}
}
}
v_resetjp_2109_:
{
lean_object* v___x_2112_; lean_object* v___y_2114_; 
lean_inc_ref(v_a_2059_);
v___x_2112_ = l_Lean_PersistentArray_push___redArg(v_xs_2106_, v_a_2059_);
if (v_isCandidate_2061_ == 0)
{
lean_object* v___x_2125_; 
v___x_2125_ = lean_unsigned_to_nat(0u);
v___y_2114_ = v___x_2125_;
goto v___jp_2113_;
}
else
{
lean_object* v___x_2126_; 
v___x_2126_ = lean_unsigned_to_nat(1u);
v___y_2114_ = v___x_2126_;
goto v___jp_2113_;
}
v___jp_2113_:
{
lean_object* v___x_2115_; 
v___x_2115_ = lean_nat_add(v_numCandidates_2107_, v___y_2114_);
lean_dec(v_numCandidates_2107_);
if (v_tainted_2060_ == 0)
{
lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2119_; 
v___x_2116_ = lean_unsigned_to_nat(1u);
v___x_2117_ = lean_nat_add(v_cleanSuffix_2108_, v___x_2116_);
lean_dec(v_cleanSuffix_2108_);
if (v_isShared_2111_ == 0)
{
lean_ctor_set(v___x_2110_, 2, v___x_2117_);
lean_ctor_set(v___x_2110_, 1, v___x_2115_);
lean_ctor_set(v___x_2110_, 0, v___x_2112_);
v___x_2119_ = v___x_2110_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v___x_2112_);
lean_ctor_set(v_reuseFailAlloc_2120_, 1, v___x_2115_);
lean_ctor_set(v_reuseFailAlloc_2120_, 2, v___x_2117_);
v___x_2119_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
v___y_2072_ = v___x_2119_;
goto v___jp_2071_;
}
}
else
{
lean_object* v___x_2121_; lean_object* v___x_2123_; 
lean_dec(v_cleanSuffix_2108_);
v___x_2121_ = lean_unsigned_to_nat(0u);
if (v_isShared_2111_ == 0)
{
lean_ctor_set(v___x_2110_, 2, v___x_2121_);
lean_ctor_set(v___x_2110_, 1, v___x_2115_);
lean_ctor_set(v___x_2110_, 0, v___x_2112_);
v___x_2123_ = v___x_2110_;
goto v_reusejp_2122_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2112_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v___x_2115_);
lean_ctor_set(v_reuseFailAlloc_2124_, 2, v___x_2121_);
v___x_2123_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2122_;
}
v_reusejp_2122_:
{
v___y_2072_ = v___x_2123_;
goto v___jp_2071_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1___boxed(lean_object* v_k_2128_, lean_object* v_a_2129_, lean_object* v_tainted_2130_, lean_object* v_isCandidate_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_){
_start:
{
uint8_t v_tainted_boxed_2141_; uint8_t v_isCandidate_boxed_2142_; lean_object* v_res_2143_; 
v_tainted_boxed_2141_ = lean_unbox(v_tainted_2130_);
v_isCandidate_boxed_2142_ = lean_unbox(v_isCandidate_2131_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1(v_k_2128_, v_a_2129_, v_tainted_boxed_2141_, v_isCandidate_boxed_2142_, v___y_2132_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_, v___y_2137_, v___y_2138_, v___y_2139_);
v_res_2143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2143_, 0, _res.v0);
}
lean_dec(v___y_2139_);
lean_dec_ref(v___y_2138_);
lean_dec(v___y_2137_);
lean_dec_ref(v___y_2136_);
lean_dec(v___y_2135_);
lean_dec_ref(v___y_2134_);
lean_dec(v___y_2133_);
return v_res_2143_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg(lean_object* v___y_2144_){
_start:
{
lean_object* v___x_2146_; lean_object* v_ngen_2147_; lean_object* v_namePrefix_2148_; lean_object* v_idx_2149_; lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2179_; 
v___x_2146_ = lean_st_ref_get(v___y_2144_);
v_ngen_2147_ = lean_ctor_get(v___x_2146_, 2);
lean_inc_ref(v_ngen_2147_);
lean_dec(v___x_2146_);
v_namePrefix_2148_ = lean_ctor_get(v_ngen_2147_, 0);
v_idx_2149_ = lean_ctor_get(v_ngen_2147_, 1);
v_isSharedCheck_2179_ = !lean_is_exclusive(v_ngen_2147_);
if (v_isSharedCheck_2179_ == 0)
{
v___x_2151_ = v_ngen_2147_;
v_isShared_2152_ = v_isSharedCheck_2179_;
goto v_resetjp_2150_;
}
else
{
lean_inc(v_idx_2149_);
lean_inc(v_namePrefix_2148_);
lean_dec(v_ngen_2147_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2179_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v_r_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2157_; 
lean_inc(v_idx_2149_);
lean_inc(v_namePrefix_2148_);
v_r_2153_ = l_Lean_Name_num___override(v_namePrefix_2148_, v_idx_2149_);
v___x_2154_ = lean_unsigned_to_nat(1u);
v___x_2155_ = lean_nat_add(v_idx_2149_, v___x_2154_);
lean_dec(v_idx_2149_);
if (v_isShared_2152_ == 0)
{
lean_ctor_set(v___x_2151_, 1, v___x_2155_);
v___x_2157_ = v___x_2151_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v_namePrefix_2148_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v___x_2155_);
v___x_2157_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
lean_object* v___x_2158_; lean_object* v_env_2159_; lean_object* v_nextMacroScope_2160_; lean_object* v_auxDeclNGen_2161_; lean_object* v_traceState_2162_; lean_object* v_cache_2163_; lean_object* v_recordedDeps_2164_; lean_object* v_messages_2165_; lean_object* v_infoState_2166_; lean_object* v_snapshotTasks_2167_; lean_object* v___x_2169_; uint8_t v_isShared_2170_; uint8_t v_isSharedCheck_2176_; 
v___x_2158_ = lean_st_ref_take(v___y_2144_);
v_env_2159_ = lean_ctor_get(v___x_2158_, 0);
v_nextMacroScope_2160_ = lean_ctor_get(v___x_2158_, 1);
v_auxDeclNGen_2161_ = lean_ctor_get(v___x_2158_, 3);
v_traceState_2162_ = lean_ctor_get(v___x_2158_, 4);
v_cache_2163_ = lean_ctor_get(v___x_2158_, 5);
v_recordedDeps_2164_ = lean_ctor_get(v___x_2158_, 6);
v_messages_2165_ = lean_ctor_get(v___x_2158_, 7);
v_infoState_2166_ = lean_ctor_get(v___x_2158_, 8);
v_snapshotTasks_2167_ = lean_ctor_get(v___x_2158_, 9);
v_isSharedCheck_2176_ = !lean_is_exclusive(v___x_2158_);
if (v_isSharedCheck_2176_ == 0)
{
lean_object* v_unused_2177_; 
v_unused_2177_ = lean_ctor_get(v___x_2158_, 2);
lean_dec(v_unused_2177_);
v___x_2169_ = v___x_2158_;
v_isShared_2170_ = v_isSharedCheck_2176_;
goto v_resetjp_2168_;
}
else
{
lean_inc(v_snapshotTasks_2167_);
lean_inc(v_infoState_2166_);
lean_inc(v_messages_2165_);
lean_inc(v_recordedDeps_2164_);
lean_inc(v_cache_2163_);
lean_inc(v_traceState_2162_);
lean_inc(v_auxDeclNGen_2161_);
lean_inc(v_nextMacroScope_2160_);
lean_inc(v_env_2159_);
lean_dec(v___x_2158_);
v___x_2169_ = lean_box(0);
v_isShared_2170_ = v_isSharedCheck_2176_;
goto v_resetjp_2168_;
}
v_resetjp_2168_:
{
lean_object* v___x_2172_; 
if (v_isShared_2170_ == 0)
{
lean_ctor_set(v___x_2169_, 2, v___x_2157_);
v___x_2172_ = v___x_2169_;
goto v_reusejp_2171_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v_env_2159_);
lean_ctor_set(v_reuseFailAlloc_2175_, 1, v_nextMacroScope_2160_);
lean_ctor_set(v_reuseFailAlloc_2175_, 2, v___x_2157_);
lean_ctor_set(v_reuseFailAlloc_2175_, 3, v_auxDeclNGen_2161_);
lean_ctor_set(v_reuseFailAlloc_2175_, 4, v_traceState_2162_);
lean_ctor_set(v_reuseFailAlloc_2175_, 5, v_cache_2163_);
lean_ctor_set(v_reuseFailAlloc_2175_, 6, v_recordedDeps_2164_);
lean_ctor_set(v_reuseFailAlloc_2175_, 7, v_messages_2165_);
lean_ctor_set(v_reuseFailAlloc_2175_, 8, v_infoState_2166_);
lean_ctor_set(v_reuseFailAlloc_2175_, 9, v_snapshotTasks_2167_);
v___x_2172_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2171_;
}
v_reusejp_2171_:
{
lean_object* v___x_2173_; uint8_t v_tag_2174_; 
v___x_2173_ = lean_st_ref_put(v___y_2144_, v___x_2172_);
v_tag_2174_ = 0;
struct lean_results_1 _res = {v_r_2153_, v_tag_2174_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg___boxed(lean_object* v___y_2180_, lean_object* v___y_2181_){
_start:
{
lean_object* v_res_2182_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg(v___y_2180_);
v_res_2182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2182_, 0, _res.v0);
}
lean_dec(v___y_2180_);
return v_res_2182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0(lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_){
_start:
{
lean_object* v___y_2192_; uint8_t v___y_2193_; uint8_t v_tag_2194_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg(v___y_2190_);
v___y_2192_ = _res.v0;
v___y_2193_ = _res.v1;
}
v_tag_2194_ = 0;
struct lean_results_1 _res = {v___y_2192_, v_tag_2194_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0___boxed(lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_){
_start:
{
lean_object* v_res_2204_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0(v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_);
v_res_2204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2204_, 0, _res.v0);
}
lean_dec(v___y_2202_);
lean_dec_ref(v___y_2201_);
lean_dec(v___y_2200_);
lean_dec_ref(v___y_2199_);
lean_dec(v___y_2198_);
lean_dec_ref(v___y_2197_);
lean_dec(v___y_2196_);
lean_dec_ref(v___y_2195_);
return v_res_2204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(lean_object* v_n_2207_, lean_object* v_type_2208_, lean_object* v_value_x3f_2209_, uint8_t v_tainted_2210_, uint8_t v_isCandidate_2211_, lean_object* v_k_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_){
_start:
{
lean_object* v___y_2222_; uint8_t v___y_2223_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0(v_a_2213_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_);
v___y_2222_ = _res.v0;
v___y_2223_ = _res.v1;
}
if (v___y_2223_ == 0)
{
lean_object* v___y_2224_; uint8_t v___y_2225_; 
lean_inc(v___y_2222_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg(v___y_2222_, v_a_2216_);
v___y_2224_ = _res.v0;
v___y_2225_ = _res.v1;
}
if (v___y_2225_ == 0)
{
lean_object* v_lctx_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___f_2229_; lean_object* v___y_2231_; 
v_lctx_2226_ = lean_ctor_get(v_a_2217_, 2);
v___x_2227_ = lean_box(v_tainted_2210_);
v___x_2228_ = lean_box(v_isCandidate_2211_);
v___f_2229_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1___boxed), 13, 4);
lean_closure_set(v___f_2229_, 0, v_k_2212_);
lean_closure_set(v___f_2229_, 1, v___y_2224_);
lean_closure_set(v___f_2229_, 2, v___x_2227_);
lean_closure_set(v___f_2229_, 3, v___x_2228_);
if (!lean_is_scalar(v_value_x3f_2209_))
{
lean_object* v_val_2238_; lean_object* v_fst_2239_; lean_object* v_snd_2240_; uint8_t v___x_2241_; uint8_t v___x_2242_; lean_object* v___x_2243_; 
v_val_2238_ = lean_ctor_get(v_value_x3f_2209_, 0);
lean_inc(v_val_2238_);
lean_dec_ref_known(v_value_x3f_2209_, 1);
v_fst_2239_ = lean_ctor_get(v_val_2238_, 0);
lean_inc(v_fst_2239_);
v_snd_2240_ = lean_ctor_get(v_val_2238_, 1);
lean_inc(v_snd_2240_);
lean_dec(v_val_2238_);
v___x_2241_ = 0;
v___x_2242_ = lean_unbox(v_snd_2240_);
lean_dec(v_snd_2240_);
lean_inc_ref(v_lctx_2226_);
v___x_2243_ = l_Lean_LocalContext_mkLetDecl(v_lctx_2226_, v___y_2222_, v_n_2207_, v_type_2208_, v_fst_2239_, v___x_2242_, v___x_2241_);
v___y_2231_ = v___x_2243_;
goto v___jp_2230_;
}
else
{
uint8_t v___x_2235_; uint8_t v___x_2236_; lean_object* v___x_2237_; 
v___x_2235_ = 0;
v___x_2236_ = 0;
lean_inc_ref(v_lctx_2226_);
v___x_2237_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_2226_, v___y_2222_, v_n_2207_, v_type_2208_, v___x_2235_, v___x_2236_);
v___y_2231_ = v___x_2237_;
goto v___jp_2230_;
}
v___jp_2230_:
{
lean_object* v___x_2232_; 
v___x_2232_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___closed__0));
return l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg(v___y_2231_, v___x_2232_, v___f_2229_, v_a_2213_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_);
}
}
else
{
uint8_t v_tag_2244_; 
lean_dec(v___y_2222_);
lean_dec_ref(v_k_2212_);
lean_dec(v_value_x3f_2209_);
lean_dec_ref(v_type_2208_);
lean_dec(v_n_2207_);
v_tag_2244_ = 1;
struct lean_results_1 _res = {v___y_2224_, v_tag_2244_};
return _res;
}
}
else
{
uint8_t v_tag_2245_; 
lean_dec_ref(v_k_2212_);
lean_dec(v_value_x3f_2209_);
lean_dec_ref(v_type_2208_);
lean_dec(v_n_2207_);
v_tag_2245_ = 1;
struct lean_results_1 _res = {v___y_2222_, v_tag_2245_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___boxed(lean_object* v_n_2246_, lean_object* v_type_2247_, lean_object* v_value_x3f_2248_, lean_object* v_tainted_2249_, lean_object* v_isCandidate_2250_, lean_object* v_k_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_){
_start:
{
uint8_t v_tainted_boxed_2261_; uint8_t v_isCandidate_boxed_2262_; lean_object* v_res_2263_; 
v_tainted_boxed_2261_ = lean_unbox(v_tainted_2249_);
v_isCandidate_boxed_2262_ = lean_unbox(v_isCandidate_2250_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_n_2246_, v_type_2247_, v_value_x3f_2248_, v_tainted_boxed_2261_, v_isCandidate_boxed_2262_, v_k_2251_, v_a_2252_, v_a_2253_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v_res_2263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2263_, 0, _res.v0);
}
lean_dec(v_a_2259_);
lean_dec_ref(v_a_2258_);
lean_dec(v_a_2257_);
lean_dec_ref(v_a_2256_);
lean_dec(v_a_2255_);
lean_dec_ref(v_a_2254_);
lean_dec(v_a_2253_);
lean_dec_ref(v_a_2252_);
return v_res_2263_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder(lean_object* v_00_u03b1_2264_, lean_object* v_n_2265_, lean_object* v_type_2266_, lean_object* v_value_x3f_2267_, uint8_t v_tainted_2268_, uint8_t v_isCandidate_2269_, lean_object* v_k_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_){
_start:
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_n_2265_, v_type_2266_, v_value_x3f_2267_, v_tainted_2268_, v_isCandidate_2269_, v_k_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_, v_a_2277_, v_a_2278_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___boxed(lean_object* v_00_u03b1_2282_, lean_object* v_n_2283_, lean_object* v_type_2284_, lean_object* v_value_x3f_2285_, lean_object* v_tainted_2286_, lean_object* v_isCandidate_2287_, lean_object* v_k_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_){
_start:
{
uint8_t v_tainted_boxed_2298_; uint8_t v_isCandidate_boxed_2299_; lean_object* v_res_2300_; 
v_tainted_boxed_2298_ = lean_unbox(v_tainted_2286_);
v_isCandidate_boxed_2299_ = lean_unbox(v_isCandidate_2287_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder(v_00_u03b1_2282_, v_n_2283_, v_type_2284_, v_value_x3f_2285_, v_tainted_boxed_2298_, v_isCandidate_boxed_2299_, v_k_2288_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_, v_a_2294_, v_a_2295_, v_a_2296_);
v_res_2300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2300_, 0, _res.v0);
}
lean_dec(v_a_2296_);
lean_dec_ref(v_a_2295_);
lean_dec(v_a_2294_);
lean_dec_ref(v_a_2293_);
lean_dec(v_a_2292_);
lean_dec_ref(v_a_2291_);
lean_dec(v_a_2290_);
lean_dec_ref(v_a_2289_);
return v_res_2300_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0(lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg(v___y_2308_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___boxed(lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_){
_start:
{
lean_object* v_res_2321_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0(v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_);
v_res_2321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2321_, 0, _res.v0);
}
lean_dec(v___y_2319_);
lean_dec_ref(v___y_2318_);
lean_dec(v___y_2317_);
lean_dec_ref(v___y_2316_);
lean_dec(v___y_2315_);
lean_dec_ref(v___y_2314_);
lean_dec(v___y_2313_);
lean_dec_ref(v___y_2312_);
return v_res_2321_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0(lean_object* v_msg_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v_toApplicative_2334_; lean_object* v___x_2336_; uint8_t v_isShared_2337_; uint8_t v_isSharedCheck_2399_; 
v___x_2332_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0);
v___x_2333_ = l_StateRefT_x27_instMonad___redArg(v___x_2332_);
v_toApplicative_2334_ = lean_ctor_get(v___x_2333_, 0);
v_isSharedCheck_2399_ = !lean_is_exclusive(v___x_2333_);
if (v_isSharedCheck_2399_ == 0)
{
lean_object* v_unused_2400_; 
v_unused_2400_ = lean_ctor_get(v___x_2333_, 1);
lean_dec(v_unused_2400_);
v___x_2336_ = v___x_2333_;
v_isShared_2337_ = v_isSharedCheck_2399_;
goto v_resetjp_2335_;
}
else
{
lean_inc(v_toApplicative_2334_);
lean_dec(v___x_2333_);
v___x_2336_ = lean_box(0);
v_isShared_2337_ = v_isSharedCheck_2399_;
goto v_resetjp_2335_;
}
v_resetjp_2335_:
{
lean_object* v_toFunctor_2338_; lean_object* v_toSeq_2339_; lean_object* v_toSeqLeft_2340_; lean_object* v_toSeqRight_2341_; lean_object* v___x_2343_; uint8_t v_isShared_2344_; uint8_t v_isSharedCheck_2397_; 
v_toFunctor_2338_ = lean_ctor_get(v_toApplicative_2334_, 0);
v_toSeq_2339_ = lean_ctor_get(v_toApplicative_2334_, 2);
v_toSeqLeft_2340_ = lean_ctor_get(v_toApplicative_2334_, 3);
v_toSeqRight_2341_ = lean_ctor_get(v_toApplicative_2334_, 4);
v_isSharedCheck_2397_ = !lean_is_exclusive(v_toApplicative_2334_);
if (v_isSharedCheck_2397_ == 0)
{
lean_object* v_unused_2398_; 
v_unused_2398_ = lean_ctor_get(v_toApplicative_2334_, 1);
lean_dec(v_unused_2398_);
v___x_2343_ = v_toApplicative_2334_;
v_isShared_2344_ = v_isSharedCheck_2397_;
goto v_resetjp_2342_;
}
else
{
lean_inc(v_toSeqRight_2341_);
lean_inc(v_toSeqLeft_2340_);
lean_inc(v_toSeq_2339_);
lean_inc(v_toFunctor_2338_);
lean_dec(v_toApplicative_2334_);
v___x_2343_ = lean_box(0);
v_isShared_2344_ = v_isSharedCheck_2397_;
goto v_resetjp_2342_;
}
v_resetjp_2342_:
{
lean_object* v___f_2345_; lean_object* v___f_2346_; lean_object* v___f_2347_; lean_object* v___f_2348_; lean_object* v___x_2349_; lean_object* v___f_2350_; lean_object* v___f_2351_; lean_object* v___f_2352_; lean_object* v___x_2354_; 
v___f_2345_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__1));
v___f_2346_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__2));
lean_inc_ref(v_toFunctor_2338_);
v___f_2347_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2347_, 0, v_toFunctor_2338_);
v___f_2348_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2348_, 0, v_toFunctor_2338_);
v___x_2349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2349_, 0, v___f_2347_);
lean_ctor_set(v___x_2349_, 1, v___f_2348_);
v___f_2350_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2350_, 0, v_toSeqRight_2341_);
v___f_2351_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2351_, 0, v_toSeqLeft_2340_);
v___f_2352_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2352_, 0, v_toSeq_2339_);
if (v_isShared_2344_ == 0)
{
lean_ctor_set(v___x_2343_, 4, v___f_2350_);
lean_ctor_set(v___x_2343_, 3, v___f_2351_);
lean_ctor_set(v___x_2343_, 2, v___f_2352_);
lean_ctor_set(v___x_2343_, 1, v___f_2345_);
lean_ctor_set(v___x_2343_, 0, v___x_2349_);
v___x_2354_ = v___x_2343_;
goto v_reusejp_2353_;
}
else
{
lean_object* v_reuseFailAlloc_2396_; 
v_reuseFailAlloc_2396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2396_, 0, v___x_2349_);
lean_ctor_set(v_reuseFailAlloc_2396_, 1, v___f_2345_);
lean_ctor_set(v_reuseFailAlloc_2396_, 2, v___f_2352_);
lean_ctor_set(v_reuseFailAlloc_2396_, 3, v___f_2351_);
lean_ctor_set(v_reuseFailAlloc_2396_, 4, v___f_2350_);
v___x_2354_ = v_reuseFailAlloc_2396_;
goto v_reusejp_2353_;
}
v_reusejp_2353_:
{
lean_object* v___x_2356_; 
if (v_isShared_2337_ == 0)
{
lean_ctor_set(v___x_2336_, 1, v___f_2346_);
lean_ctor_set(v___x_2336_, 0, v___x_2354_);
v___x_2356_ = v___x_2336_;
goto v_reusejp_2355_;
}
else
{
lean_object* v_reuseFailAlloc_2395_; 
v_reuseFailAlloc_2395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2395_, 0, v___x_2354_);
lean_ctor_set(v_reuseFailAlloc_2395_, 1, v___f_2346_);
v___x_2356_ = v_reuseFailAlloc_2395_;
goto v_reusejp_2355_;
}
v_reusejp_2355_:
{
lean_object* v___x_2357_; lean_object* v_toApplicative_2358_; lean_object* v___x_2360_; uint8_t v_isShared_2361_; uint8_t v_isSharedCheck_2393_; 
v___x_2357_ = l_StateRefT_x27_instMonad___redArg(v___x_2356_);
v_toApplicative_2358_ = lean_ctor_get(v___x_2357_, 0);
v_isSharedCheck_2393_ = !lean_is_exclusive(v___x_2357_);
if (v_isSharedCheck_2393_ == 0)
{
lean_object* v_unused_2394_; 
v_unused_2394_ = lean_ctor_get(v___x_2357_, 1);
lean_dec(v_unused_2394_);
v___x_2360_ = v___x_2357_;
v_isShared_2361_ = v_isSharedCheck_2393_;
goto v_resetjp_2359_;
}
else
{
lean_inc(v_toApplicative_2358_);
lean_dec(v___x_2357_);
v___x_2360_ = lean_box(0);
v_isShared_2361_ = v_isSharedCheck_2393_;
goto v_resetjp_2359_;
}
v_resetjp_2359_:
{
lean_object* v_toFunctor_2362_; lean_object* v_toSeq_2363_; lean_object* v_toSeqLeft_2364_; lean_object* v_toSeqRight_2365_; lean_object* v___x_2367_; uint8_t v_isShared_2368_; uint8_t v_isSharedCheck_2391_; 
v_toFunctor_2362_ = lean_ctor_get(v_toApplicative_2358_, 0);
v_toSeq_2363_ = lean_ctor_get(v_toApplicative_2358_, 2);
v_toSeqLeft_2364_ = lean_ctor_get(v_toApplicative_2358_, 3);
v_toSeqRight_2365_ = lean_ctor_get(v_toApplicative_2358_, 4);
v_isSharedCheck_2391_ = !lean_is_exclusive(v_toApplicative_2358_);
if (v_isSharedCheck_2391_ == 0)
{
lean_object* v_unused_2392_; 
v_unused_2392_ = lean_ctor_get(v_toApplicative_2358_, 1);
lean_dec(v_unused_2392_);
v___x_2367_ = v_toApplicative_2358_;
v_isShared_2368_ = v_isSharedCheck_2391_;
goto v_resetjp_2366_;
}
else
{
lean_inc(v_toSeqRight_2365_);
lean_inc(v_toSeqLeft_2364_);
lean_inc(v_toSeq_2363_);
lean_inc(v_toFunctor_2362_);
lean_dec(v_toApplicative_2358_);
v___x_2367_ = lean_box(0);
v_isShared_2368_ = v_isSharedCheck_2391_;
goto v_resetjp_2366_;
}
v_resetjp_2366_:
{
lean_object* v___f_2369_; lean_object* v___f_2370_; lean_object* v___f_2371_; lean_object* v___f_2372_; lean_object* v___x_2373_; lean_object* v___f_2374_; lean_object* v___f_2375_; lean_object* v___f_2376_; lean_object* v___x_2378_; 
v___f_2369_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__3));
v___f_2370_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__4));
lean_inc_ref(v_toFunctor_2362_);
v___f_2371_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2371_, 0, v_toFunctor_2362_);
v___f_2372_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2372_, 0, v_toFunctor_2362_);
v___x_2373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2373_, 0, v___f_2371_);
lean_ctor_set(v___x_2373_, 1, v___f_2372_);
v___f_2374_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2374_, 0, v_toSeqRight_2365_);
v___f_2375_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2375_, 0, v_toSeqLeft_2364_);
v___f_2376_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2376_, 0, v_toSeq_2363_);
if (v_isShared_2368_ == 0)
{
lean_ctor_set(v___x_2367_, 4, v___f_2374_);
lean_ctor_set(v___x_2367_, 3, v___f_2375_);
lean_ctor_set(v___x_2367_, 2, v___f_2376_);
lean_ctor_set(v___x_2367_, 1, v___f_2369_);
lean_ctor_set(v___x_2367_, 0, v___x_2373_);
v___x_2378_ = v___x_2367_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v___x_2373_);
lean_ctor_set(v_reuseFailAlloc_2390_, 1, v___f_2369_);
lean_ctor_set(v_reuseFailAlloc_2390_, 2, v___f_2376_);
lean_ctor_set(v_reuseFailAlloc_2390_, 3, v___f_2375_);
lean_ctor_set(v_reuseFailAlloc_2390_, 4, v___f_2374_);
v___x_2378_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
lean_object* v___x_2380_; 
if (v_isShared_2361_ == 0)
{
lean_ctor_set(v___x_2360_, 1, v___f_2370_);
lean_ctor_set(v___x_2360_, 0, v___x_2378_);
v___x_2380_ = v___x_2360_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2389_; 
v_reuseFailAlloc_2389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2389_, 0, v___x_2378_);
lean_ctor_set(v_reuseFailAlloc_2389_, 1, v___f_2370_);
v___x_2380_ = v_reuseFailAlloc_2389_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___f_2386_; lean_object* v___x_4902__overap_2387_; lean_object* v___x_2388_; 
v___x_2381_ = l_StateRefT_x27_instMonad___redArg(v___x_2380_);
v___x_2382_ = l_ReaderT_instMonad___redArg(v___x_2381_);
v___x_2383_ = l_StateRefT_x27_instMonad___redArg(v___x_2382_);
v___x_2384_ = lean_box(0);
v___x_2385_ = l_instInhabitedOfMonad___redArg(v___x_2383_, v___x_2384_);
v___f_2386_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2386_, 0, v___x_2385_);
v___x_4902__overap_2387_ = lean_panic_fn_borrowed(v___f_2386_, v_msg_2322_);
lean_dec_ref(v___f_2386_);
lean_inc(v___y_2330_);
lean_inc_ref(v___y_2329_);
lean_inc(v___y_2328_);
lean_inc_ref(v___y_2327_);
lean_inc(v___y_2326_);
lean_inc_ref(v___y_2325_);
lean_inc(v___y_2324_);
lean_inc_ref(v___y_2323_);
v___x_2388_ = lean_apply_9(v___x_4902__overap_2387_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2388_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2388_);
lean_dec_ref(v___x_2388_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0___boxed(lean_object* v_msg_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_){
_start:
{
lean_object* v_res_2411_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0(v_msg_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_);
v_res_2411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2411_, 0, _res.v0);
}
lean_dec(v___y_2409_);
lean_dec_ref(v___y_2408_);
lean_dec(v___y_2407_);
lean_dec_ref(v___y_2406_);
lean_dec(v___y_2405_);
lean_dec_ref(v___y_2404_);
lean_dec(v___y_2403_);
lean_dec_ref(v___y_2402_);
return v_res_2411_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0___boxed(lean_object* v_body_2412_, lean_object* v_body_2413_, lean_object* v_x_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_){
_start:
{
lean_object* v_res_2424_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0(v_body_2412_, v_body_2413_, v_x_2414_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_, v___y_2422_);
v_res_2424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2424_, 0, _res.v0);
}
lean_dec(v___y_2422_);
lean_dec_ref(v___y_2421_);
lean_dec(v___y_2420_);
lean_dec_ref(v___y_2419_);
lean_dec(v___y_2418_);
lean_dec_ref(v___y_2417_);
lean_dec(v___y_2416_);
lean_dec_ref(v___y_2415_);
lean_dec_ref(v_x_2414_);
return v_res_2424_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1(void){
_start:
{
lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; 
v___x_2426_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_2427_ = lean_unsigned_to_nat(42u);
v___x_2428_ = lean_unsigned_to_nat(340u);
v___x_2429_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__0));
v___x_2430_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0));
v___x_2431_ = l_mkPanicMessageWithDecl(v___x_2430_, v___x_2429_, v___x_2428_, v___x_2427_, v___x_2426_);
return v___x_2431_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(lean_object* v_e_2432_, lean_object* v_expected_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_, lean_object* v_a_2440_, lean_object* v_a_2441_){
_start:
{
if (lean_ptr_tag(v_e_2432_) == 6)
{
lean_object* v_binderName_2443_; lean_object* v_binderType_2444_; lean_object* v_body_2445_; lean_object* v___y_2446_; uint8_t v___y_2447_; 
v_binderName_2443_ = lean_ctor_get(v_e_2432_, 0);
lean_inc(v_binderName_2443_);
v_binderType_2444_ = lean_ctor_get(v_e_2432_, 1);
lean_inc_ref(v_binderType_2444_);
v_body_2445_ = lean_ctor_get(v_e_2432_, 2);
lean_inc_ref(v_body_2445_);
lean_dec_ref_known(v_e_2432_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(v_expected_2433_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_);
v___y_2446_ = _res.v0;
v___y_2447_ = _res.v1;
}
if (v___y_2447_ == 0)
{
if (lean_obj_tag(v___y_2446_) == 7)
{
lean_object* v_binderType_2448_; lean_object* v_body_2449_; lean_object* v___f_2450_; lean_object* v___y_2451_; uint8_t v___y_2452_; 
v_binderType_2448_ = lean_ctor_get(v___y_2446_, 1);
lean_inc_ref(v_binderType_2448_);
v_body_2449_ = lean_ctor_get(v___y_2446_, 2);
lean_inc_ref(v_body_2449_);
lean_dec_ref_known(v___y_2446_, 3);
v___f_2450_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0___boxed), 12, 2);
lean_closure_set(v___f_2450_, 0, v_body_2449_);
lean_closure_set(v___f_2450_, 1, v_body_2445_);
lean_inc_ref(v_binderType_2444_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_binderType_2444_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_);
v___y_2451_ = _res.v0;
v___y_2452_ = _res.v1;
}
if (v___y_2452_ == 0)
{
lean_object* v___y_2453_; uint8_t v___y_2454_; 
lean_inc(v___y_2451_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(v___y_2451_, v_binderType_2448_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_);
v___y_2453_ = _res.v0;
v___y_2454_ = _res.v1;
}
if (v___y_2454_ == 0)
{
lean_object* v_cleanSuffix_2455_; lean_object* v___x_2456_; uint8_t v___y_2458_; lean_object* v___x_2462_; uint8_t v___x_2463_; 
lean_dec(v___y_2453_);
v_cleanSuffix_2455_ = lean_ctor_get(v_a_2434_, 2);
v___x_2456_ = lean_box(0);
v___x_2462_ = l_Lean_Expr_looseBVarRange(v_binderType_2444_);
lean_dec_ref(v_binderType_2444_);
v___x_2463_ = lean_nat_dec_le(v___x_2462_, v_cleanSuffix_2455_);
lean_dec(v___x_2462_);
if (v___x_2463_ == 0)
{
uint8_t v___x_2464_; 
v___x_2464_ = 1;
v___y_2458_ = v___x_2464_;
goto v___jp_2457_;
}
else
{
uint8_t v___x_2465_; 
v___x_2465_ = 0;
v___y_2458_ = v___x_2465_;
goto v___jp_2457_;
}
v___jp_2457_:
{
uint8_t v___x_2459_; 
v___x_2459_ = 0;
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_binderName_2443_, v___y_2451_, v___x_2456_, v___y_2458_, v___x_2459_, v___f_2450_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_);
}
}
else
{
lean_dec(v___y_2451_);
lean_dec_ref(v___f_2450_);
lean_dec_ref(v_binderType_2444_);
lean_dec(v_binderName_2443_);
struct lean_results_1 _res = {v___y_2453_, v___y_2454_};
return _res;
}
}
else
{
uint8_t v_tag_2466_; 
lean_dec_ref(v___f_2450_);
lean_dec_ref(v_binderType_2448_);
lean_dec_ref(v_binderType_2444_);
lean_dec(v_binderName_2443_);
v_tag_2466_ = 1;
struct lean_results_1 _res = {v___y_2451_, v_tag_2466_};
return _res;
}
}
else
{
lean_object* v___x_2467_; 
lean_dec(v___y_2446_);
lean_dec_ref(v_body_2445_);
lean_dec_ref(v_binderType_2444_);
lean_dec(v_binderName_2443_);
v___x_2467_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1);
return l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0(v___x_2467_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_);
}
}
else
{
uint8_t v_tag_2470_; 
lean_dec_ref(v_body_2445_);
lean_dec_ref(v_binderType_2444_);
lean_dec(v_binderName_2443_);
v_tag_2470_ = 1;
struct lean_results_1 _res = {v___y_2446_, v_tag_2470_};
return _res;
}
}
else
{
lean_object* v___y_2471_; uint8_t v___y_2472_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_e_2432_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_);
v___y_2471_ = _res.v0;
v___y_2472_ = _res.v1;
}
if (v___y_2472_ == 0)
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(v___y_2471_, v_expected_2433_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_);
}
else
{
uint8_t v_tag_2475_; 
lean_dec_ref(v_expected_2433_);
v_tag_2475_ = 1;
struct lean_results_1 _res = {v___y_2471_, v_tag_2475_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0(lean_object* v_body_2476_, lean_object* v_body_2477_, lean_object* v_x_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_){
_start:
{
uint8_t v___x_2488_; 
v___x_2488_ = l_Lean_Expr_hasLooseBVars(v_body_2476_);
if (v___x_2488_ == 0)
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(v_body_2477_, v_body_2476_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_, v___y_2485_, v___y_2486_);
}
else
{
lean_object* v___x_2491_; lean_object* v___y_2492_; uint8_t v___y_2493_; 
v___x_2491_ = lean_expr_instantiate1(v_body_2476_, v_x_2478_);
lean_dec_ref(v_body_2476_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_2491_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_, v___y_2485_, v___y_2486_);
v___y_2492_ = _res.v0;
v___y_2493_ = _res.v1;
}
if (v___y_2493_ == 0)
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(v_body_2477_, v___y_2492_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_, v___y_2485_, v___y_2486_);
}
else
{
uint8_t v_tag_2496_; 
lean_dec_ref(v_body_2477_);
v_tag_2496_ = 1;
struct lean_results_1 _res = {v___y_2492_, v_tag_2496_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___boxed(lean_object* v_e_2497_, lean_object* v_expected_2498_, lean_object* v_a_2499_, lean_object* v_a_2500_, lean_object* v_a_2501_, lean_object* v_a_2502_, lean_object* v_a_2503_, lean_object* v_a_2504_, lean_object* v_a_2505_, lean_object* v_a_2506_, lean_object* v_a_2507_){
_start:
{
lean_object* v_res_2508_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(v_e_2497_, v_expected_2498_, v_a_2499_, v_a_2500_, v_a_2501_, v_a_2502_, v_a_2503_, v_a_2504_, v_a_2505_, v_a_2506_);
v_res_2508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2508_, 0, _res.v0);
}
lean_dec(v_a_2506_);
lean_dec_ref(v_a_2505_);
lean_dec(v_a_2504_);
lean_dec_ref(v_a_2503_);
lean_dec(v_a_2502_);
lean_dec_ref(v_a_2501_);
lean_dec(v_a_2500_);
lean_dec_ref(v_a_2499_);
return v_res_2508_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(lean_object* v_t_2509_, lean_object* v_tf_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_){
_start:
{
lean_object* v_numCandidates_2520_; lean_object* v_cleanSuffix_2521_; lean_object* v___x_2522_; uint8_t v___x_2523_; 
v_numCandidates_2520_ = lean_ctor_get(v_a_2511_, 1);
v_cleanSuffix_2521_ = lean_ctor_get(v_a_2511_, 2);
v___x_2522_ = lean_unsigned_to_nat(0u);
v___x_2523_ = lean_nat_dec_lt(v___x_2522_, v_numCandidates_2520_);
if (v___x_2523_ == 0)
{
lean_dec_ref(v_tf_2510_);
goto v___jp_2517_;
}
else
{
lean_object* v___x_2524_; uint8_t v___x_2525_; 
v___x_2524_ = l_Lean_Expr_looseBVarRange(v_t_2509_);
v___x_2525_ = lean_nat_dec_le(v___x_2524_, v_cleanSuffix_2521_);
lean_dec(v___x_2524_);
if (v___x_2525_ == 0)
{
lean_object* v___x_2526_; lean_object* v___y_2527_; uint8_t v___y_2528_; 
v___x_2526_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_tf_2510_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
v___y_2527_ = _res.v0;
v___y_2528_ = _res.v1;
}
if (v___y_2528_ == 0)
{
uint8_t v_tag_2529_; 
lean_dec(v___y_2527_);
v_tag_2529_ = 0;
struct lean_results_1 _res = {v___x_2526_, v_tag_2529_};
return _res;
}
else
{
uint8_t v_tag_2530_; 
v_tag_2530_ = 1;
struct lean_results_1 _res = {v___y_2527_, v_tag_2530_};
return _res;
}
}
else
{
lean_dec_ref(v_tf_2510_);
goto v___jp_2517_;
}
}
v___jp_2517_:
{
lean_object* v___x_2518_; uint8_t v_tag_2519_; 
v___x_2518_ = lean_box(0);
v_tag_2519_ = 0;
struct lean_results_1 _res = {v___x_2518_, v_tag_2519_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg___boxed(lean_object* v_t_2531_, lean_object* v_tf_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_){
_start:
{
lean_object* v_res_2539_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(v_t_2531_, v_tf_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_);
v_res_2539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2539_, 0, _res.v0);
}
lean_dec(v_a_2537_);
lean_dec_ref(v_a_2536_);
lean_dec(v_a_2535_);
lean_dec_ref(v_a_2534_);
lean_dec_ref(v_a_2533_);
lean_dec_ref(v_t_2531_);
return v_res_2539_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain(lean_object* v_t_2540_, lean_object* v_tf_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_){
_start:
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(v_t_2540_, v_tf_2541_, v_a_2542_, v_a_2546_, v_a_2547_, v_a_2548_, v_a_2549_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___boxed(lean_object* v_t_2553_, lean_object* v_tf_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_){
_start:
{
lean_object* v_res_2564_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain(v_t_2553_, v_tf_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_);
v_res_2564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2564_, 0, _res.v0);
}
lean_dec(v_a_2562_);
lean_dec_ref(v_a_2561_);
lean_dec(v_a_2560_);
lean_dec_ref(v_a_2559_);
lean_dec(v_a_2558_);
lean_dec_ref(v_a_2557_);
lean_dec(v_a_2556_);
lean_dec_ref(v_a_2555_);
lean_dec_ref(v_t_2553_);
return v_res_2564_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1(void){
_start:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; 
v___x_2566_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_2567_ = lean_unsigned_to_nat(35u);
v___x_2568_ = lean_unsigned_to_nat(322u);
v___x_2569_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__0));
v___x_2570_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0));
v___x_2571_ = l_mkPanicMessageWithDecl(v___x_2570_, v___x_2569_, v___x_2568_, v___x_2567_, v___x_2566_);
return v___x_2571_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp(lean_object* v_f_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_, lean_object* v_a_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_){
_start:
{
lean_object* v___y_2583_; uint8_t v___y_2584_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_f_2572_, v_a_2574_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_, v_a_2581_);
v___y_2583_ = _res.v0;
v___y_2584_ = _res.v1;
}
if (v___y_2584_ == 0)
{
lean_object* v___y_2585_; uint8_t v___y_2586_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(v___y_2583_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_, v_a_2581_);
v___y_2585_ = _res.v0;
v___y_2586_ = _res.v1;
}
if (v___y_2586_ == 0)
{
if (lean_obj_tag(v___y_2585_) == 7)
{
lean_object* v_binderType_2587_; uint8_t v___x_2597_; 
v_binderType_2587_ = lean_ctor_get(v___y_2585_, 1);
lean_inc_ref(v_binderType_2587_);
lean_dec_ref_known(v___y_2585_, 3);
v___x_2597_ = l_Lean_Expr_hasLooseBVars(v_a_2573_);
if (v___x_2597_ == 0)
{
uint8_t v___x_2598_; 
v___x_2598_ = l_Lean_Expr_hasFVar(v_binderType_2587_);
if (v___x_2598_ == 0)
{
lean_object* v___x_2599_; uint8_t v_tag_2600_; 
lean_dec_ref(v_binderType_2587_);
lean_dec_ref(v_a_2573_);
v___x_2599_ = lean_box(0);
v_tag_2600_ = 0;
struct lean_results_1 _res = {v___x_2599_, v_tag_2600_};
return _res;
}
else
{
goto v___jp_2588_;
}
}
else
{
goto v___jp_2588_;
}
v___jp_2588_:
{
uint8_t v___x_2589_; 
v___x_2589_ = l_Lean_Expr_isLambda(v_a_2573_);
if (v___x_2589_ == 0)
{
lean_object* v___y_2590_; uint8_t v___y_2591_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_, v_a_2581_);
v___y_2590_ = _res.v0;
v___y_2591_ = _res.v1;
}
if (v___y_2591_ == 0)
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(v___y_2590_, v_binderType_2587_, v_a_2574_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_, v_a_2581_);
}
else
{
uint8_t v_tag_2594_; 
lean_dec_ref(v_binderType_2587_);
v_tag_2594_ = 1;
struct lean_results_1 _res = {v___y_2590_, v_tag_2594_};
return _res;
}
}
else
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(v_a_2573_, v_binderType_2587_, v_a_2574_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_, v_a_2581_);
}
}
}
else
{
lean_object* v___x_2601_; 
lean_dec(v___y_2585_);
lean_dec_ref(v_a_2573_);
v___x_2601_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1);
return l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0(v___x_2601_, v_a_2574_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_, v_a_2581_);
}
}
else
{
uint8_t v_tag_2604_; 
lean_dec_ref(v_a_2573_);
v_tag_2604_ = 1;
struct lean_results_1 _res = {v___y_2585_, v_tag_2604_};
return _res;
}
}
else
{
uint8_t v_tag_2605_; 
lean_dec_ref(v_a_2573_);
v_tag_2605_ = 1;
struct lean_results_1 _res = {v___y_2583_, v_tag_2605_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___boxed(lean_object* v_f_2606_, lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_, lean_object* v_a_2613_, lean_object* v_a_2614_, lean_object* v_a_2615_, lean_object* v_a_2616_){
_start:
{
lean_object* v_res_2617_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp(v_f_2606_, v_a_2607_, v_a_2608_, v_a_2609_, v_a_2610_, v_a_2611_, v_a_2612_, v_a_2613_, v_a_2614_, v_a_2615_);
v_res_2617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2617_, 0, _res.v0);
}
lean_dec(v_a_2615_);
lean_dec_ref(v_a_2614_);
lean_dec(v_a_2613_);
lean_dec_ref(v_a_2612_);
lean_dec(v_a_2611_);
lean_dec_ref(v_a_2610_);
lean_dec(v_a_2609_);
lean_dec_ref(v_a_2608_);
return v_res_2617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(lean_object* v_x_2618_, uint8_t v_bi_2619_, lean_object* v_t_2620_, lean_object* v_b_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_){
_start:
{
lean_object* v___y_2630_; lean_object* v___x_2634_; uint8_t v_debug_2635_; 
v___x_2634_ = lean_st_ref_get(v___y_2623_);
v_debug_2635_ = lean_ctor_get_uint8(v___x_2634_, sizeof(void*)*13);
lean_dec(v___x_2634_);
if (v_debug_2635_ == 0)
{
v___y_2630_ = v___y_2623_;
goto v___jp_2629_;
}
else
{
lean_object* v___y_2636_; uint8_t v___y_2637_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_2620_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
v___y_2636_ = _res.v0;
v___y_2637_ = _res.v1;
}
if (v___y_2637_ == 0)
{
lean_object* v___y_2638_; uint8_t v___y_2639_; 
lean_dec(v___y_2636_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
v___y_2638_ = _res.v0;
v___y_2639_ = _res.v1;
}
if (v___y_2639_ == 0)
{
lean_dec(v___y_2638_);
v___y_2630_ = v___y_2623_;
goto v___jp_2629_;
}
else
{
uint8_t v_tag_2640_; 
lean_dec_ref(v_b_2621_);
lean_dec_ref(v_t_2620_);
lean_dec(v_x_2618_);
v_tag_2640_ = 1;
struct lean_results_1 _res = {v___y_2638_, v_tag_2640_};
return _res;
}
}
else
{
uint8_t v_tag_2641_; 
lean_dec_ref(v_b_2621_);
lean_dec_ref(v_t_2620_);
lean_dec(v_x_2618_);
v_tag_2641_ = 1;
struct lean_results_1 _res = {v___y_2636_, v_tag_2641_};
return _res;
}
}
v___jp_2629_:
{
lean_object* v___x_2631_; 
v___x_2631_ = l_Lean_Expr_lam___override(v_x_2618_, v_t_2620_, v_b_2621_, v_bi_2619_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2631_, v___y_2630_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg___boxed(lean_object* v_x_2642_, lean_object* v_bi_2643_, lean_object* v_t_2644_, lean_object* v_b_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_){
_start:
{
uint8_t v_bi_boxed_2653_; lean_object* v_res_2654_; 
v_bi_boxed_2653_ = lean_unbox(v_bi_2643_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(v_x_2642_, v_bi_boxed_2653_, v_t_2644_, v_b_2645_, v___y_2646_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_, v___y_2651_);
v_res_2654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2654_, 0, _res.v0);
}
lean_dec(v___y_2651_);
lean_dec_ref(v___y_2650_);
lean_dec(v___y_2649_);
lean_dec_ref(v___y_2648_);
lean_dec(v___y_2647_);
lean_dec_ref(v___y_2646_);
return v_res_2654_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(lean_object* v_x_2655_, lean_object* v_t_2656_, lean_object* v_v_2657_, lean_object* v_b_2658_, uint8_t v_nondep_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_){
_start:
{
lean_object* v___y_2668_; lean_object* v___x_2672_; uint8_t v_debug_2673_; 
v___x_2672_ = lean_st_ref_get(v___y_2661_);
v_debug_2673_ = lean_ctor_get_uint8(v___x_2672_, sizeof(void*)*13);
lean_dec(v___x_2672_);
if (v_debug_2673_ == 0)
{
v___y_2668_ = v___y_2661_;
goto v___jp_2667_;
}
else
{
lean_object* v___y_2674_; uint8_t v___y_2675_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_2656_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_);
v___y_2674_ = _res.v0;
v___y_2675_ = _res.v1;
}
if (v___y_2675_ == 0)
{
lean_object* v___y_2676_; uint8_t v___y_2677_; 
lean_dec(v___y_2674_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_v_2657_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_);
v___y_2676_ = _res.v0;
v___y_2677_ = _res.v1;
}
if (v___y_2677_ == 0)
{
lean_object* v___y_2678_; uint8_t v___y_2679_; 
lean_dec(v___y_2676_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_2658_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_);
v___y_2678_ = _res.v0;
v___y_2679_ = _res.v1;
}
if (v___y_2679_ == 0)
{
lean_dec(v___y_2678_);
v___y_2668_ = v___y_2661_;
goto v___jp_2667_;
}
else
{
uint8_t v_tag_2680_; 
lean_dec_ref(v_b_2658_);
lean_dec_ref(v_v_2657_);
lean_dec_ref(v_t_2656_);
lean_dec(v_x_2655_);
v_tag_2680_ = 1;
struct lean_results_1 _res = {v___y_2678_, v_tag_2680_};
return _res;
}
}
else
{
uint8_t v_tag_2681_; 
lean_dec_ref(v_b_2658_);
lean_dec_ref(v_v_2657_);
lean_dec_ref(v_t_2656_);
lean_dec(v_x_2655_);
v_tag_2681_ = 1;
struct lean_results_1 _res = {v___y_2676_, v_tag_2681_};
return _res;
}
}
else
{
uint8_t v_tag_2682_; 
lean_dec_ref(v_b_2658_);
lean_dec_ref(v_v_2657_);
lean_dec_ref(v_t_2656_);
lean_dec(v_x_2655_);
v_tag_2682_ = 1;
struct lean_results_1 _res = {v___y_2674_, v_tag_2682_};
return _res;
}
}
v___jp_2667_:
{
lean_object* v___x_2669_; 
v___x_2669_ = l_Lean_Expr_letE___override(v_x_2655_, v_t_2656_, v_v_2657_, v_b_2658_, v_nondep_2659_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2669_, v___y_2668_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg___boxed(lean_object* v_x_2683_, lean_object* v_t_2684_, lean_object* v_v_2685_, lean_object* v_b_2686_, lean_object* v_nondep_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_){
_start:
{
uint8_t v_nondep_boxed_2695_; lean_object* v_res_2696_; 
v_nondep_boxed_2695_ = lean_unbox(v_nondep_2687_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_x_2683_, v_t_2684_, v_v_2685_, v_b_2686_, v_nondep_boxed_2695_, v___y_2688_, v___y_2689_, v___y_2690_, v___y_2691_, v___y_2692_, v___y_2693_);
v_res_2696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2696_, 0, _res.v0);
}
lean_dec(v___y_2693_);
lean_dec_ref(v___y_2692_);
lean_dec(v___y_2691_);
lean_dec_ref(v___y_2690_);
lean_dec(v___y_2689_);
lean_dec_ref(v___y_2688_);
return v_res_2696_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg(lean_object* v_k_2697_, lean_object* v_t_2698_){
_start:
{
if (!lean_is_scalar(v_t_2698_))
{
lean_object* v_k_2699_; lean_object* v_l_2700_; lean_object* v_r_2701_; uint8_t v___x_2702_; 
v_k_2699_ = lean_ctor_get(v_t_2698_, 1);
v_l_2700_ = lean_ctor_get(v_t_2698_, 3);
v_r_2701_ = lean_ctor_get(v_t_2698_, 4);
v___x_2702_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2697_, v_k_2699_);
switch(v___x_2702_)
{
case 0:
{
v_t_2698_ = v_l_2700_;
goto _start;
}
case 1:
{
uint8_t v___x_2704_; 
v___x_2704_ = 1;
return v___x_2704_;
}
case 2:
{
v_t_2698_ = v_r_2701_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_2706_; 
v___x_2706_ = 0;
return v___x_2706_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg___boxed(lean_object* v_k_2707_, lean_object* v_t_2708_){
_start:
{
uint8_t v_res_2709_; lean_object* v_r_2710_; 
v_res_2709_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg(v_k_2707_, v_t_2708_);
lean_dec(v_t_2708_);
lean_dec(v_k_2707_);
v_r_2710_ = lean_box(v_res_2709_);
return v_r_2710_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(lean_object* v_x_2711_, uint8_t v_bi_2712_, lean_object* v_t_2713_, lean_object* v_b_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_){
_start:
{
lean_object* v___y_2723_; lean_object* v___x_2727_; uint8_t v_debug_2728_; 
v___x_2727_ = lean_st_ref_get(v___y_2716_);
v_debug_2728_ = lean_ctor_get_uint8(v___x_2727_, sizeof(void*)*13);
lean_dec(v___x_2727_);
if (v_debug_2728_ == 0)
{
v___y_2723_ = v___y_2716_;
goto v___jp_2722_;
}
else
{
lean_object* v___y_2729_; uint8_t v___y_2730_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_2713_, v___y_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_, v___y_2720_);
v___y_2729_ = _res.v0;
v___y_2730_ = _res.v1;
}
if (v___y_2730_ == 0)
{
lean_object* v___y_2731_; uint8_t v___y_2732_; 
lean_dec(v___y_2729_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_2714_, v___y_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_, v___y_2720_);
v___y_2731_ = _res.v0;
v___y_2732_ = _res.v1;
}
if (v___y_2732_ == 0)
{
lean_dec(v___y_2731_);
v___y_2723_ = v___y_2716_;
goto v___jp_2722_;
}
else
{
uint8_t v_tag_2733_; 
lean_dec_ref(v_b_2714_);
lean_dec_ref(v_t_2713_);
lean_dec(v_x_2711_);
v_tag_2733_ = 1;
struct lean_results_1 _res = {v___y_2731_, v_tag_2733_};
return _res;
}
}
else
{
uint8_t v_tag_2734_; 
lean_dec_ref(v_b_2714_);
lean_dec_ref(v_t_2713_);
lean_dec(v_x_2711_);
v_tag_2734_ = 1;
struct lean_results_1 _res = {v___y_2729_, v_tag_2734_};
return _res;
}
}
v___jp_2722_:
{
lean_object* v___x_2724_; 
v___x_2724_ = l_Lean_Expr_forallE___override(v_x_2711_, v_t_2713_, v_b_2714_, v_bi_2712_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2724_, v___y_2723_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg___boxed(lean_object* v_x_2735_, lean_object* v_bi_2736_, lean_object* v_t_2737_, lean_object* v_b_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_){
_start:
{
uint8_t v_bi_boxed_2746_; lean_object* v_res_2747_; 
v_bi_boxed_2746_ = lean_unbox(v_bi_2736_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(v_x_2735_, v_bi_boxed_2746_, v_t_2737_, v_b_2738_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_);
v_res_2747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2747_, 0, _res.v0);
}
lean_dec(v___y_2744_);
lean_dec_ref(v___y_2743_);
lean_dec(v___y_2742_);
lean_dec_ref(v___y_2741_);
lean_dec(v___y_2740_);
lean_dec_ref(v___y_2739_);
return v_res_2747_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg(lean_object* v_d_2748_, lean_object* v_e_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_){
_start:
{
lean_object* v___y_2758_; lean_object* v___x_2762_; uint8_t v_debug_2763_; 
v___x_2762_ = lean_st_ref_get(v___y_2751_);
v_debug_2763_ = lean_ctor_get_uint8(v___x_2762_, sizeof(void*)*13);
lean_dec(v___x_2762_);
if (v_debug_2763_ == 0)
{
v___y_2758_ = v___y_2751_;
goto v___jp_2757_;
}
else
{
lean_object* v___y_2764_; uint8_t v___y_2765_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_e_2749_, v___y_2750_, v___y_2751_, v___y_2752_, v___y_2753_, v___y_2754_, v___y_2755_);
v___y_2764_ = _res.v0;
v___y_2765_ = _res.v1;
}
if (v___y_2765_ == 0)
{
lean_dec(v___y_2764_);
v___y_2758_ = v___y_2751_;
goto v___jp_2757_;
}
else
{
uint8_t v_tag_2766_; 
lean_dec_ref(v_e_2749_);
lean_dec(v_d_2748_);
v_tag_2766_ = 1;
struct lean_results_1 _res = {v___y_2764_, v_tag_2766_};
return _res;
}
}
v___jp_2757_:
{
lean_object* v___x_2759_; 
v___x_2759_ = l_Lean_Expr_mdata___override(v_d_2748_, v_e_2749_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2759_, v___y_2758_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg___boxed(lean_object* v_d_2767_, lean_object* v_e_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_){
_start:
{
lean_object* v_res_2776_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg(v_d_2767_, v_e_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_);
v_res_2776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2776_, 0, _res.v0);
}
lean_dec(v___y_2774_);
lean_dec_ref(v___y_2773_);
lean_dec(v___y_2772_);
lean_dec_ref(v___y_2771_);
lean_dec(v___y_2770_);
lean_dec_ref(v___y_2769_);
return v_res_2776_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg(lean_object* v_structName_2777_, lean_object* v_idx_2778_, lean_object* v_struct_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_){
_start:
{
lean_object* v___y_2788_; lean_object* v___x_2792_; uint8_t v_debug_2793_; 
v___x_2792_ = lean_st_ref_get(v___y_2781_);
v_debug_2793_ = lean_ctor_get_uint8(v___x_2792_, sizeof(void*)*13);
lean_dec(v___x_2792_);
if (v_debug_2793_ == 0)
{
v___y_2788_ = v___y_2781_;
goto v___jp_2787_;
}
else
{
lean_object* v___y_2794_; uint8_t v___y_2795_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_struct_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_);
v___y_2794_ = _res.v0;
v___y_2795_ = _res.v1;
}
if (v___y_2795_ == 0)
{
lean_dec(v___y_2794_);
v___y_2788_ = v___y_2781_;
goto v___jp_2787_;
}
else
{
uint8_t v_tag_2796_; 
lean_dec_ref(v_struct_2779_);
lean_dec(v_idx_2778_);
lean_dec(v_structName_2777_);
v_tag_2796_ = 1;
struct lean_results_1 _res = {v___y_2794_, v_tag_2796_};
return _res;
}
}
v___jp_2787_:
{
lean_object* v___x_2789_; 
v___x_2789_ = l_Lean_Expr_proj___override(v_structName_2777_, v_idx_2778_, v_struct_2779_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2789_, v___y_2788_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg___boxed(lean_object* v_structName_2797_, lean_object* v_idx_2798_, lean_object* v_struct_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_){
_start:
{
lean_object* v_res_2807_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg(v_structName_2797_, v_idx_2798_, v_struct_2799_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_, v___y_2805_);
v_res_2807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2807_, 0, _res.v0);
}
lean_dec(v___y_2805_);
lean_dec_ref(v___y_2804_);
lean_dec(v___y_2803_);
lean_dec_ref(v___y_2802_);
lean_dec(v___y_2801_);
lean_dec_ref(v___y_2800_);
return v_res_2807_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(lean_object* v_f_2808_, lean_object* v_a_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_){
_start:
{
lean_object* v___y_2818_; lean_object* v___x_2822_; uint8_t v_debug_2823_; 
v___x_2822_ = lean_st_ref_get(v___y_2811_);
v_debug_2823_ = lean_ctor_get_uint8(v___x_2822_, sizeof(void*)*13);
lean_dec(v___x_2822_);
if (v_debug_2823_ == 0)
{
v___y_2818_ = v___y_2811_;
goto v___jp_2817_;
}
else
{
lean_object* v___y_2824_; uint8_t v___y_2825_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_2808_, v___y_2810_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_);
v___y_2824_ = _res.v0;
v___y_2825_ = _res.v1;
}
if (v___y_2825_ == 0)
{
lean_object* v___y_2826_; uint8_t v___y_2827_; 
lean_dec(v___y_2824_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_2809_, v___y_2810_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_);
v___y_2826_ = _res.v0;
v___y_2827_ = _res.v1;
}
if (v___y_2827_ == 0)
{
lean_dec(v___y_2826_);
v___y_2818_ = v___y_2811_;
goto v___jp_2817_;
}
else
{
uint8_t v_tag_2828_; 
lean_dec_ref(v_a_2809_);
lean_dec_ref(v_f_2808_);
v_tag_2828_ = 1;
struct lean_results_1 _res = {v___y_2826_, v_tag_2828_};
return _res;
}
}
else
{
uint8_t v_tag_2829_; 
lean_dec_ref(v_a_2809_);
lean_dec_ref(v_f_2808_);
v_tag_2829_ = 1;
struct lean_results_1 _res = {v___y_2824_, v_tag_2829_};
return _res;
}
}
v___jp_2817_:
{
lean_object* v___x_2819_; 
v___x_2819_ = l_Lean_Expr_app___override(v_f_2808_, v_a_2809_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2819_, v___y_2818_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg___boxed(lean_object* v_f_2830_, lean_object* v_a_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_){
_start:
{
lean_object* v_res_2839_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(v_f_2830_, v_a_2831_, v___y_2832_, v___y_2833_, v___y_2834_, v___y_2835_, v___y_2836_, v___y_2837_);
v_res_2839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2839_, 0, _res.v0);
}
lean_dec(v___y_2837_);
lean_dec_ref(v___y_2836_);
lean_dec(v___y_2835_);
lean_dec_ref(v___y_2834_);
lean_dec(v___y_2833_);
lean_dec_ref(v___y_2832_);
return v_res_2839_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0(lean_object* v_a_2840_, lean_object* v_visited_2841_, lean_object* v_types_2842_, lean_object* v_subst_2843_, lean_object* v_a_x3f_2844_){
_start:
{
lean_object* v___x_2846_; lean_object* v_visitedClosed_2847_; lean_object* v_hasDepLetCache_2848_; lean_object* v_numConverted_2849_; lean_object* v___x_2851_; uint8_t v_isShared_2852_; uint8_t v_isSharedCheck_2859_; 
v___x_2846_ = lean_st_ref_take(v_a_2840_);
v_visitedClosed_2847_ = lean_ctor_get(v___x_2846_, 3);
v_hasDepLetCache_2848_ = lean_ctor_get(v___x_2846_, 4);
v_numConverted_2849_ = lean_ctor_get(v___x_2846_, 5);
v_isSharedCheck_2859_ = !lean_is_exclusive(v___x_2846_);
if (v_isSharedCheck_2859_ == 0)
{
lean_object* v_unused_2860_; lean_object* v_unused_2861_; lean_object* v_unused_2862_; 
v_unused_2860_ = lean_ctor_get(v___x_2846_, 2);
lean_dec(v_unused_2860_);
v_unused_2861_ = lean_ctor_get(v___x_2846_, 1);
lean_dec(v_unused_2861_);
v_unused_2862_ = lean_ctor_get(v___x_2846_, 0);
lean_dec(v_unused_2862_);
v___x_2851_ = v___x_2846_;
v_isShared_2852_ = v_isSharedCheck_2859_;
goto v_resetjp_2850_;
}
else
{
lean_inc(v_numConverted_2849_);
lean_inc(v_hasDepLetCache_2848_);
lean_inc(v_visitedClosed_2847_);
lean_dec(v___x_2846_);
v___x_2851_ = lean_box(0);
v_isShared_2852_ = v_isSharedCheck_2859_;
goto v_resetjp_2850_;
}
v_resetjp_2850_:
{
lean_object* v___x_2853_; lean_object* v___x_2855_; 
v___x_2853_ = lean_box(0);
if (v_isShared_2852_ == 0)
{
lean_ctor_set(v___x_2851_, 2, v_subst_2843_);
lean_ctor_set(v___x_2851_, 1, v_types_2842_);
lean_ctor_set(v___x_2851_, 0, v_visited_2841_);
v___x_2855_ = v___x_2851_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2858_; 
v_reuseFailAlloc_2858_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2858_, 0, v_visited_2841_);
lean_ctor_set(v_reuseFailAlloc_2858_, 1, v_types_2842_);
lean_ctor_set(v_reuseFailAlloc_2858_, 2, v_subst_2843_);
lean_ctor_set(v_reuseFailAlloc_2858_, 3, v_visitedClosed_2847_);
lean_ctor_set(v_reuseFailAlloc_2858_, 4, v_hasDepLetCache_2848_);
lean_ctor_set(v_reuseFailAlloc_2858_, 5, v_numConverted_2849_);
v___x_2855_ = v_reuseFailAlloc_2858_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
lean_object* v___x_2856_; uint8_t v_tag_2857_; 
v___x_2856_ = lean_st_ref_put(v_a_2840_, v___x_2855_);
v_tag_2857_ = 0;
struct lean_results_1 _res = {v___x_2853_, v_tag_2857_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0___boxed(lean_object* v_a_2863_, lean_object* v_visited_2864_, lean_object* v_types_2865_, lean_object* v_subst_2866_, lean_object* v_a_x3f_2867_, lean_object* v___y_2868_){
_start:
{
lean_object* v_res_2869_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0(v_a_2863_, v_visited_2864_, v_types_2865_, v_subst_2866_, v_a_x3f_2867_);
v_res_2869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2869_, 0, _res.v0);
}
lean_dec(v_a_x3f_2867_);
lean_dec(v_a_2863_);
return v_res_2869_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0(void){
_start:
{
lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; 
v___x_2870_ = lean_unsigned_to_nat(32u);
v___x_2871_ = lean_mk_empty_array_with_capacity(v___x_2870_);
v___x_2872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2872_, 0, v___x_2871_);
return v___x_2872_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1(void){
_start:
{
size_t v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; 
v___x_2873_ = ((size_t)5ULL);
v___x_2874_ = lean_unsigned_to_nat(0u);
v___x_2875_ = lean_unsigned_to_nat(32u);
v___x_2876_ = lean_mk_empty_array_with_capacity(v___x_2875_);
v___x_2877_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0);
v___x_2878_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2878_, 0, v___x_2877_);
lean_ctor_set(v___x_2878_, 1, v___x_2876_);
lean_ctor_set(v___x_2878_, 2, v___x_2874_);
lean_ctor_set(v___x_2878_, 3, v___x_2874_);
lean_ctor_set_usize(v___x_2878_, 4, v___x_2873_);
return v___x_2878_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2(void){
_start:
{
lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2879_ = lean_unsigned_to_nat(0u);
v___x_2880_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1);
v___x_2881_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2881_, 0, v___x_2880_);
lean_ctor_set(v___x_2881_, 1, v___x_2879_);
lean_ctor_set(v___x_2881_, 2, v___x_2879_);
return v___x_2881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0___boxed(lean_object* v_body_2882_, lean_object* v_binderType_2883_, lean_object* v_a_2884_, lean_object* v_binderName_2885_, lean_object* v_binderInfo_2886_, lean_object* v_e_2887_, lean_object* v_x_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_){
_start:
{
uint8_t v_binderInfo_67205__boxed_2898_; lean_object* v_res_2899_; 
v_binderInfo_67205__boxed_2898_ = lean_unbox(v_binderInfo_2886_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0(v_body_2882_, v_binderType_2883_, v_a_2884_, v_binderName_2885_, v_binderInfo_67205__boxed_2898_, v_e_2887_, v_x_2888_, v___y_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_);
v_res_2899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2899_, 0, _res.v0);
}
lean_dec(v___y_2896_);
lean_dec_ref(v___y_2895_);
lean_dec(v___y_2894_);
lean_dec_ref(v___y_2893_);
lean_dec(v___y_2892_);
lean_dec_ref(v___y_2891_);
lean_dec(v___y_2890_);
lean_dec_ref(v___y_2889_);
lean_dec_ref(v_x_2888_);
lean_dec_ref(v_binderType_2883_);
return v_res_2899_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0(lean_object* v_body_2900_, lean_object* v_binderType_2901_, lean_object* v_a_2902_, lean_object* v_binderName_2903_, uint8_t v_binderInfo_2904_, lean_object* v_e_2905_, lean_object* v_x_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_){
_start:
{
lean_object* v___y_2916_; uint8_t v___y_2917_; 
lean_inc_ref(v_body_2900_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall(v_body_2900_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
v___y_2916_ = _res.v0;
v___y_2917_ = _res.v1;
}
if (v___y_2917_ == 0)
{
size_t v___x_2918_; size_t v___x_2919_; uint8_t v___x_2920_; 
v___x_2918_ = lean_ptr_addr(v_binderType_2901_);
v___x_2919_ = lean_ptr_addr(v_a_2902_);
v___x_2920_ = lean_usize_dec_eq(v___x_2918_, v___x_2919_);
if (v___x_2920_ == 0)
{
lean_dec_ref(v_e_2905_);
lean_dec_ref(v_body_2900_);
return l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(v_binderName_2903_, v_binderInfo_2904_, v_a_2902_, v___y_2916_, v___y_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
}
else
{
size_t v___x_2923_; size_t v___x_2924_; uint8_t v___x_2925_; 
v___x_2923_ = lean_ptr_addr(v_body_2900_);
lean_dec_ref(v_body_2900_);
v___x_2924_ = lean_ptr_addr(v___y_2916_);
v___x_2925_ = lean_usize_dec_eq(v___x_2923_, v___x_2924_);
if (v___x_2925_ == 0)
{
lean_dec_ref(v_e_2905_);
return l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(v_binderName_2903_, v_binderInfo_2904_, v_a_2902_, v___y_2916_, v___y_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
}
else
{
uint8_t v_tag_2928_; 
lean_dec(v___y_2916_);
lean_dec(v_binderName_2903_);
lean_dec_ref(v_a_2902_);
v_tag_2928_ = 0;
struct lean_results_1 _res = {v_e_2905_, v_tag_2928_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_2905_);
lean_dec(v_binderName_2903_);
lean_dec_ref(v_a_2902_);
lean_dec_ref(v_body_2900_);
struct lean_results_1 _res = {v___y_2916_, v___y_2917_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0___boxed(lean_object* v_body_2929_, lean_object* v_binderType_2930_, lean_object* v_a_2931_, lean_object* v_binderName_2932_, lean_object* v_binderInfo_2933_, lean_object* v_e_2934_, lean_object* v_x_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_){
_start:
{
uint8_t v_binderInfo_67233__boxed_2945_; lean_object* v_res_2946_; 
v_binderInfo_67233__boxed_2945_ = lean_unbox(v_binderInfo_2933_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0(v_body_2929_, v_binderType_2930_, v_a_2931_, v_binderName_2932_, v_binderInfo_67233__boxed_2945_, v_e_2934_, v_x_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_, v___y_2940_, v___y_2941_, v___y_2942_, v___y_2943_);
v_res_2946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2946_, 0, _res.v0);
}
lean_dec(v___y_2943_);
lean_dec_ref(v___y_2942_);
lean_dec(v___y_2941_);
lean_dec_ref(v___y_2940_);
lean_dec(v___y_2939_);
lean_dec_ref(v___y_2938_);
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec_ref(v_x_2935_);
lean_dec_ref(v_binderType_2930_);
return v_res_2946_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall(lean_object* v_e_2947_, lean_object* v_a_2948_, lean_object* v_a_2949_, lean_object* v_a_2950_, lean_object* v_a_2951_, lean_object* v_a_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_, lean_object* v_a_2955_){
_start:
{
if (lean_ptr_tag(v_e_2947_) == 7)
{
lean_object* v_binderName_2957_; lean_object* v_binderType_2958_; lean_object* v_body_2959_; uint8_t v_binderInfo_2960_; lean_object* v___y_2961_; uint8_t v___y_2962_; 
v_binderName_2957_ = lean_ctor_get(v_e_2947_, 0);
lean_inc(v_binderName_2957_);
v_binderType_2958_ = lean_ctor_get(v_e_2947_, 1);
lean_inc_ref_n(v_binderType_2958_, 2);
v_body_2959_ = lean_ctor_get(v_e_2947_, 2);
lean_inc_ref(v_body_2959_);
v_binderInfo_2960_ = lean_ctor_get_uint8(v_e_2947_, sizeof(void*)*3 + 8);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_binderType_2958_, v_a_2948_, v_a_2949_, v_a_2950_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_, v_a_2955_);
v___y_2961_ = _res.v0;
v___y_2962_ = _res.v1;
}
if (v___y_2962_ == 0)
{
lean_object* v___x_2963_; lean_object* v___f_2964_; lean_object* v___y_2965_; uint8_t v___y_2966_; 
v___x_2963_ = lean_box(v_binderInfo_2960_);
lean_inc(v_binderName_2957_);
lean_inc(v___y_2961_);
lean_inc_ref(v_binderType_2958_);
v___f_2964_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0___boxed), 16, 6);
lean_closure_set(v___f_2964_, 0, v_body_2959_);
lean_closure_set(v___f_2964_, 1, v_binderType_2958_);
lean_closure_set(v___f_2964_, 2, v___y_2961_);
lean_closure_set(v___f_2964_, 3, v_binderName_2957_);
lean_closure_set(v___f_2964_, 4, v___x_2963_);
lean_closure_set(v___f_2964_, 5, v_e_2947_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v___y_2961_, v_a_2948_, v_a_2949_, v_a_2950_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_, v_a_2955_);
v___y_2965_ = _res.v0;
v___y_2966_ = _res.v1;
}
if (v___y_2966_ == 0)
{
lean_object* v___y_2967_; uint8_t v___y_2968_; 
lean_inc(v___y_2965_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(v_binderType_2958_, v___y_2965_, v_a_2948_, v_a_2952_, v_a_2953_, v_a_2954_, v_a_2955_);
v___y_2967_ = _res.v0;
v___y_2968_ = _res.v1;
}
if (v___y_2968_ == 0)
{
lean_object* v_cleanSuffix_2969_; lean_object* v___x_2970_; uint8_t v___y_2972_; lean_object* v___x_2976_; uint8_t v___x_2977_; 
lean_dec(v___y_2967_);
v_cleanSuffix_2969_ = lean_ctor_get(v_a_2948_, 2);
v___x_2970_ = lean_box(0);
v___x_2976_ = l_Lean_Expr_looseBVarRange(v_binderType_2958_);
lean_dec_ref(v_binderType_2958_);
v___x_2977_ = lean_nat_dec_le(v___x_2976_, v_cleanSuffix_2969_);
lean_dec(v___x_2976_);
if (v___x_2977_ == 0)
{
uint8_t v___x_2978_; 
v___x_2978_ = 1;
v___y_2972_ = v___x_2978_;
goto v___jp_2971_;
}
else
{
uint8_t v___x_2979_; 
v___x_2979_ = 0;
v___y_2972_ = v___x_2979_;
goto v___jp_2971_;
}
v___jp_2971_:
{
uint8_t v___x_2973_; 
v___x_2973_ = 0;
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_binderName_2957_, v___y_2965_, v___x_2970_, v___y_2972_, v___x_2973_, v___f_2964_, v_a_2948_, v_a_2949_, v_a_2950_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_, v_a_2955_);
}
}
else
{
uint8_t v_tag_2980_; 
lean_dec(v___y_2965_);
lean_dec_ref(v___f_2964_);
lean_dec_ref(v_binderType_2958_);
lean_dec(v_binderName_2957_);
v_tag_2980_ = 1;
struct lean_results_1 _res = {v___y_2967_, v_tag_2980_};
return _res;
}
}
else
{
lean_dec_ref(v___f_2964_);
lean_dec_ref(v_binderType_2958_);
lean_dec(v_binderName_2957_);
struct lean_results_1 _res = {v___y_2965_, v___y_2966_};
return _res;
}
}
else
{
lean_dec_ref(v_body_2959_);
lean_dec_ref(v_binderType_2958_);
lean_dec_ref_known(v_e_2947_, 3);
lean_dec(v_binderName_2957_);
struct lean_results_1 _res = {v___y_2961_, v___y_2962_};
return _res;
}
}
else
{
lean_object* v___y_2981_; uint8_t v___y_2982_; 
lean_inc_ref(v_e_2947_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_e_2947_, v_a_2948_, v_a_2949_, v_a_2950_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_, v_a_2955_);
v___y_2981_ = _res.v0;
v___y_2982_ = _res.v1;
}
if (v___y_2982_ == 0)
{
lean_object* v_numCandidates_2983_; lean_object* v_cleanSuffix_2984_; lean_object* v___x_2985_; uint8_t v___x_2986_; 
v_numCandidates_2983_ = lean_ctor_get(v_a_2948_, 1);
v_cleanSuffix_2984_ = lean_ctor_get(v_a_2948_, 2);
v___x_2985_ = lean_unsigned_to_nat(0u);
v___x_2986_ = lean_nat_dec_lt(v___x_2985_, v_numCandidates_2983_);
if (v___x_2986_ == 0)
{
lean_dec_ref(v_e_2947_);
struct lean_results_1 _res = {v___y_2981_, v___y_2982_};
return _res;
}
else
{
lean_object* v___x_2987_; uint8_t v___x_2988_; 
v___x_2987_ = l_Lean_Expr_looseBVarRange(v_e_2947_);
lean_dec_ref(v_e_2947_);
v___x_2988_ = lean_nat_dec_le(v___x_2987_, v_cleanSuffix_2984_);
lean_dec(v___x_2987_);
if (v___x_2988_ == 0)
{
lean_object* v___y_2989_; uint8_t v___y_2990_; 
lean_inc(v___y_2981_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v___y_2981_, v_a_2948_, v_a_2949_, v_a_2950_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_, v_a_2955_);
v___y_2989_ = _res.v0;
v___y_2990_ = _res.v1;
}
if (v___y_2990_ == 0)
{
lean_object* v___y_2991_; uint8_t v___y_2992_; 
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_2989_, v_a_2952_, v_a_2953_, v_a_2954_, v_a_2955_);
v___y_2991_ = _res.v0;
v___y_2992_ = _res.v1;
}
if (v___y_2992_ == 0)
{
uint8_t v_tag_2993_; 
lean_dec(v___y_2991_);
v_tag_2993_ = 0;
struct lean_results_1 _res = {v___y_2981_, v_tag_2993_};
return _res;
}
else
{
uint8_t v_tag_2994_; 
lean_dec(v___y_2981_);
v_tag_2994_ = 1;
struct lean_results_1 _res = {v___y_2991_, v_tag_2994_};
return _res;
}
}
else
{
lean_dec(v___y_2981_);
struct lean_results_1 _res = {v___y_2989_, v___y_2990_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2981_, v___y_2982_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_2947_);
struct lean_results_1 _res = {v___y_2981_, v___y_2982_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1(lean_object* v_body_2995_, lean_object* v_type_2996_, lean_object* v_a_2997_, lean_object* v_declName_2998_, lean_object* v_a_2999_, uint8_t v_nondep_3000_, lean_object* v_value_3001_, lean_object* v_e_3002_, uint8_t v___y_3003_, lean_object* v_x_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_){
_start:
{
lean_object* v___y_3014_; uint8_t v___y_3015_; 
lean_inc_ref(v_body_2995_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_body_2995_, v___y_3005_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_);
v___y_3014_ = _res.v0;
v___y_3015_ = _res.v1;
}
if (v___y_3015_ == 0)
{
lean_object* v___y_3017_; lean_object* v___y_3018_; lean_object* v___y_3019_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v___y_3022_; uint8_t v_nondep_x27_3040_; lean_object* v___y_3041_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3051_; uint8_t v___y_3052_; 
{
struct lean_results_1 _res = l_Lean_Meta_getZetaDeltaFVarIds___redArg(v___y_3010_);
v___y_3051_ = _res.v0;
v___y_3052_ = _res.v1;
}
if (v___y_3052_ == 0)
{
uint8_t v___x_3053_; 
v___x_3053_ = 1;
if (v_nondep_3000_ == 0)
{
if (v___y_3003_ == 0)
{
lean_dec(v___y_3051_);
v_nondep_x27_3040_ = v_nondep_3000_;
v___y_3041_ = v___y_3007_;
v___y_3042_ = v___y_3008_;
v___y_3043_ = v___y_3009_;
v___y_3044_ = v___y_3010_;
v___y_3045_ = v___y_3011_;
v___y_3046_ = v___y_3012_;
goto v___jp_3039_;
}
else
{
lean_object* v___x_3054_; uint8_t v___x_3055_; 
v___x_3054_ = l_Lean_Expr_fvarId_x21(v_x_3004_);
v___x_3055_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg(v___x_3054_, v___y_3051_);
lean_dec(v___y_3051_);
lean_dec(v___x_3054_);
if (v___x_3055_ == 0)
{
lean_object* v___x_3056_; lean_object* v_visited_3057_; lean_object* v_types_3058_; lean_object* v_subst_3059_; lean_object* v_visitedClosed_3060_; lean_object* v_hasDepLetCache_3061_; lean_object* v_numConverted_3062_; lean_object* v___x_3064_; uint8_t v_isShared_3065_; uint8_t v_isSharedCheck_3072_; 
v___x_3056_ = lean_st_ref_take(v___y_3006_);
v_visited_3057_ = lean_ctor_get(v___x_3056_, 0);
v_types_3058_ = lean_ctor_get(v___x_3056_, 1);
v_subst_3059_ = lean_ctor_get(v___x_3056_, 2);
v_visitedClosed_3060_ = lean_ctor_get(v___x_3056_, 3);
v_hasDepLetCache_3061_ = lean_ctor_get(v___x_3056_, 4);
v_numConverted_3062_ = lean_ctor_get(v___x_3056_, 5);
v_isSharedCheck_3072_ = !lean_is_exclusive(v___x_3056_);
if (v_isSharedCheck_3072_ == 0)
{
v___x_3064_ = v___x_3056_;
v_isShared_3065_ = v_isSharedCheck_3072_;
goto v_resetjp_3063_;
}
else
{
lean_inc(v_numConverted_3062_);
lean_inc(v_hasDepLetCache_3061_);
lean_inc(v_visitedClosed_3060_);
lean_inc(v_subst_3059_);
lean_inc(v_types_3058_);
lean_inc(v_visited_3057_);
lean_dec(v___x_3056_);
v___x_3064_ = lean_box(0);
v_isShared_3065_ = v_isSharedCheck_3072_;
goto v_resetjp_3063_;
}
v_resetjp_3063_:
{
lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3069_; 
v___x_3066_ = lean_unsigned_to_nat(1u);
v___x_3067_ = lean_nat_add(v_numConverted_3062_, v___x_3066_);
lean_dec(v_numConverted_3062_);
if (v_isShared_3065_ == 0)
{
lean_ctor_set(v___x_3064_, 5, v___x_3067_);
v___x_3069_ = v___x_3064_;
goto v_reusejp_3068_;
}
else
{
lean_object* v_reuseFailAlloc_3071_; 
v_reuseFailAlloc_3071_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3071_, 0, v_visited_3057_);
lean_ctor_set(v_reuseFailAlloc_3071_, 1, v_types_3058_);
lean_ctor_set(v_reuseFailAlloc_3071_, 2, v_subst_3059_);
lean_ctor_set(v_reuseFailAlloc_3071_, 3, v_visitedClosed_3060_);
lean_ctor_set(v_reuseFailAlloc_3071_, 4, v_hasDepLetCache_3061_);
lean_ctor_set(v_reuseFailAlloc_3071_, 5, v___x_3067_);
v___x_3069_ = v_reuseFailAlloc_3071_;
goto v_reusejp_3068_;
}
v_reusejp_3068_:
{
lean_object* v___x_3070_; 
v___x_3070_ = lean_st_ref_put(v___y_3006_, v___x_3069_);
v_nondep_x27_3040_ = v___x_3053_;
v___y_3041_ = v___y_3007_;
v___y_3042_ = v___y_3008_;
v___y_3043_ = v___y_3009_;
v___y_3044_ = v___y_3010_;
v___y_3045_ = v___y_3011_;
v___y_3046_ = v___y_3012_;
goto v___jp_3039_;
}
}
}
else
{
v_nondep_x27_3040_ = v_nondep_3000_;
v___y_3041_ = v___y_3007_;
v___y_3042_ = v___y_3008_;
v___y_3043_ = v___y_3009_;
v___y_3044_ = v___y_3010_;
v___y_3045_ = v___y_3011_;
v___y_3046_ = v___y_3012_;
goto v___jp_3039_;
}
}
}
else
{
lean_dec(v___y_3051_);
v_nondep_x27_3040_ = v___x_3053_;
v___y_3041_ = v___y_3007_;
v___y_3042_ = v___y_3008_;
v___y_3043_ = v___y_3009_;
v___y_3044_ = v___y_3010_;
v___y_3045_ = v___y_3011_;
v___y_3046_ = v___y_3012_;
goto v___jp_3039_;
}
}
else
{
uint8_t v_tag_3073_; 
lean_dec(v___y_3014_);
lean_dec_ref(v_e_3002_);
lean_dec_ref(v_a_2999_);
lean_dec(v_declName_2998_);
lean_dec_ref(v_a_2997_);
lean_dec_ref(v_body_2995_);
v_tag_3073_ = 1;
struct lean_results_1 _res = {v___y_3051_, v_tag_3073_};
return _res;
}
v___jp_3016_:
{
size_t v___x_3023_; size_t v___x_3024_; uint8_t v___x_3025_; 
v___x_3023_ = lean_ptr_addr(v_type_2996_);
v___x_3024_ = lean_ptr_addr(v_a_2997_);
v___x_3025_ = lean_usize_dec_eq(v___x_3023_, v___x_3024_);
if (v___x_3025_ == 0)
{
lean_dec_ref(v_e_3002_);
lean_dec_ref(v_body_2995_);
return l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_declName_2998_, v_a_2997_, v_a_2999_, v___y_3014_, v_nondep_3000_, v___y_3022_, v___y_3021_, v___y_3017_, v___y_3020_, v___y_3018_, v___y_3019_);
}
else
{
size_t v___x_3028_; size_t v___x_3029_; uint8_t v___x_3030_; 
v___x_3028_ = lean_ptr_addr(v_value_3001_);
v___x_3029_ = lean_ptr_addr(v_a_2999_);
v___x_3030_ = lean_usize_dec_eq(v___x_3028_, v___x_3029_);
if (v___x_3030_ == 0)
{
lean_dec_ref(v_e_3002_);
lean_dec_ref(v_body_2995_);
return l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_declName_2998_, v_a_2997_, v_a_2999_, v___y_3014_, v_nondep_3000_, v___y_3022_, v___y_3021_, v___y_3017_, v___y_3020_, v___y_3018_, v___y_3019_);
}
else
{
size_t v___x_3033_; size_t v___x_3034_; uint8_t v___x_3035_; 
v___x_3033_ = lean_ptr_addr(v_body_2995_);
lean_dec_ref(v_body_2995_);
v___x_3034_ = lean_ptr_addr(v___y_3014_);
v___x_3035_ = lean_usize_dec_eq(v___x_3033_, v___x_3034_);
if (v___x_3035_ == 0)
{
lean_dec_ref(v_e_3002_);
return l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_declName_2998_, v_a_2997_, v_a_2999_, v___y_3014_, v_nondep_3000_, v___y_3022_, v___y_3021_, v___y_3017_, v___y_3020_, v___y_3018_, v___y_3019_);
}
else
{
uint8_t v_tag_3038_; 
lean_dec(v___y_3014_);
lean_dec_ref(v_a_2999_);
lean_dec(v_declName_2998_);
lean_dec_ref(v_a_2997_);
v_tag_3038_ = 0;
struct lean_results_1 _res = {v_e_3002_, v_tag_3038_};
return _res;
}
}
}
}
v___jp_3039_:
{
if (v_nondep_3000_ == 0)
{
if (v_nondep_x27_3040_ == 0)
{
v___y_3017_ = v___y_3043_;
v___y_3018_ = v___y_3045_;
v___y_3019_ = v___y_3046_;
v___y_3020_ = v___y_3044_;
v___y_3021_ = v___y_3042_;
v___y_3022_ = v___y_3041_;
goto v___jp_3016_;
}
else
{
lean_dec_ref(v_e_3002_);
lean_dec_ref(v_body_2995_);
return l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_declName_2998_, v_a_2997_, v_a_2999_, v___y_3014_, v_nondep_x27_3040_, v___y_3041_, v___y_3042_, v___y_3043_, v___y_3044_, v___y_3045_, v___y_3046_);
}
}
else
{
if (v_nondep_x27_3040_ == 0)
{
lean_dec_ref(v_e_3002_);
lean_dec_ref(v_body_2995_);
return l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_declName_2998_, v_a_2997_, v_a_2999_, v___y_3014_, v_nondep_x27_3040_, v___y_3041_, v___y_3042_, v___y_3043_, v___y_3044_, v___y_3045_, v___y_3046_);
}
else
{
v___y_3017_ = v___y_3043_;
v___y_3018_ = v___y_3045_;
v___y_3019_ = v___y_3046_;
v___y_3020_ = v___y_3044_;
v___y_3021_ = v___y_3042_;
v___y_3022_ = v___y_3041_;
goto v___jp_3016_;
}
}
}
}
else
{
lean_dec_ref(v_e_3002_);
lean_dec_ref(v_a_2999_);
lean_dec(v_declName_2998_);
lean_dec_ref(v_a_2997_);
lean_dec_ref(v_body_2995_);
struct lean_results_1 _res = {v___y_3014_, v___y_3015_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1___boxed(lean_object** _args){
lean_object* v_body_3074_ = _args[0];
lean_object* v_type_3075_ = _args[1];
lean_object* v_a_3076_ = _args[2];
lean_object* v_declName_3077_ = _args[3];
lean_object* v_a_3078_ = _args[4];
lean_object* v_nondep_3079_ = _args[5];
lean_object* v_value_3080_ = _args[6];
lean_object* v_e_3081_ = _args[7];
lean_object* v___y_3082_ = _args[8];
lean_object* v_x_3083_ = _args[9];
lean_object* v___y_3084_ = _args[10];
lean_object* v___y_3085_ = _args[11];
lean_object* v___y_3086_ = _args[12];
lean_object* v___y_3087_ = _args[13];
lean_object* v___y_3088_ = _args[14];
lean_object* v___y_3089_ = _args[15];
lean_object* v___y_3090_ = _args[16];
lean_object* v___y_3091_ = _args[17];
lean_object* v___y_3092_ = _args[18];
_start:
{
uint8_t v_nondep_67383__boxed_3093_; uint8_t v___y_67385__boxed_3094_; lean_object* v_res_3095_; 
v_nondep_67383__boxed_3093_ = lean_unbox(v_nondep_3079_);
v___y_67385__boxed_3094_ = lean_unbox(v___y_3082_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1(v_body_3074_, v_type_3075_, v_a_3076_, v_declName_3077_, v_a_3078_, v_nondep_67383__boxed_3093_, v_value_3080_, v_e_3081_, v___y_67385__boxed_3094_, v_x_3083_, v___y_3084_, v___y_3085_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_, v___y_3091_);
v_res_3095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3095_, 0, _res.v0);
}
lean_dec(v___y_3091_);
lean_dec_ref(v___y_3090_);
lean_dec(v___y_3089_);
lean_dec_ref(v___y_3088_);
lean_dec(v___y_3087_);
lean_dec_ref(v___y_3086_);
lean_dec(v___y_3085_);
lean_dec_ref(v___y_3084_);
lean_dec_ref(v_x_3083_);
lean_dec_ref(v_value_3080_);
lean_dec_ref(v_type_3075_);
return v_res_3095_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1(void){
_start:
{
lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; 
v___x_3097_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_3098_ = lean_unsigned_to_nat(9u);
v___x_3099_ = lean_unsigned_to_nat(263u);
v___x_3100_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__0));
v___x_3101_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0));
v___x_3102_ = l_mkPanicMessageWithDecl(v___x_3101_, v___x_3100_, v___x_3099_, v___x_3098_, v___x_3097_);
return v___x_3102_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore(lean_object* v_e_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_, lean_object* v_a_3110_, lean_object* v_a_3111_){
_start:
{
switch(lean_ptr_tag(v_e_3103_))
{
case 5:
{
lean_object* v_fn_3113_; lean_object* v_arg_3114_; lean_object* v___y_3116_; lean_object* v_a_3117_; lean_object* v___y_3126_; lean_object* v___y_3128_; uint8_t v___y_3129_; 
v_fn_3113_ = lean_ctor_get(v_e_3103_, 0);
lean_inc_ref_n(v_fn_3113_, 2);
v_arg_3114_ = lean_ctor_get(v_e_3103_, 1);
lean_inc_ref(v_arg_3114_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_fn_3113_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3128_ = _res.v0;
v___y_3129_ = _res.v1;
}
if (v___y_3129_ == 0)
{
lean_object* v___y_3130_; uint8_t v___y_3131_; 
lean_inc_ref(v_arg_3114_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_arg_3114_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3130_ = _res.v0;
v___y_3131_ = _res.v1;
}
if (v___y_3131_ == 0)
{
size_t v___x_3132_; size_t v___x_3133_; uint8_t v___x_3134_; 
v___x_3132_ = lean_ptr_addr(v_fn_3113_);
v___x_3133_ = lean_ptr_addr(v___y_3128_);
v___x_3134_ = lean_usize_dec_eq(v___x_3132_, v___x_3133_);
if (v___x_3134_ == 0)
{
lean_object* v___x_3135_; 
lean_dec_ref_known(v_e_3103_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(v___y_3128_, v___y_3130_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___x_3135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3135_, 0, _res.v0);
}
v___y_3126_ = v___x_3135_;
goto v___jp_3125_;
}
else
{
size_t v___x_3136_; size_t v___x_3137_; uint8_t v___x_3138_; 
v___x_3136_ = lean_ptr_addr(v_arg_3114_);
v___x_3137_ = lean_ptr_addr(v___y_3130_);
v___x_3138_ = lean_usize_dec_eq(v___x_3136_, v___x_3137_);
if (v___x_3138_ == 0)
{
lean_object* v___x_3139_; 
lean_dec_ref_known(v_e_3103_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(v___y_3128_, v___y_3130_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___x_3139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3139_, 0, _res.v0);
}
v___y_3126_ = v___x_3139_;
goto v___jp_3125_;
}
else
{
lean_object* v___x_3140_; 
lean_dec(v___y_3130_);
lean_dec(v___y_3128_);
lean_inc_ref(v_e_3103_);
v___x_3140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3140_, 0, v_e_3103_);
v___y_3116_ = v___x_3140_;
v_a_3117_ = v_e_3103_;
goto v___jp_3115_;
}
}
}
else
{
lean_dec(v___y_3128_);
lean_dec_ref(v_arg_3114_);
lean_dec_ref_known(v_e_3103_, 2);
lean_dec_ref(v_fn_3113_);
struct lean_results_1 _res = {v___y_3130_, v___y_3131_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_3114_);
lean_dec_ref_known(v_e_3103_, 2);
lean_dec_ref(v_fn_3113_);
struct lean_results_1 _res = {v___y_3128_, v___y_3129_};
return _res;
}
v___jp_3115_:
{
lean_object* v_numCandidates_3118_; lean_object* v___x_3119_; uint8_t v___x_3120_; 
v_numCandidates_3118_ = lean_ctor_get(v_a_3104_, 1);
v___x_3119_ = lean_unsigned_to_nat(0u);
v___x_3120_ = lean_nat_dec_lt(v___x_3119_, v_numCandidates_3118_);
if (v___x_3120_ == 0)
{
lean_dec_ref(v_a_3117_);
lean_dec_ref(v_arg_3114_);
lean_dec_ref(v_fn_3113_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3116_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3116_);
lean_dec_ref(v___y_3116_);
return _res;
}
else
{
lean_object* v___y_3121_; uint8_t v___y_3122_; 
lean_dec_ref(v___y_3116_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp(v_fn_3113_, v_arg_3114_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3121_ = _res.v0;
v___y_3122_ = _res.v1;
}
if (v___y_3122_ == 0)
{
uint8_t v_tag_3123_; 
lean_dec(v___y_3121_);
v_tag_3123_ = 0;
struct lean_results_1 _res = {v_a_3117_, v_tag_3123_};
return _res;
}
else
{
uint8_t v_tag_3124_; 
lean_dec_ref(v_a_3117_);
v_tag_3124_ = 1;
struct lean_results_1 _res = {v___y_3121_, v_tag_3124_};
return _res;
}
}
}
v___jp_3125_:
{
if (lean_ptr_tag(v___y_3126_) == 0)
{
lean_object* v_a_3127_; 
v_a_3127_ = lean_ctor_get(v___y_3126_, 0);
lean_inc(v_a_3127_);
v___y_3116_ = v___y_3126_;
v_a_3117_ = v_a_3127_;
goto v___jp_3115_;
}
else
{
lean_dec_ref(v_arg_3114_);
lean_dec_ref(v_fn_3113_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3126_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3126_);
lean_dec_ref(v___y_3126_);
return _res;
}
}
}
case 10:
{
lean_object* v_data_3141_; lean_object* v_expr_3142_; lean_object* v___y_3143_; uint8_t v___y_3144_; 
v_data_3141_ = lean_ctor_get(v_e_3103_, 0);
v_expr_3142_ = lean_ctor_get(v_e_3103_, 1);
lean_inc_ref(v_expr_3142_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_expr_3142_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3143_ = _res.v0;
v___y_3144_ = _res.v1;
}
if (v___y_3144_ == 0)
{
size_t v___x_3145_; size_t v___x_3146_; uint8_t v___x_3147_; 
v___x_3145_ = lean_ptr_addr(v_expr_3142_);
v___x_3146_ = lean_ptr_addr(v___y_3143_);
v___x_3147_ = lean_usize_dec_eq(v___x_3145_, v___x_3146_);
if (v___x_3147_ == 0)
{
lean_inc(v_data_3141_);
lean_dec_ref_known(v_e_3103_, 2);
return l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg(v_data_3141_, v___y_3143_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
}
else
{
uint8_t v_tag_3150_; 
lean_dec(v___y_3143_);
v_tag_3150_ = 0;
struct lean_results_1 _res = {v_e_3103_, v_tag_3150_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_3103_, 2);
struct lean_results_1 _res = {v___y_3143_, v___y_3144_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_3151_; lean_object* v_idx_3152_; lean_object* v_struct_3153_; lean_object* v___y_3155_; lean_object* v_a_3156_; lean_object* v___y_3166_; uint8_t v___y_3167_; 
v_typeName_3151_ = lean_ctor_get(v_e_3103_, 0);
v_idx_3152_ = lean_ctor_get(v_e_3103_, 1);
v_struct_3153_ = lean_ctor_get(v_e_3103_, 2);
lean_inc_ref(v_struct_3153_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_struct_3153_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3166_ = _res.v0;
v___y_3167_ = _res.v1;
}
if (v___y_3167_ == 0)
{
size_t v___x_3168_; size_t v___x_3169_; uint8_t v___x_3170_; 
v___x_3168_ = lean_ptr_addr(v_struct_3153_);
v___x_3169_ = lean_ptr_addr(v___y_3166_);
v___x_3170_ = lean_usize_dec_eq(v___x_3168_, v___x_3169_);
if (v___x_3170_ == 0)
{
lean_object* v___x_3171_; 
lean_inc(v_idx_3152_);
lean_inc(v_typeName_3151_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg(v_typeName_3151_, v_idx_3152_, v___y_3166_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___x_3171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3171_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_3171_) == 0)
{
lean_object* v_a_3172_; 
v_a_3172_ = lean_ctor_get(v___x_3171_, 0);
lean_inc(v_a_3172_);
v___y_3155_ = v___x_3171_;
v_a_3156_ = v_a_3172_;
goto v___jp_3154_;
}
else
{
lean_dec_ref_known(v_e_3103_, 3);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3171_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3171_);
lean_dec_ref(v___x_3171_);
return _res;
}
}
else
{
lean_object* v___x_3173_; 
lean_dec(v___y_3166_);
lean_inc_ref_n(v_e_3103_, 2);
v___x_3173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3173_, 0, v_e_3103_);
v___y_3155_ = v___x_3173_;
v_a_3156_ = v_e_3103_;
goto v___jp_3154_;
}
}
else
{
lean_dec_ref_known(v_e_3103_, 3);
struct lean_results_1 _res = {v___y_3166_, v___y_3167_};
return _res;
}
v___jp_3154_:
{
lean_object* v_numCandidates_3157_; lean_object* v_cleanSuffix_3158_; lean_object* v___x_3159_; uint8_t v___x_3160_; 
v_numCandidates_3157_ = lean_ctor_get(v_a_3104_, 1);
v_cleanSuffix_3158_ = lean_ctor_get(v_a_3104_, 2);
v___x_3159_ = lean_unsigned_to_nat(0u);
v___x_3160_ = lean_nat_dec_lt(v___x_3159_, v_numCandidates_3157_);
if (v___x_3160_ == 0)
{
lean_dec_ref(v_a_3156_);
lean_dec_ref_known(v_e_3103_, 3);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3155_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3155_);
lean_dec_ref(v___y_3155_);
return _res;
}
else
{
lean_object* v___x_3161_; uint8_t v___x_3162_; 
v___x_3161_ = l_Lean_Expr_looseBVarRange(v_struct_3153_);
v___x_3162_ = lean_nat_dec_le(v___x_3161_, v_cleanSuffix_3158_);
lean_dec(v___x_3161_);
if (v___x_3162_ == 0)
{
lean_object* v___y_3163_; uint8_t v___y_3164_; 
lean_dec_ref(v___y_3155_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback(v_e_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3163_ = _res.v0;
v___y_3164_ = _res.v1;
}
if (v___y_3164_ == 0)
{
uint8_t v_tag_3165_; 
lean_dec(v___y_3163_);
v_tag_3165_ = 0;
struct lean_results_1 _res = {v_a_3156_, v_tag_3165_};
return _res;
}
else
{
lean_dec_ref(v_a_3156_);
struct lean_results_1 _res = {v___y_3163_, v___y_3164_};
return _res;
}
}
else
{
lean_dec_ref(v_a_3156_);
lean_dec_ref_known(v_e_3103_, 3);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3155_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3155_);
lean_dec_ref(v___y_3155_);
return _res;
}
}
}
}
case 6:
{
lean_object* v_binderName_3174_; lean_object* v_binderType_3175_; lean_object* v_body_3176_; uint8_t v_binderInfo_3177_; lean_object* v___y_3178_; uint8_t v___y_3179_; 
v_binderName_3174_ = lean_ctor_get(v_e_3103_, 0);
lean_inc(v_binderName_3174_);
v_binderType_3175_ = lean_ctor_get(v_e_3103_, 1);
lean_inc_ref_n(v_binderType_3175_, 2);
v_body_3176_ = lean_ctor_get(v_e_3103_, 2);
lean_inc_ref(v_body_3176_);
v_binderInfo_3177_ = lean_ctor_get_uint8(v_e_3103_, sizeof(void*)*3 + 8);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_binderType_3175_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3178_ = _res.v0;
v___y_3179_ = _res.v1;
}
if (v___y_3179_ == 0)
{
lean_object* v___x_3180_; lean_object* v___f_3181_; lean_object* v___y_3182_; uint8_t v___y_3183_; 
v___x_3180_ = lean_box(v_binderInfo_3177_);
lean_inc(v_binderName_3174_);
lean_inc(v___y_3178_);
lean_inc_ref(v_binderType_3175_);
v___f_3181_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0___boxed), 16, 6);
lean_closure_set(v___f_3181_, 0, v_body_3176_);
lean_closure_set(v___f_3181_, 1, v_binderType_3175_);
lean_closure_set(v___f_3181_, 2, v___y_3178_);
lean_closure_set(v___f_3181_, 3, v_binderName_3174_);
lean_closure_set(v___f_3181_, 4, v___x_3180_);
lean_closure_set(v___f_3181_, 5, v_e_3103_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v___y_3178_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3182_ = _res.v0;
v___y_3183_ = _res.v1;
}
if (v___y_3183_ == 0)
{
lean_object* v___y_3184_; uint8_t v___y_3185_; 
lean_inc(v___y_3182_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(v_binderType_3175_, v___y_3182_, v_a_3104_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3184_ = _res.v0;
v___y_3185_ = _res.v1;
}
if (v___y_3185_ == 0)
{
lean_object* v_cleanSuffix_3186_; lean_object* v___x_3187_; uint8_t v___y_3189_; lean_object* v___x_3193_; uint8_t v___x_3194_; 
lean_dec(v___y_3184_);
v_cleanSuffix_3186_ = lean_ctor_get(v_a_3104_, 2);
v___x_3187_ = lean_box(0);
v___x_3193_ = l_Lean_Expr_looseBVarRange(v_binderType_3175_);
lean_dec_ref(v_binderType_3175_);
v___x_3194_ = lean_nat_dec_le(v___x_3193_, v_cleanSuffix_3186_);
lean_dec(v___x_3193_);
if (v___x_3194_ == 0)
{
uint8_t v___x_3195_; 
v___x_3195_ = 1;
v___y_3189_ = v___x_3195_;
goto v___jp_3188_;
}
else
{
uint8_t v___x_3196_; 
v___x_3196_ = 0;
v___y_3189_ = v___x_3196_;
goto v___jp_3188_;
}
v___jp_3188_:
{
uint8_t v___x_3190_; 
v___x_3190_ = 0;
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_binderName_3174_, v___y_3182_, v___x_3187_, v___y_3189_, v___x_3190_, v___f_3181_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
}
}
else
{
uint8_t v_tag_3197_; 
lean_dec(v___y_3182_);
lean_dec_ref(v___f_3181_);
lean_dec_ref(v_binderType_3175_);
lean_dec(v_binderName_3174_);
v_tag_3197_ = 1;
struct lean_results_1 _res = {v___y_3184_, v_tag_3197_};
return _res;
}
}
else
{
lean_dec_ref(v___f_3181_);
lean_dec_ref(v_binderType_3175_);
lean_dec(v_binderName_3174_);
struct lean_results_1 _res = {v___y_3182_, v___y_3183_};
return _res;
}
}
else
{
lean_dec_ref(v_body_3176_);
lean_dec_ref(v_binderType_3175_);
lean_dec_ref_known(v_e_3103_, 3);
lean_dec(v_binderName_3174_);
struct lean_results_1 _res = {v___y_3178_, v___y_3179_};
return _res;
}
}
case 7:
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall(v_e_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
}
case 8:
{
lean_object* v_declName_3200_; lean_object* v_type_3201_; lean_object* v_value_3202_; lean_object* v_body_3203_; uint8_t v_nondep_3204_; lean_object* v___y_3205_; uint8_t v___y_3206_; 
v_declName_3200_ = lean_ctor_get(v_e_3103_, 0);
lean_inc(v_declName_3200_);
v_type_3201_ = lean_ctor_get(v_e_3103_, 1);
lean_inc_ref_n(v_type_3201_, 2);
v_value_3202_ = lean_ctor_get(v_e_3103_, 2);
lean_inc_ref(v_value_3202_);
v_body_3203_ = lean_ctor_get(v_e_3103_, 3);
lean_inc_ref(v_body_3203_);
v_nondep_3204_ = lean_ctor_get_uint8(v_e_3103_, sizeof(void*)*4 + 8);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_type_3201_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3205_ = _res.v0;
v___y_3206_ = _res.v1;
}
if (v___y_3206_ == 0)
{
lean_object* v___y_3207_; uint8_t v___y_3208_; 
lean_inc_ref(v_value_3202_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_value_3202_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3207_ = _res.v0;
v___y_3208_ = _res.v1;
}
if (v___y_3208_ == 0)
{
lean_object* v___y_3209_; uint8_t v___y_3210_; 
lean_inc(v___y_3205_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v___y_3205_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3209_ = _res.v0;
v___y_3210_ = _res.v1;
}
if (v___y_3210_ == 0)
{
lean_object* v_numCandidates_3211_; lean_object* v_cleanSuffix_3212_; lean_object* v___y_3214_; lean_object* v___y_3215_; lean_object* v___y_3216_; uint8_t v___y_3217_; lean_object* v___y_3218_; lean_object* v___y_3219_; lean_object* v___y_3220_; lean_object* v___y_3221_; lean_object* v___y_3222_; lean_object* v___y_3223_; uint8_t v___y_3224_; lean_object* v___y_3241_; lean_object* v___y_3242_; lean_object* v___y_3243_; lean_object* v___y_3244_; lean_object* v___y_3245_; lean_object* v___y_3246_; lean_object* v___y_3247_; lean_object* v___y_3248_; lean_object* v___x_3254_; uint8_t v___x_3255_; 
v_numCandidates_3211_ = lean_ctor_get(v_a_3104_, 1);
v_cleanSuffix_3212_ = lean_ctor_get(v_a_3104_, 2);
v___x_3254_ = lean_unsigned_to_nat(0u);
v___x_3255_ = lean_nat_dec_lt(v___x_3254_, v_numCandidates_3211_);
if (v___x_3255_ == 0)
{
v___y_3241_ = v_a_3104_;
v___y_3242_ = v_a_3105_;
v___y_3243_ = v_a_3106_;
v___y_3244_ = v_a_3107_;
v___y_3245_ = v_a_3108_;
v___y_3246_ = v_a_3109_;
v___y_3247_ = v_a_3110_;
v___y_3248_ = v_a_3111_;
goto v___jp_3240_;
}
else
{
lean_object* v___y_3256_; uint8_t v___y_3257_; 
lean_inc(v___y_3209_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(v_type_3201_, v___y_3209_, v_a_3104_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3256_ = _res.v0;
v___y_3257_ = _res.v1;
}
if (v___y_3257_ == 0)
{
lean_object* v___x_3268_; uint8_t v___x_3269_; 
lean_dec(v___y_3256_);
v___x_3268_ = l_Lean_Expr_looseBVarRange(v_type_3201_);
v___x_3269_ = lean_nat_dec_le(v___x_3268_, v_cleanSuffix_3212_);
lean_dec(v___x_3268_);
if (v___x_3269_ == 0)
{
goto v___jp_3258_;
}
else
{
lean_object* v___x_3270_; uint8_t v___x_3271_; 
v___x_3270_ = l_Lean_Expr_looseBVarRange(v_value_3202_);
v___x_3271_ = lean_nat_dec_le(v___x_3270_, v_cleanSuffix_3212_);
lean_dec(v___x_3270_);
if (v___x_3271_ == 0)
{
goto v___jp_3258_;
}
else
{
v___y_3241_ = v_a_3104_;
v___y_3242_ = v_a_3105_;
v___y_3243_ = v_a_3106_;
v___y_3244_ = v_a_3107_;
v___y_3245_ = v_a_3108_;
v___y_3246_ = v_a_3109_;
v___y_3247_ = v_a_3110_;
v___y_3248_ = v_a_3111_;
goto v___jp_3240_;
}
}
v___jp_3258_:
{
uint8_t v___x_3259_; 
v___x_3259_ = l_Lean_Expr_isLambda(v_value_3202_);
if (v___x_3259_ == 0)
{
lean_object* v___y_3260_; uint8_t v___y_3261_; 
lean_inc_ref(v_value_3202_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_value_3202_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3260_ = _res.v0;
v___y_3261_ = _res.v1;
}
if (v___y_3261_ == 0)
{
lean_object* v___y_3262_; uint8_t v___y_3263_; 
lean_inc(v___y_3209_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(v___y_3260_, v___y_3209_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3262_ = _res.v0;
v___y_3263_ = _res.v1;
}
if (v___y_3263_ == 0)
{
lean_dec(v___y_3262_);
v___y_3241_ = v_a_3104_;
v___y_3242_ = v_a_3105_;
v___y_3243_ = v_a_3106_;
v___y_3244_ = v_a_3107_;
v___y_3245_ = v_a_3108_;
v___y_3246_ = v_a_3109_;
v___y_3247_ = v_a_3110_;
v___y_3248_ = v_a_3111_;
goto v___jp_3240_;
}
else
{
uint8_t v_tag_3264_; 
lean_dec(v___y_3209_);
lean_dec(v___y_3207_);
lean_dec(v___y_3205_);
lean_dec_ref(v_body_3203_);
lean_dec_ref(v_value_3202_);
lean_dec_ref(v_type_3201_);
lean_dec(v_declName_3200_);
lean_dec_ref_known(v_e_3103_, 4);
v_tag_3264_ = 1;
struct lean_results_1 _res = {v___y_3262_, v_tag_3264_};
return _res;
}
}
else
{
lean_dec(v___y_3209_);
lean_dec(v___y_3207_);
lean_dec(v___y_3205_);
lean_dec_ref(v_body_3203_);
lean_dec_ref(v_value_3202_);
lean_dec_ref(v_type_3201_);
lean_dec(v_declName_3200_);
lean_dec_ref_known(v_e_3103_, 4);
struct lean_results_1 _res = {v___y_3260_, v___y_3261_};
return _res;
}
}
else
{
lean_object* v___y_3265_; uint8_t v___y_3266_; 
lean_inc(v___y_3209_);
lean_inc_ref(v_value_3202_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(v_value_3202_, v___y_3209_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
v___y_3265_ = _res.v0;
v___y_3266_ = _res.v1;
}
if (v___y_3266_ == 0)
{
lean_dec(v___y_3265_);
v___y_3241_ = v_a_3104_;
v___y_3242_ = v_a_3105_;
v___y_3243_ = v_a_3106_;
v___y_3244_ = v_a_3107_;
v___y_3245_ = v_a_3108_;
v___y_3246_ = v_a_3109_;
v___y_3247_ = v_a_3110_;
v___y_3248_ = v_a_3111_;
goto v___jp_3240_;
}
else
{
uint8_t v_tag_3267_; 
lean_dec(v___y_3209_);
lean_dec(v___y_3207_);
lean_dec(v___y_3205_);
lean_dec_ref(v_body_3203_);
lean_dec_ref(v_value_3202_);
lean_dec_ref(v_type_3201_);
lean_dec(v_declName_3200_);
lean_dec_ref_known(v_e_3103_, 4);
v_tag_3267_ = 1;
struct lean_results_1 _res = {v___y_3265_, v_tag_3267_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3272_; 
lean_dec(v___y_3209_);
lean_dec(v___y_3207_);
lean_dec(v___y_3205_);
lean_dec_ref(v_body_3203_);
lean_dec_ref(v_value_3202_);
lean_dec_ref(v_type_3201_);
lean_dec(v_declName_3200_);
lean_dec_ref_known(v_e_3103_, 4);
v_tag_3272_ = 1;
struct lean_results_1 _res = {v___y_3256_, v_tag_3272_};
return _res;
}
}
v___jp_3213_:
{
lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___f_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; 
v___x_3225_ = lean_box(v_nondep_3204_);
v___x_3226_ = lean_box(v___y_3224_);
lean_inc(v_declName_3200_);
lean_inc_ref(v_type_3201_);
v___f_3227_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1___boxed), 19, 9);
lean_closure_set(v___f_3227_, 0, v_body_3203_);
lean_closure_set(v___f_3227_, 1, v_type_3201_);
lean_closure_set(v___f_3227_, 2, v___y_3205_);
lean_closure_set(v___f_3227_, 3, v_declName_3200_);
lean_closure_set(v___f_3227_, 4, v___y_3207_);
lean_closure_set(v___f_3227_, 5, v___x_3225_);
lean_closure_set(v___f_3227_, 6, v_value_3202_);
lean_closure_set(v___f_3227_, 7, v_e_3103_);
lean_closure_set(v___f_3227_, 8, v___x_3226_);
v___x_3228_ = lean_box(v_nondep_3204_);
v___x_3229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3229_, 0, v___y_3223_);
lean_ctor_set(v___x_3229_, 1, v___x_3228_);
v___x_3230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3230_, 0, v___x_3229_);
if (v___y_3217_ == 0)
{
lean_object* v___x_3231_; uint8_t v___x_3232_; 
v___x_3231_ = l_Lean_Expr_looseBVarRange(v_type_3201_);
lean_dec_ref(v_type_3201_);
v___x_3232_ = lean_nat_dec_le(v___x_3231_, v_cleanSuffix_3212_);
lean_dec(v___x_3231_);
if (v___x_3232_ == 0)
{
uint8_t v___x_3233_; 
v___x_3233_ = 1;
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_declName_3200_, v___y_3209_, v___x_3230_, v___x_3233_, v___y_3224_, v___f_3227_, v___y_3222_, v___y_3219_, v___y_3221_, v___y_3216_, v___y_3214_, v___y_3220_, v___y_3218_, v___y_3215_);
}
else
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_declName_3200_, v___y_3209_, v___x_3230_, v___y_3217_, v___y_3224_, v___f_3227_, v___y_3222_, v___y_3219_, v___y_3221_, v___y_3216_, v___y_3214_, v___y_3220_, v___y_3218_, v___y_3215_);
}
}
else
{
lean_dec_ref(v_type_3201_);
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_declName_3200_, v___y_3209_, v___x_3230_, v___y_3217_, v___y_3224_, v___f_3227_, v___y_3222_, v___y_3219_, v___y_3221_, v___y_3216_, v___y_3214_, v___y_3220_, v___y_3218_, v___y_3215_);
}
}
v___jp_3240_:
{
lean_object* v___y_3249_; uint8_t v___y_3250_; 
lean_inc(v___y_3207_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v___y_3207_, v___y_3241_, v___y_3242_, v___y_3243_, v___y_3244_, v___y_3245_, v___y_3246_, v___y_3247_, v___y_3248_);
v___y_3249_ = _res.v0;
v___y_3250_ = _res.v1;
}
if (v___y_3250_ == 0)
{
if (v_nondep_3204_ == 0)
{
uint8_t v___x_3251_; uint8_t v___x_3252_; 
v___x_3251_ = 1;
v___x_3252_ = l_Lean_Expr_hasExprMVar(v_e_3103_);
if (v___x_3252_ == 0)
{
v___y_3214_ = v___y_3245_;
v___y_3215_ = v___y_3248_;
v___y_3216_ = v___y_3244_;
v___y_3217_ = v___x_3251_;
v___y_3218_ = v___y_3247_;
v___y_3219_ = v___y_3242_;
v___y_3220_ = v___y_3246_;
v___y_3221_ = v___y_3243_;
v___y_3222_ = v___y_3241_;
v___y_3223_ = v___y_3249_;
v___y_3224_ = v___x_3251_;
goto v___jp_3213_;
}
else
{
v___y_3214_ = v___y_3245_;
v___y_3215_ = v___y_3248_;
v___y_3216_ = v___y_3244_;
v___y_3217_ = v___x_3251_;
v___y_3218_ = v___y_3247_;
v___y_3219_ = v___y_3242_;
v___y_3220_ = v___y_3246_;
v___y_3221_ = v___y_3243_;
v___y_3222_ = v___y_3241_;
v___y_3223_ = v___y_3249_;
v___y_3224_ = v_nondep_3204_;
goto v___jp_3213_;
}
}
else
{
uint8_t v___x_3253_; 
v___x_3253_ = 0;
v___y_3214_ = v___y_3245_;
v___y_3215_ = v___y_3248_;
v___y_3216_ = v___y_3244_;
v___y_3217_ = v___x_3253_;
v___y_3218_ = v___y_3247_;
v___y_3219_ = v___y_3242_;
v___y_3220_ = v___y_3246_;
v___y_3221_ = v___y_3243_;
v___y_3222_ = v___y_3241_;
v___y_3223_ = v___y_3249_;
v___y_3224_ = v___x_3253_;
goto v___jp_3213_;
}
}
else
{
lean_dec(v___y_3209_);
lean_dec(v___y_3207_);
lean_dec(v___y_3205_);
lean_dec_ref(v_body_3203_);
lean_dec_ref(v_value_3202_);
lean_dec_ref(v_type_3201_);
lean_dec(v_declName_3200_);
lean_dec_ref_known(v_e_3103_, 4);
struct lean_results_1 _res = {v___y_3249_, v___y_3250_};
return _res;
}
}
}
else
{
lean_dec(v___y_3207_);
lean_dec(v___y_3205_);
lean_dec_ref(v_body_3203_);
lean_dec_ref(v_value_3202_);
lean_dec_ref(v_type_3201_);
lean_dec(v_declName_3200_);
lean_dec_ref_known(v_e_3103_, 4);
struct lean_results_1 _res = {v___y_3209_, v___y_3210_};
return _res;
}
}
else
{
lean_dec(v___y_3205_);
lean_dec_ref(v_body_3203_);
lean_dec_ref(v_value_3202_);
lean_dec_ref(v_type_3201_);
lean_dec_ref_known(v_e_3103_, 4);
lean_dec(v_declName_3200_);
struct lean_results_1 _res = {v___y_3207_, v___y_3208_};
return _res;
}
}
else
{
lean_dec_ref(v_body_3203_);
lean_dec_ref(v_value_3202_);
lean_dec_ref(v_type_3201_);
lean_dec_ref_known(v_e_3103_, 4);
lean_dec(v_declName_3200_);
struct lean_results_1 _res = {v___y_3205_, v___y_3206_};
return _res;
}
}
default: 
{
lean_object* v___x_3273_; 
lean_dec_ref(v_e_3103_);
v___x_3273_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1);
return l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0(v___x_3273_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg(lean_object* v_e_3276_, lean_object* v_a_3277_, lean_object* v_a_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_, lean_object* v_a_3281_, lean_object* v_a_3282_, lean_object* v_a_3283_){
_start:
{
lean_object* v___x_3285_; lean_object* v_visitedClosed_3286_; lean_object* v___x_3287_; 
v___x_3285_ = lean_st_ref_get(v_a_3277_);
v_visitedClosed_3286_ = lean_ctor_get(v___x_3285_, 3);
lean_inc_ref(v_visitedClosed_3286_);
lean_dec(v___x_3285_);
v___x_3287_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_visitedClosed_3286_, v_e_3276_);
lean_dec_ref(v_visitedClosed_3286_);
if (lean_obj_tag(v___x_3287_) == 1)
{
lean_object* v_val_3288_; uint8_t v_tag_3289_; 
lean_dec_ref(v_e_3276_);
v_val_3288_ = lean_ctor_get(v___x_3287_, 0);
lean_inc(v_val_3288_);
lean_dec_ref_known(v___x_3287_, 1);
v_tag_3289_ = 0;
struct lean_results_1 _res = {v_val_3288_, v_tag_3289_};
return _res;
}
else
{
lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v_visited_3292_; lean_object* v_types_3293_; lean_object* v_subst_3294_; lean_object* v_visitedClosed_3295_; lean_object* v_hasDepLetCache_3296_; lean_object* v_numConverted_3297_; lean_object* v___x_3299_; uint8_t v_isShared_3300_; uint8_t v_isSharedCheck_3334_; 
lean_dec(v___x_3287_);
v___x_3290_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2);
v___x_3291_ = lean_st_ref_take(v_a_3277_);
v_visited_3292_ = lean_ctor_get(v___x_3291_, 0);
v_types_3293_ = lean_ctor_get(v___x_3291_, 1);
v_subst_3294_ = lean_ctor_get(v___x_3291_, 2);
v_visitedClosed_3295_ = lean_ctor_get(v___x_3291_, 3);
v_hasDepLetCache_3296_ = lean_ctor_get(v___x_3291_, 4);
v_numConverted_3297_ = lean_ctor_get(v___x_3291_, 5);
v_isSharedCheck_3334_ = !lean_is_exclusive(v___x_3291_);
if (v_isSharedCheck_3334_ == 0)
{
v___x_3299_ = v___x_3291_;
v_isShared_3300_ = v_isSharedCheck_3334_;
goto v_resetjp_3298_;
}
else
{
lean_inc(v_numConverted_3297_);
lean_inc(v_hasDepLetCache_3296_);
lean_inc(v_visitedClosed_3295_);
lean_inc(v_subst_3294_);
lean_inc(v_types_3293_);
lean_inc(v_visited_3292_);
lean_dec(v___x_3291_);
v___x_3299_ = lean_box(0);
v_isShared_3300_ = v_isSharedCheck_3334_;
goto v_resetjp_3298_;
}
v_resetjp_3298_:
{
lean_object* v___x_3301_; lean_object* v___x_3303_; 
v___x_3301_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1);
if (v_isShared_3300_ == 0)
{
lean_ctor_set(v___x_3299_, 2, v___x_3301_);
lean_ctor_set(v___x_3299_, 1, v___x_3301_);
lean_ctor_set(v___x_3299_, 0, v___x_3301_);
v___x_3303_ = v___x_3299_;
goto v_reusejp_3302_;
}
else
{
lean_object* v_reuseFailAlloc_3333_; 
v_reuseFailAlloc_3333_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3333_, 0, v___x_3301_);
lean_ctor_set(v_reuseFailAlloc_3333_, 1, v___x_3301_);
lean_ctor_set(v_reuseFailAlloc_3333_, 2, v___x_3301_);
lean_ctor_set(v_reuseFailAlloc_3333_, 3, v_visitedClosed_3295_);
lean_ctor_set(v_reuseFailAlloc_3333_, 4, v_hasDepLetCache_3296_);
lean_ctor_set(v_reuseFailAlloc_3333_, 5, v_numConverted_3297_);
v___x_3303_ = v_reuseFailAlloc_3333_;
goto v_reusejp_3302_;
}
v_reusejp_3302_:
{
lean_object* v___x_3304_; lean_object* v___y_3305_; uint8_t v___y_3306_; 
v___x_3304_ = lean_st_ref_put(v_a_3277_, v___x_3303_);
lean_inc_ref(v_e_3276_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore(v_e_3276_, v___x_3290_, v_a_3277_, v_a_3278_, v_a_3279_, v_a_3280_, v_a_3281_, v_a_3282_, v_a_3283_);
v___y_3305_ = _res.v0;
v___y_3306_ = _res.v1;
}
if (v___y_3306_ == 0)
{
lean_object* v___x_3307_; lean_object* v___y_3308_; uint8_t v___y_3309_; 
lean_inc(v___y_3305_);
v___x_3307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3307_, 0, v___y_3305_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0(v_a_3277_, v_visited_3292_, v_types_3293_, v_subst_3294_, v___x_3307_);
v___y_3308_ = _res.v0;
v___y_3309_ = _res.v1;
}
lean_dec_ref_known(v___x_3307_, 1);
if (v___y_3309_ == 0)
{
lean_object* v___x_3310_; lean_object* v_visited_3311_; lean_object* v_types_3312_; lean_object* v_subst_3313_; lean_object* v_visitedClosed_3314_; lean_object* v_hasDepLetCache_3315_; lean_object* v_numConverted_3316_; lean_object* v___x_3318_; uint8_t v_isShared_3319_; uint8_t v_isSharedCheck_3326_; 
lean_dec(v___y_3308_);
v___x_3310_ = lean_st_ref_take(v_a_3277_);
v_visited_3311_ = lean_ctor_get(v___x_3310_, 0);
v_types_3312_ = lean_ctor_get(v___x_3310_, 1);
v_subst_3313_ = lean_ctor_get(v___x_3310_, 2);
v_visitedClosed_3314_ = lean_ctor_get(v___x_3310_, 3);
v_hasDepLetCache_3315_ = lean_ctor_get(v___x_3310_, 4);
v_numConverted_3316_ = lean_ctor_get(v___x_3310_, 5);
v_isSharedCheck_3326_ = !lean_is_exclusive(v___x_3310_);
if (v_isSharedCheck_3326_ == 0)
{
v___x_3318_ = v___x_3310_;
v_isShared_3319_ = v_isSharedCheck_3326_;
goto v_resetjp_3317_;
}
else
{
lean_inc(v_numConverted_3316_);
lean_inc(v_hasDepLetCache_3315_);
lean_inc(v_visitedClosed_3314_);
lean_inc(v_subst_3313_);
lean_inc(v_types_3312_);
lean_inc(v_visited_3311_);
lean_dec(v___x_3310_);
v___x_3318_ = lean_box(0);
v_isShared_3319_ = v_isSharedCheck_3326_;
goto v_resetjp_3317_;
}
v_resetjp_3317_:
{
lean_object* v___x_3320_; lean_object* v___x_3322_; 
lean_inc(v___y_3305_);
v___x_3320_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_visitedClosed_3314_, v_e_3276_, v___y_3305_);
if (v_isShared_3319_ == 0)
{
lean_ctor_set(v___x_3318_, 3, v___x_3320_);
v___x_3322_ = v___x_3318_;
goto v_reusejp_3321_;
}
else
{
lean_object* v_reuseFailAlloc_3325_; 
v_reuseFailAlloc_3325_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3325_, 0, v_visited_3311_);
lean_ctor_set(v_reuseFailAlloc_3325_, 1, v_types_3312_);
lean_ctor_set(v_reuseFailAlloc_3325_, 2, v_subst_3313_);
lean_ctor_set(v_reuseFailAlloc_3325_, 3, v___x_3320_);
lean_ctor_set(v_reuseFailAlloc_3325_, 4, v_hasDepLetCache_3315_);
lean_ctor_set(v_reuseFailAlloc_3325_, 5, v_numConverted_3316_);
v___x_3322_ = v_reuseFailAlloc_3325_;
goto v_reusejp_3321_;
}
v_reusejp_3321_:
{
lean_object* v___x_3323_; uint8_t v_tag_3324_; 
v___x_3323_ = lean_st_ref_put(v_a_3277_, v___x_3322_);
v_tag_3324_ = 0;
struct lean_results_1 _res = {v___y_3305_, v_tag_3324_};
return _res;
}
}
}
else
{
uint8_t v_tag_3327_; 
lean_dec(v___y_3305_);
lean_dec_ref(v_e_3276_);
v_tag_3327_ = 1;
struct lean_results_1 _res = {v___y_3308_, v_tag_3327_};
return _res;
}
}
else
{
lean_object* v___x_3328_; lean_object* v___y_3329_; uint8_t v___y_3330_; 
lean_dec_ref(v_e_3276_);
v___x_3328_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0(v_a_3277_, v_visited_3292_, v_types_3293_, v_subst_3294_, v___x_3328_);
v___y_3329_ = _res.v0;
v___y_3330_ = _res.v1;
}
if (v___y_3330_ == 0)
{
uint8_t v_tag_3331_; 
lean_dec(v___y_3329_);
v_tag_3331_ = 1;
struct lean_results_1 _res = {v___y_3305_, v_tag_3331_};
return _res;
}
else
{
uint8_t v_tag_3332_; 
lean_dec(v___y_3305_);
v_tag_3332_ = 1;
struct lean_results_1 _res = {v___y_3329_, v_tag_3332_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(lean_object* v_e_3335_, lean_object* v_a_3336_, lean_object* v_a_3337_, lean_object* v_a_3338_, lean_object* v_a_3339_, lean_object* v_a_3340_, lean_object* v_a_3341_, lean_object* v_a_3342_, lean_object* v_a_3343_){
_start:
{
lean_object* v___y_3346_; lean_object* v___y_3347_; lean_object* v___y_3348_; lean_object* v___y_3349_; lean_object* v___y_3350_; lean_object* v___y_3351_; lean_object* v___y_3352_; lean_object* v___y_3353_; 
switch(lean_ptr_tag(v_e_3335_))
{
case 0:
{
uint8_t v_tag_3387_; 
v_tag_3387_ = 0;
struct lean_results_1 _res = {v_e_3335_, v_tag_3387_};
return _res;
}
case 1:
{
uint8_t v_tag_3388_; 
v_tag_3388_ = 0;
struct lean_results_1 _res = {v_e_3335_, v_tag_3388_};
return _res;
}
case 2:
{
uint8_t v_tag_3389_; 
v_tag_3389_ = 0;
struct lean_results_1 _res = {v_e_3335_, v_tag_3389_};
return _res;
}
case 3:
{
uint8_t v_tag_3390_; 
v_tag_3390_ = 0;
struct lean_results_1 _res = {v_e_3335_, v_tag_3390_};
return _res;
}
case 4:
{
uint8_t v_tag_3391_; 
v_tag_3391_ = 0;
struct lean_results_1 _res = {v_e_3335_, v_tag_3391_};
return _res;
}
case 9:
{
uint8_t v_tag_3392_; 
v_tag_3392_ = 0;
struct lean_results_1 _res = {v_e_3335_, v_tag_3392_};
return _res;
}
default: 
{
lean_object* v_numCandidates_3393_; lean_object* v_cleanSuffix_3394_; lean_object* v___x_3395_; uint8_t v___x_3396_; 
v_numCandidates_3393_ = lean_ctor_get(v_a_3336_, 1);
v_cleanSuffix_3394_ = lean_ctor_get(v_a_3336_, 2);
v___x_3395_ = lean_unsigned_to_nat(0u);
v___x_3396_ = lean_nat_dec_eq(v_numCandidates_3393_, v___x_3395_);
if (v___x_3396_ == 0)
{
lean_object* v___x_3397_; uint8_t v___x_3398_; 
v___x_3397_ = l_Lean_Expr_looseBVarRange(v_e_3335_);
v___x_3398_ = lean_nat_dec_le(v___x_3397_, v_cleanSuffix_3394_);
lean_dec(v___x_3397_);
if (v___x_3398_ == 0)
{
v___y_3346_ = v_a_3336_;
v___y_3347_ = v_a_3337_;
v___y_3348_ = v_a_3338_;
v___y_3349_ = v_a_3339_;
v___y_3350_ = v_a_3340_;
v___y_3351_ = v_a_3341_;
v___y_3352_ = v_a_3342_;
v___y_3353_ = v_a_3343_;
goto v___jp_3345_;
}
else
{
goto v___jp_3381_;
}
}
else
{
goto v___jp_3381_;
}
}
}
v___jp_3345_:
{
uint8_t v___x_3354_; 
v___x_3354_ = l_Lean_Expr_hasLooseBVars(v_e_3335_);
if (v___x_3354_ == 0)
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg(v_e_3335_, v___y_3347_, v___y_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_);
}
else
{
lean_object* v___x_3357_; lean_object* v_visited_3358_; lean_object* v___x_3359_; 
v___x_3357_ = lean_st_ref_get(v___y_3347_);
v_visited_3358_ = lean_ctor_get(v___x_3357_, 0);
lean_inc_ref(v_visited_3358_);
lean_dec(v___x_3357_);
v___x_3359_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_visited_3358_, v_e_3335_);
lean_dec_ref(v_visited_3358_);
if (lean_obj_tag(v___x_3359_) == 1)
{
lean_object* v_val_3360_; uint8_t v_tag_3361_; 
lean_dec_ref(v_e_3335_);
v_val_3360_ = lean_ctor_get(v___x_3359_, 0);
lean_inc(v_val_3360_);
lean_dec_ref_known(v___x_3359_, 1);
v_tag_3361_ = 0;
struct lean_results_1 _res = {v_val_3360_, v_tag_3361_};
return _res;
}
else
{
lean_object* v___y_3362_; uint8_t v___y_3363_; 
lean_dec(v___x_3359_);
lean_inc_ref(v_e_3335_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore(v_e_3335_, v___y_3346_, v___y_3347_, v___y_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_);
v___y_3362_ = _res.v0;
v___y_3363_ = _res.v1;
}
if (v___y_3363_ == 0)
{
lean_object* v___x_3364_; lean_object* v_visited_3365_; lean_object* v_types_3366_; lean_object* v_subst_3367_; lean_object* v_visitedClosed_3368_; lean_object* v_hasDepLetCache_3369_; lean_object* v_numConverted_3370_; lean_object* v___x_3372_; uint8_t v_isShared_3373_; uint8_t v_isSharedCheck_3380_; 
v___x_3364_ = lean_st_ref_take(v___y_3347_);
v_visited_3365_ = lean_ctor_get(v___x_3364_, 0);
v_types_3366_ = lean_ctor_get(v___x_3364_, 1);
v_subst_3367_ = lean_ctor_get(v___x_3364_, 2);
v_visitedClosed_3368_ = lean_ctor_get(v___x_3364_, 3);
v_hasDepLetCache_3369_ = lean_ctor_get(v___x_3364_, 4);
v_numConverted_3370_ = lean_ctor_get(v___x_3364_, 5);
v_isSharedCheck_3380_ = !lean_is_exclusive(v___x_3364_);
if (v_isSharedCheck_3380_ == 0)
{
v___x_3372_ = v___x_3364_;
v_isShared_3373_ = v_isSharedCheck_3380_;
goto v_resetjp_3371_;
}
else
{
lean_inc(v_numConverted_3370_);
lean_inc(v_hasDepLetCache_3369_);
lean_inc(v_visitedClosed_3368_);
lean_inc(v_subst_3367_);
lean_inc(v_types_3366_);
lean_inc(v_visited_3365_);
lean_dec(v___x_3364_);
v___x_3372_ = lean_box(0);
v_isShared_3373_ = v_isSharedCheck_3380_;
goto v_resetjp_3371_;
}
v_resetjp_3371_:
{
lean_object* v___x_3374_; lean_object* v___x_3376_; 
lean_inc(v___y_3362_);
v___x_3374_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_visited_3365_, v_e_3335_, v___y_3362_);
if (v_isShared_3373_ == 0)
{
lean_ctor_set(v___x_3372_, 0, v___x_3374_);
v___x_3376_ = v___x_3372_;
goto v_reusejp_3375_;
}
else
{
lean_object* v_reuseFailAlloc_3379_; 
v_reuseFailAlloc_3379_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3379_, 0, v___x_3374_);
lean_ctor_set(v_reuseFailAlloc_3379_, 1, v_types_3366_);
lean_ctor_set(v_reuseFailAlloc_3379_, 2, v_subst_3367_);
lean_ctor_set(v_reuseFailAlloc_3379_, 3, v_visitedClosed_3368_);
lean_ctor_set(v_reuseFailAlloc_3379_, 4, v_hasDepLetCache_3369_);
lean_ctor_set(v_reuseFailAlloc_3379_, 5, v_numConverted_3370_);
v___x_3376_ = v_reuseFailAlloc_3379_;
goto v_reusejp_3375_;
}
v_reusejp_3375_:
{
lean_object* v___x_3377_; uint8_t v_tag_3378_; 
v___x_3377_ = lean_st_ref_put(v___y_3347_, v___x_3376_);
v_tag_3378_ = 0;
struct lean_results_1 _res = {v___y_3362_, v_tag_3378_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_3335_);
struct lean_results_1 _res = {v___y_3362_, v___y_3363_};
return _res;
}
}
}
}
v___jp_3381_:
{
lean_object* v___y_3382_; uint8_t v___y_3383_; 
lean_inc_ref(v_e_3335_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_e_3335_, v_a_3336_, v_a_3337_, v_a_3338_, v_a_3339_, v_a_3340_, v_a_3341_, v_a_3342_, v_a_3343_);
v___y_3382_ = _res.v0;
v___y_3383_ = _res.v1;
}
if (v___y_3383_ == 0)
{
uint8_t v___x_3384_; 
v___x_3384_ = lean_unbox(v___y_3382_);
lean_dec(v___y_3382_);
if (v___x_3384_ == 0)
{
uint8_t v_tag_3385_; 
v_tag_3385_ = 0;
struct lean_results_1 _res = {v_e_3335_, v_tag_3385_};
return _res;
}
else
{
v___y_3346_ = v_a_3336_;
v___y_3347_ = v_a_3337_;
v___y_3348_ = v_a_3338_;
v___y_3349_ = v_a_3339_;
v___y_3350_ = v_a_3340_;
v___y_3351_ = v_a_3341_;
v___y_3352_ = v_a_3342_;
v___y_3353_ = v_a_3343_;
goto v___jp_3345_;
}
}
else
{
uint8_t v_tag_3386_; 
lean_dec_ref(v_e_3335_);
v_tag_3386_ = 1;
struct lean_results_1 _res = {v___y_3382_, v_tag_3386_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0(lean_object* v_body_3399_, lean_object* v_binderType_3400_, lean_object* v_a_3401_, lean_object* v_binderName_3402_, uint8_t v_binderInfo_3403_, lean_object* v_e_3404_, lean_object* v_x_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_){
_start:
{
lean_object* v___y_3415_; uint8_t v___y_3416_; 
lean_inc_ref(v_body_3399_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_body_3399_, v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_);
v___y_3415_ = _res.v0;
v___y_3416_ = _res.v1;
}
if (v___y_3416_ == 0)
{
size_t v___x_3417_; size_t v___x_3418_; uint8_t v___x_3419_; 
v___x_3417_ = lean_ptr_addr(v_binderType_3400_);
v___x_3418_ = lean_ptr_addr(v_a_3401_);
v___x_3419_ = lean_usize_dec_eq(v___x_3417_, v___x_3418_);
if (v___x_3419_ == 0)
{
lean_dec_ref(v_e_3404_);
lean_dec_ref(v_body_3399_);
return l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(v_binderName_3402_, v_binderInfo_3403_, v_a_3401_, v___y_3415_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_);
}
else
{
size_t v___x_3422_; size_t v___x_3423_; uint8_t v___x_3424_; 
v___x_3422_ = lean_ptr_addr(v_body_3399_);
lean_dec_ref(v_body_3399_);
v___x_3423_ = lean_ptr_addr(v___y_3415_);
v___x_3424_ = lean_usize_dec_eq(v___x_3422_, v___x_3423_);
if (v___x_3424_ == 0)
{
lean_dec_ref(v_e_3404_);
return l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(v_binderName_3402_, v_binderInfo_3403_, v_a_3401_, v___y_3415_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_);
}
else
{
uint8_t v_tag_3427_; 
lean_dec(v___y_3415_);
lean_dec(v_binderName_3402_);
lean_dec_ref(v_a_3401_);
v_tag_3427_ = 0;
struct lean_results_1 _res = {v_e_3404_, v_tag_3427_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_3404_);
lean_dec(v_binderName_3402_);
lean_dec_ref(v_a_3401_);
lean_dec_ref(v_body_3399_);
struct lean_results_1 _res = {v___y_3415_, v___y_3416_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___boxed(lean_object* v_e_3428_, lean_object* v_a_3429_, lean_object* v_a_3430_, lean_object* v_a_3431_, lean_object* v_a_3432_, lean_object* v_a_3433_, lean_object* v_a_3434_, lean_object* v_a_3435_, lean_object* v_a_3436_, lean_object* v_a_3437_){
_start:
{
lean_object* v_res_3438_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall(v_e_3428_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
v_res_3438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3438_, 0, _res.v0);
}
lean_dec(v_a_3436_);
lean_dec_ref(v_a_3435_);
lean_dec(v_a_3434_);
lean_dec_ref(v_a_3433_);
lean_dec(v_a_3432_);
lean_dec_ref(v_a_3431_);
lean_dec(v_a_3430_);
lean_dec_ref(v_a_3429_);
return v_res_3438_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___boxed(lean_object* v_e_3439_, lean_object* v_a_3440_, lean_object* v_a_3441_, lean_object* v_a_3442_, lean_object* v_a_3443_, lean_object* v_a_3444_, lean_object* v_a_3445_, lean_object* v_a_3446_, lean_object* v_a_3447_){
_start:
{
lean_object* v_res_3448_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg(v_e_3439_, v_a_3440_, v_a_3441_, v_a_3442_, v_a_3443_, v_a_3444_, v_a_3445_, v_a_3446_);
v_res_3448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3448_, 0, _res.v0);
}
lean_dec(v_a_3446_);
lean_dec_ref(v_a_3445_);
lean_dec(v_a_3444_);
lean_dec_ref(v_a_3443_);
lean_dec(v_a_3442_);
lean_dec_ref(v_a_3441_);
lean_dec(v_a_3440_);
return v_res_3448_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit___boxed(lean_object* v_e_3449_, lean_object* v_a_3450_, lean_object* v_a_3451_, lean_object* v_a_3452_, lean_object* v_a_3453_, lean_object* v_a_3454_, lean_object* v_a_3455_, lean_object* v_a_3456_, lean_object* v_a_3457_, lean_object* v_a_3458_){
_start:
{
lean_object* v_res_3459_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_e_3449_, v_a_3450_, v_a_3451_, v_a_3452_, v_a_3453_, v_a_3454_, v_a_3455_, v_a_3456_, v_a_3457_);
v_res_3459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3459_, 0, _res.v0);
}
lean_dec(v_a_3457_);
lean_dec_ref(v_a_3456_);
lean_dec(v_a_3455_);
lean_dec_ref(v_a_3454_);
lean_dec(v_a_3453_);
lean_dec_ref(v_a_3452_);
lean_dec(v_a_3451_);
lean_dec_ref(v_a_3450_);
return v_res_3459_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___boxed(lean_object* v_e_3460_, lean_object* v_a_3461_, lean_object* v_a_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_, lean_object* v_a_3467_, lean_object* v_a_3468_, lean_object* v_a_3469_){
_start:
{
lean_object* v_res_3470_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore(v_e_3460_, v_a_3461_, v_a_3462_, v_a_3463_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_, v_a_3468_);
v_res_3470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3470_, 0, _res.v0);
}
lean_dec(v_a_3468_);
lean_dec_ref(v_a_3467_);
lean_dec(v_a_3466_);
lean_dec_ref(v_a_3465_);
lean_dec(v_a_3464_);
lean_dec_ref(v_a_3463_);
lean_dec(v_a_3462_);
lean_dec_ref(v_a_3461_);
return v_res_3470_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1(lean_object* v_f_3471_, lean_object* v_a_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(v_f_3471_, v_a_3472_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___boxed(lean_object* v_f_3484_, lean_object* v_a_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_){
_start:
{
lean_object* v_res_3495_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1(v_f_3484_, v_a_3485_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_, v___y_3491_, v___y_3492_, v___y_3493_);
v_res_3495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3495_, 0, _res.v0);
}
lean_dec(v___y_3493_);
lean_dec_ref(v___y_3492_);
lean_dec(v___y_3491_);
lean_dec_ref(v___y_3490_);
lean_dec(v___y_3489_);
lean_dec_ref(v___y_3488_);
lean_dec(v___y_3487_);
lean_dec_ref(v___y_3486_);
return v_res_3495_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2(lean_object* v_d_3496_, lean_object* v_e_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg(v_d_3496_, v_e_3497_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___boxed(lean_object* v_d_3509_, lean_object* v_e_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_){
_start:
{
lean_object* v_res_3520_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2(v_d_3509_, v_e_3510_, v___y_3511_, v___y_3512_, v___y_3513_, v___y_3514_, v___y_3515_, v___y_3516_, v___y_3517_, v___y_3518_);
v_res_3520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3520_, 0, _res.v0);
}
lean_dec(v___y_3518_);
lean_dec_ref(v___y_3517_);
lean_dec(v___y_3516_);
lean_dec_ref(v___y_3515_);
lean_dec(v___y_3514_);
lean_dec_ref(v___y_3513_);
lean_dec(v___y_3512_);
lean_dec_ref(v___y_3511_);
return v_res_3520_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3(lean_object* v_structName_3521_, lean_object* v_idx_3522_, lean_object* v_struct_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg(v_structName_3521_, v_idx_3522_, v_struct_3523_, v___y_3526_, v___y_3527_, v___y_3528_, v___y_3529_, v___y_3530_, v___y_3531_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___boxed(lean_object* v_structName_3535_, lean_object* v_idx_3536_, lean_object* v_struct_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_){
_start:
{
lean_object* v_res_3547_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3(v_structName_3535_, v_idx_3536_, v_struct_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_);
v_res_3547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3547_, 0, _res.v0);
}
lean_dec(v___y_3545_);
lean_dec_ref(v___y_3544_);
lean_dec(v___y_3543_);
lean_dec_ref(v___y_3542_);
lean_dec(v___y_3541_);
lean_dec_ref(v___y_3540_);
lean_dec(v___y_3539_);
lean_dec_ref(v___y_3538_);
return v_res_3547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4(lean_object* v_x_3548_, uint8_t v_bi_3549_, lean_object* v_t_3550_, lean_object* v_b_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(v_x_3548_, v_bi_3549_, v_t_3550_, v_b_3551_, v___y_3554_, v___y_3555_, v___y_3556_, v___y_3557_, v___y_3558_, v___y_3559_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___boxed(lean_object* v_x_3563_, lean_object* v_bi_3564_, lean_object* v_t_3565_, lean_object* v_b_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_, lean_object* v___y_3575_){
_start:
{
uint8_t v_bi_boxed_3576_; lean_object* v_res_3577_; 
v_bi_boxed_3576_ = lean_unbox(v_bi_3564_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4(v_x_3563_, v_bi_boxed_3576_, v_t_3565_, v_b_3566_, v___y_3567_, v___y_3568_, v___y_3569_, v___y_3570_, v___y_3571_, v___y_3572_, v___y_3573_, v___y_3574_);
v_res_3577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3577_, 0, _res.v0);
}
lean_dec(v___y_3574_);
lean_dec_ref(v___y_3573_);
lean_dec(v___y_3572_);
lean_dec_ref(v___y_3571_);
lean_dec(v___y_3570_);
lean_dec_ref(v___y_3569_);
lean_dec(v___y_3568_);
lean_dec_ref(v___y_3567_);
return v_res_3577_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5(lean_object* v_x_3578_, lean_object* v_t_3579_, lean_object* v_v_3580_, lean_object* v_b_3581_, uint8_t v_nondep_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_, lean_object* v___y_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_x_3578_, v_t_3579_, v_v_3580_, v_b_3581_, v_nondep_3582_, v___y_3585_, v___y_3586_, v___y_3587_, v___y_3588_, v___y_3589_, v___y_3590_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___boxed(lean_object* v_x_3594_, lean_object* v_t_3595_, lean_object* v_v_3596_, lean_object* v_b_3597_, lean_object* v_nondep_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_){
_start:
{
uint8_t v_nondep_boxed_3608_; lean_object* v_res_3609_; 
v_nondep_boxed_3608_ = lean_unbox(v_nondep_3598_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5(v_x_3594_, v_t_3595_, v_v_3596_, v_b_3597_, v_nondep_boxed_3608_, v___y_3599_, v___y_3600_, v___y_3601_, v___y_3602_, v___y_3603_, v___y_3604_, v___y_3605_, v___y_3606_);
v_res_3609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3609_, 0, _res.v0);
}
lean_dec(v___y_3606_);
lean_dec_ref(v___y_3605_);
lean_dec(v___y_3604_);
lean_dec_ref(v___y_3603_);
lean_dec(v___y_3602_);
lean_dec_ref(v___y_3601_);
lean_dec(v___y_3600_);
lean_dec_ref(v___y_3599_);
return v_res_3609_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8(lean_object* v_x_3610_, uint8_t v_bi_3611_, lean_object* v_t_3612_, lean_object* v_b_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(v_x_3610_, v_bi_3611_, v_t_3612_, v_b_3613_, v___y_3616_, v___y_3617_, v___y_3618_, v___y_3619_, v___y_3620_, v___y_3621_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___boxed(lean_object* v_x_3625_, lean_object* v_bi_3626_, lean_object* v_t_3627_, lean_object* v_b_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_, lean_object* v___y_3636_, lean_object* v___y_3637_){
_start:
{
uint8_t v_bi_boxed_3638_; lean_object* v_res_3639_; 
v_bi_boxed_3638_ = lean_unbox(v_bi_3626_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8(v_x_3625_, v_bi_boxed_3638_, v_t_3627_, v_b_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_, v___y_3635_, v___y_3636_);
v_res_3639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3639_, 0, _res.v0);
}
lean_dec(v___y_3636_);
lean_dec_ref(v___y_3635_);
lean_dec(v___y_3634_);
lean_dec_ref(v___y_3633_);
lean_dec(v___y_3632_);
lean_dec_ref(v___y_3631_);
lean_dec(v___y_3630_);
lean_dec_ref(v___y_3629_);
return v_res_3639_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed(lean_object* v_e_3640_, lean_object* v_a_3641_, lean_object* v_a_3642_, lean_object* v_a_3643_, lean_object* v_a_3644_, lean_object* v_a_3645_, lean_object* v_a_3646_, lean_object* v_a_3647_, lean_object* v_a_3648_){
_start:
{
return l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg(v_e_3640_, v_a_3642_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_, v_a_3647_, v_a_3648_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___boxed(lean_object* v_e_3652_, lean_object* v_a_3653_, lean_object* v_a_3654_, lean_object* v_a_3655_, lean_object* v_a_3656_, lean_object* v_a_3657_, lean_object* v_a_3658_, lean_object* v_a_3659_, lean_object* v_a_3660_, lean_object* v_a_3661_){
_start:
{
lean_object* v_res_3662_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed(v_e_3652_, v_a_3653_, v_a_3654_, v_a_3655_, v_a_3656_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_);
v_res_3662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3662_, 0, _res.v0);
}
lean_dec(v_a_3660_);
lean_dec_ref(v_a_3659_);
lean_dec(v_a_3658_);
lean_dec_ref(v_a_3657_);
lean_dec(v_a_3656_);
lean_dec_ref(v_a_3655_);
lean_dec(v_a_3654_);
lean_dec_ref(v_a_3653_);
return v_res_3662_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6(lean_object* v_00_u03b2_3663_, lean_object* v_k_3664_, lean_object* v_t_3665_){
_start:
{
uint8_t v___x_3666_; 
v___x_3666_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg(v_k_3664_, v_t_3665_);
return v___x_3666_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___boxed(lean_object* v_00_u03b2_3667_, lean_object* v_k_3668_, lean_object* v_t_3669_){
_start:
{
uint8_t v_res_3670_; lean_object* v_r_3671_; 
v_res_3670_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6(v_00_u03b2_3667_, v_k_3668_, v_t_3669_);
lean_dec(v_t_3669_);
lean_dec(v_k_3668_);
v_r_3671_ = lean_box(v_res_3670_);
return v_r_3671_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0(lean_object* v_x_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_){
_start:
{
lean_object* v___x_3680_; 
lean_inc(v___y_3674_);
lean_inc_ref(v___y_3673_);
v___x_3680_ = lean_apply_7(v_x_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3680_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3680_);
lean_dec_ref(v___x_3680_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0___boxed(lean_object* v_x_3681_, lean_object* v___y_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_){
_start:
{
lean_object* v_res_3689_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0(v_x_3681_, v___y_3682_, v___y_3683_, v___y_3684_, v___y_3685_, v___y_3686_, v___y_3687_);
v_res_3689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3689_, 0, _res.v0);
}
lean_dec(v___y_3683_);
lean_dec_ref(v___y_3682_);
return v_res_3689_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg(lean_object* v_lctx_3690_, lean_object* v_localInsts_3691_, lean_object* v_x_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_, lean_object* v___y_3696_, lean_object* v___y_3697_, lean_object* v___y_3698_){
_start:
{
lean_object* v___f_3700_; lean_object* v___y_3701_; uint8_t v___y_3702_; 
lean_inc(v___y_3694_);
lean_inc_ref(v___y_3693_);
v___f_3700_ = lean_alloc_closure((void*)(l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_3700_, 0, v_x_3692_);
lean_closure_set(v___f_3700_, 1, v___y_3693_);
lean_closure_set(v___f_3700_, 2, v___y_3694_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_3690_, v_localInsts_3691_, v___f_3700_, v___y_3695_, v___y_3696_, v___y_3697_, v___y_3698_);
v___y_3701_ = _res.v0;
v___y_3702_ = _res.v1;
}
if (v___y_3702_ == 0)
{
struct lean_results_1 _res = {v___y_3701_, v___y_3702_};
return _res;
}
else
{
uint8_t v_tag_3703_; 
v_tag_3703_ = 1;
struct lean_results_1 _res = {v___y_3701_, v_tag_3703_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___boxed(lean_object* v_lctx_3704_, lean_object* v_localInsts_3705_, lean_object* v_x_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_){
_start:
{
lean_object* v_res_3714_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg(v_lctx_3704_, v_localInsts_3705_, v_x_3706_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_, v___y_3711_, v___y_3712_);
v_res_3714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3714_, 0, _res.v0);
}
lean_dec(v___y_3712_);
lean_dec_ref(v___y_3711_);
lean_dec(v___y_3710_);
lean_dec_ref(v___y_3709_);
lean_dec(v___y_3708_);
lean_dec_ref(v___y_3707_);
return v_res_3714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0(lean_object* v_00_u03b1_3715_, lean_object* v_lctx_3716_, lean_object* v_localInsts_3717_, lean_object* v_x_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_){
_start:
{
return l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg(v_lctx_3716_, v_localInsts_3717_, v_x_3718_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___boxed(lean_object* v_00_u03b1_3728_, lean_object* v_lctx_3729_, lean_object* v_localInsts_3730_, lean_object* v_x_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_){
_start:
{
lean_object* v_res_3739_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0(v_00_u03b1_3728_, v_lctx_3729_, v_localInsts_3730_, v_x_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_);
v_res_3739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3739_, 0, _res.v0);
}
lean_dec(v___y_3737_);
lean_dec_ref(v___y_3736_);
lean_dec(v___y_3735_);
lean_dec_ref(v___y_3734_);
lean_dec(v___y_3733_);
lean_dec_ref(v___y_3732_);
return v_res_3739_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_3740_; 
v___x_3740_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_3740_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_3741_; lean_object* v___x_3742_; 
v___x_3741_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0);
v___x_3742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3742_, 0, v___x_3741_);
return v___x_3742_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg(){
_start:
{
lean_object* v___x_3744_; 
v___x_3744_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__1);
return v___x_3744_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___boxed(lean_object* v___dummy_3745_){
_start:
{
lean_object* v_res_3746_; 
v_res_3746_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg();
return v_res_3746_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0(void){
_start:
{
lean_object* v___x_3747_; 
v___x_3747_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg();
return v___x_3747_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2(lean_object* v_00_u03b2_3748_){
_start:
{
lean_object* v___x_3749_; 
v___x_3749_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0);
return v___x_3749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0(lean_object* v_k_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_){
_start:
{
lean_object* v___x_3758_; 
lean_inc(v___y_3752_);
lean_inc_ref(v___y_3751_);
v___x_3758_ = lean_apply_7(v_k_3750_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_, v___y_3756_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3758_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3758_);
lean_dec_ref(v___x_3758_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0___boxed(lean_object* v_k_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_){
_start:
{
lean_object* v_res_3767_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0(v_k_3759_, v___y_3760_, v___y_3761_, v___y_3762_, v___y_3763_, v___y_3764_, v___y_3765_);
v_res_3767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3767_, 0, _res.v0);
}
lean_dec(v___y_3761_);
lean_dec_ref(v___y_3760_);
return v_res_3767_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg(lean_object* v_k_3768_, uint8_t v_allowLevelAssignments_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_, lean_object* v___y_3773_, lean_object* v___y_3774_, lean_object* v___y_3775_){
_start:
{
lean_object* v___f_3777_; lean_object* v___y_3778_; uint8_t v___y_3779_; 
lean_inc(v___y_3771_);
lean_inc_ref(v___y_3770_);
v___f_3777_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_3777_, 0, v_k_3768_);
lean_closure_set(v___f_3777_, 1, v___y_3770_);
lean_closure_set(v___f_3777_, 2, v___y_3771_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_3769_, v___f_3777_, v___y_3772_, v___y_3773_, v___y_3774_, v___y_3775_);
v___y_3778_ = _res.v0;
v___y_3779_ = _res.v1;
}
if (v___y_3779_ == 0)
{
struct lean_results_1 _res = {v___y_3778_, v___y_3779_};
return _res;
}
else
{
uint8_t v_tag_3780_; 
v_tag_3780_ = 1;
struct lean_results_1 _res = {v___y_3778_, v_tag_3780_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___boxed(lean_object* v_k_3781_, lean_object* v_allowLevelAssignments_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_3790_; lean_object* v_res_3791_; 
v_allowLevelAssignments_boxed_3790_ = lean_unbox(v_allowLevelAssignments_3782_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg(v_k_3781_, v_allowLevelAssignments_boxed_3790_, v___y_3783_, v___y_3784_, v___y_3785_, v___y_3786_, v___y_3787_, v___y_3788_);
v_res_3791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3791_, 0, _res.v0);
}
lean_dec(v___y_3788_);
lean_dec_ref(v___y_3787_);
lean_dec(v___y_3786_);
lean_dec_ref(v___y_3785_);
lean_dec(v___y_3784_);
lean_dec_ref(v___y_3783_);
return v_res_3791_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3(lean_object* v_00_u03b1_3792_, lean_object* v_k_3793_, uint8_t v_allowLevelAssignments_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg(v_k_3793_, v_allowLevelAssignments_3794_, v___y_3795_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___boxed(lean_object* v_00_u03b1_3804_, lean_object* v_k_3805_, lean_object* v_allowLevelAssignments_3806_, lean_object* v___y_3807_, lean_object* v___y_3808_, lean_object* v___y_3809_, lean_object* v___y_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_3814_; lean_object* v_res_3815_; 
v_allowLevelAssignments_boxed_3814_ = lean_unbox(v_allowLevelAssignments_3806_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3(v_00_u03b1_3804_, v_k_3805_, v_allowLevelAssignments_boxed_3814_, v___y_3807_, v___y_3808_, v___y_3809_, v___y_3810_, v___y_3811_, v___y_3812_);
v_res_3815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3815_, 0, _res.v0);
}
lean_dec(v___y_3812_);
lean_dec_ref(v___y_3811_);
lean_dec(v___y_3810_);
lean_dec_ref(v___y_3809_);
lean_dec(v___y_3808_);
lean_dec_ref(v___y_3807_);
return v_res_3815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__0(lean_object* v_cfg_3816_){
_start:
{
uint8_t v_foApprox_3817_; uint8_t v_ctxApprox_3818_; uint8_t v_quasiPatternApprox_3819_; uint8_t v_constApprox_3820_; uint8_t v_isDefEqStuckEx_3821_; uint8_t v_unificationHints_3822_; uint8_t v_proofIrrelevance_3823_; uint8_t v_assignSyntheticOpaque_3824_; uint8_t v_offsetCnstrs_3825_; uint8_t v_transparency_3826_; uint8_t v_univApprox_3827_; uint8_t v_zetaUnused_3828_; uint8_t v_canUnfoldPredicateConfig_3829_; uint8_t v_stringLitToCtor_3830_; lean_object* v___x_3832_; uint8_t v_isShared_3833_; uint8_t v_isSharedCheck_3840_; 
v_foApprox_3817_ = lean_ctor_get_uint8(v_cfg_3816_, 0);
v_ctxApprox_3818_ = lean_ctor_get_uint8(v_cfg_3816_, 1);
v_quasiPatternApprox_3819_ = lean_ctor_get_uint8(v_cfg_3816_, 2);
v_constApprox_3820_ = lean_ctor_get_uint8(v_cfg_3816_, 3);
v_isDefEqStuckEx_3821_ = lean_ctor_get_uint8(v_cfg_3816_, 4);
v_unificationHints_3822_ = lean_ctor_get_uint8(v_cfg_3816_, 5);
v_proofIrrelevance_3823_ = lean_ctor_get_uint8(v_cfg_3816_, 6);
v_assignSyntheticOpaque_3824_ = lean_ctor_get_uint8(v_cfg_3816_, 7);
v_offsetCnstrs_3825_ = lean_ctor_get_uint8(v_cfg_3816_, 8);
v_transparency_3826_ = lean_ctor_get_uint8(v_cfg_3816_, 9);
v_univApprox_3827_ = lean_ctor_get_uint8(v_cfg_3816_, 11);
v_zetaUnused_3828_ = lean_ctor_get_uint8(v_cfg_3816_, 17);
v_canUnfoldPredicateConfig_3829_ = lean_ctor_get_uint8(v_cfg_3816_, 19);
v_stringLitToCtor_3830_ = lean_ctor_get_uint8(v_cfg_3816_, 20);
v_isSharedCheck_3840_ = !lean_is_exclusive(v_cfg_3816_);
if (v_isSharedCheck_3840_ == 0)
{
v___x_3832_ = v_cfg_3816_;
v_isShared_3833_ = v_isSharedCheck_3840_;
goto v_resetjp_3831_;
}
else
{
lean_dec(v_cfg_3816_);
v___x_3832_ = lean_box(0);
v_isShared_3833_ = v_isSharedCheck_3840_;
goto v_resetjp_3831_;
}
v_resetjp_3831_:
{
uint8_t v___x_3834_; uint8_t v___x_3835_; uint8_t v___x_3836_; lean_object* v___x_3838_; 
v___x_3834_ = 0;
v___x_3835_ = 1;
v___x_3836_ = 2;
if (v_isShared_3833_ == 0)
{
v___x_3838_ = v___x_3832_;
goto v_reusejp_3837_;
}
else
{
lean_object* v_reuseFailAlloc_3839_; 
v_reuseFailAlloc_3839_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 0, v_foApprox_3817_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 1, v_ctxApprox_3818_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 2, v_quasiPatternApprox_3819_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 3, v_constApprox_3820_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 4, v_isDefEqStuckEx_3821_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 5, v_unificationHints_3822_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 6, v_proofIrrelevance_3823_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 7, v_assignSyntheticOpaque_3824_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 8, v_offsetCnstrs_3825_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 9, v_transparency_3826_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 11, v_univApprox_3827_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 17, v_zetaUnused_3828_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 19, v_canUnfoldPredicateConfig_3829_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, 20, v_stringLitToCtor_3830_);
v___x_3838_ = v_reuseFailAlloc_3839_;
goto v_reusejp_3837_;
}
v_reusejp_3837_:
{
lean_ctor_set_uint8(v___x_3838_, 10, v___x_3834_);
lean_ctor_set_uint8(v___x_3838_, 12, v___x_3835_);
lean_ctor_set_uint8(v___x_3838_, 13, v___x_3835_);
lean_ctor_set_uint8(v___x_3838_, 14, v___x_3836_);
lean_ctor_set_uint8(v___x_3838_, 15, v___x_3835_);
lean_ctor_set_uint8(v___x_3838_, 16, v___x_3835_);
lean_ctor_set_uint8(v___x_3838_, 18, v___x_3835_);
return v___x_3838_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave___lam__1(lean_object* v___x_3841_, lean_object* v_e_3842_, lean_object* v___x_3843_, lean_object* v___y_3844_, lean_object* v___y_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_){
_start:
{
lean_object* v___x_3851_; lean_object* v_a_3853_; lean_object* v___y_3856_; uint8_t v___y_3857_; 
v___x_3851_ = lean_st_mk_ref(v___x_3841_);
lean_inc_ref(v_e_3842_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_e_3842_, v___x_3843_, v___x_3851_, v___y_3844_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_, v___y_3849_);
v___y_3856_ = _res.v0;
v___y_3857_ = _res.v1;
}
if (v___y_3857_ == 0)
{
uint8_t v___x_3858_; 
v___x_3858_ = lean_unbox(v___y_3856_);
lean_dec(v___y_3856_);
if (v___x_3858_ == 0)
{
v_a_3853_ = v_e_3842_;
goto v___jp_3852_;
}
else
{
lean_object* v___y_3859_; uint8_t v___y_3860_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_e_3842_, v___x_3843_, v___x_3851_, v___y_3844_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_, v___y_3849_);
v___y_3859_ = _res.v0;
v___y_3860_ = _res.v1;
}
if (v___y_3860_ == 0)
{
v_a_3853_ = v___y_3859_;
goto v___jp_3852_;
}
else
{
lean_dec(v___x_3851_);
struct lean_results_1 _res = {v___y_3859_, v___y_3860_};
return _res;
}
}
}
else
{
uint8_t v_tag_3861_; 
lean_dec(v___x_3851_);
lean_dec_ref(v_e_3842_);
v_tag_3861_ = 1;
struct lean_results_1 _res = {v___y_3856_, v_tag_3861_};
return _res;
}
v___jp_3852_:
{
lean_object* v___x_3854_; uint8_t v_tag_3855_; 
v___x_3854_ = lean_st_ref_get(v___x_3851_);
lean_dec(v___x_3851_);
lean_dec(v___x_3854_);
v_tag_3855_ = 0;
struct lean_results_1 _res = {v_a_3853_, v_tag_3855_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__1___boxed(lean_object* v___x_3862_, lean_object* v_e_3863_, lean_object* v___x_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_){
_start:
{
lean_object* v_res_3872_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_letToHave___lam__1(v___x_3862_, v_e_3863_, v___x_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3869_, v___y_3870_);
v_res_3872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3872_, 0, _res.v0);
}
lean_dec(v___y_3870_);
lean_dec_ref(v___y_3869_);
lean_dec(v___y_3868_);
lean_dec_ref(v___y_3867_);
lean_dec(v___y_3866_);
lean_dec_ref(v___y_3865_);
lean_dec_ref(v___x_3864_);
return v_res_3872_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__2___closed__0(void){
_start:
{
lean_object* v___x_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; 
v___x_3873_ = lean_unsigned_to_nat(0u);
v___x_3874_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1);
v___x_3875_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3875_, 0, v___x_3874_);
lean_ctor_set(v___x_3875_, 1, v___x_3874_);
lean_ctor_set(v___x_3875_, 2, v___x_3874_);
lean_ctor_set(v___x_3875_, 3, v___x_3874_);
lean_ctor_set(v___x_3875_, 4, v___x_3874_);
lean_ctor_set(v___x_3875_, 5, v___x_3873_);
return v___x_3875_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave___lam__2(lean_object* v_e_3876_, lean_object* v_____do__lift_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_){
_start:
{
lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___f_3888_; 
v___x_3885_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___closed__0));
v___x_3886_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2);
v___x_3887_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__2___closed__0, &l_Lean_Meta_Sym_letToHave___lam__2___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__2___closed__0);
v___f_3888_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_letToHave___lam__1___boxed), 10, 3);
lean_closure_set(v___f_3888_, 0, v___x_3887_);
lean_closure_set(v___f_3888_, 1, v_e_3876_);
lean_closure_set(v___f_3888_, 2, v___x_3886_);
return l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg(v_____do__lift_3877_, v___x_3885_, v___f_3888_, v___y_3878_, v___y_3879_, v___y_3880_, v___y_3881_, v___y_3882_, v___y_3883_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__2___boxed(lean_object* v_e_3891_, lean_object* v_____do__lift_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_){
_start:
{
lean_object* v_res_3900_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_letToHave___lam__2(v_e_3891_, v_____do__lift_3892_, v___y_3893_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_);
v_res_3900_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3900_, 0, _res.v0);
}
lean_dec(v___y_3898_);
lean_dec_ref(v___y_3897_);
lean_dec(v___y_3896_);
lean_dec_ref(v___y_3895_);
lean_dec(v___y_3894_);
lean_dec_ref(v___y_3893_);
return v_res_3900_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave___lam__3(lean_object* v___y_3901_, lean_object* v_cache_3902_, lean_object* v_a_x3f_3903_){
_start:
{
lean_object* v___x_3905_; lean_object* v_mctx_3906_; lean_object* v_zetaDeltaFVarIds_3907_; lean_object* v_postponed_3908_; lean_object* v_diag_3909_; lean_object* v___x_3911_; uint8_t v_isShared_3912_; uint8_t v_isSharedCheck_3919_; 
v___x_3905_ = lean_st_ref_take(v___y_3901_);
v_mctx_3906_ = lean_ctor_get(v___x_3905_, 0);
v_zetaDeltaFVarIds_3907_ = lean_ctor_get(v___x_3905_, 2);
v_postponed_3908_ = lean_ctor_get(v___x_3905_, 3);
v_diag_3909_ = lean_ctor_get(v___x_3905_, 4);
v_isSharedCheck_3919_ = !lean_is_exclusive(v___x_3905_);
if (v_isSharedCheck_3919_ == 0)
{
lean_object* v_unused_3920_; 
v_unused_3920_ = lean_ctor_get(v___x_3905_, 1);
lean_dec(v_unused_3920_);
v___x_3911_ = v___x_3905_;
v_isShared_3912_ = v_isSharedCheck_3919_;
goto v_resetjp_3910_;
}
else
{
lean_inc(v_diag_3909_);
lean_inc(v_postponed_3908_);
lean_inc(v_zetaDeltaFVarIds_3907_);
lean_inc(v_mctx_3906_);
lean_dec(v___x_3905_);
v___x_3911_ = lean_box(0);
v_isShared_3912_ = v_isSharedCheck_3919_;
goto v_resetjp_3910_;
}
v_resetjp_3910_:
{
lean_object* v___x_3913_; lean_object* v___x_3915_; 
v___x_3913_ = lean_box(0);
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 1, v_cache_3902_);
v___x_3915_ = v___x_3911_;
goto v_reusejp_3914_;
}
else
{
lean_object* v_reuseFailAlloc_3918_; 
v_reuseFailAlloc_3918_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3918_, 0, v_mctx_3906_);
lean_ctor_set(v_reuseFailAlloc_3918_, 1, v_cache_3902_);
lean_ctor_set(v_reuseFailAlloc_3918_, 2, v_zetaDeltaFVarIds_3907_);
lean_ctor_set(v_reuseFailAlloc_3918_, 3, v_postponed_3908_);
lean_ctor_set(v_reuseFailAlloc_3918_, 4, v_diag_3909_);
v___x_3915_ = v_reuseFailAlloc_3918_;
goto v_reusejp_3914_;
}
v_reusejp_3914_:
{
lean_object* v___x_3916_; uint8_t v_tag_3917_; 
v___x_3916_ = lean_st_ref_put(v___y_3901_, v___x_3915_);
v_tag_3917_ = 0;
struct lean_results_1 _res = {v___x_3913_, v_tag_3917_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__3___boxed(lean_object* v___y_3921_, lean_object* v_cache_3922_, lean_object* v_a_x3f_3923_, lean_object* v___y_3924_){
_start:
{
lean_object* v_res_3925_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_letToHave___lam__3(v___y_3921_, v_cache_3922_, v_a_x3f_3923_);
v_res_3925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3925_, 0, _res.v0);
}
lean_dec(v_a_x3f_3923_);
lean_dec(v___y_3921_);
return v_res_3925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave___lam__4(lean_object* v___y_3926_, lean_object* v_zetaDeltaFVarIds_3927_, lean_object* v_a_x3f_3928_){
_start:
{
lean_object* v___x_3930_; lean_object* v_mctx_3931_; lean_object* v_cache_3932_; lean_object* v_postponed_3933_; lean_object* v_diag_3934_; lean_object* v___x_3936_; uint8_t v_isShared_3937_; uint8_t v_isSharedCheck_3944_; 
v___x_3930_ = lean_st_ref_take(v___y_3926_);
v_mctx_3931_ = lean_ctor_get(v___x_3930_, 0);
v_cache_3932_ = lean_ctor_get(v___x_3930_, 1);
v_postponed_3933_ = lean_ctor_get(v___x_3930_, 3);
v_diag_3934_ = lean_ctor_get(v___x_3930_, 4);
v_isSharedCheck_3944_ = !lean_is_exclusive(v___x_3930_);
if (v_isSharedCheck_3944_ == 0)
{
lean_object* v_unused_3945_; 
v_unused_3945_ = lean_ctor_get(v___x_3930_, 2);
lean_dec(v_unused_3945_);
v___x_3936_ = v___x_3930_;
v_isShared_3937_ = v_isSharedCheck_3944_;
goto v_resetjp_3935_;
}
else
{
lean_inc(v_diag_3934_);
lean_inc(v_postponed_3933_);
lean_inc(v_cache_3932_);
lean_inc(v_mctx_3931_);
lean_dec(v___x_3930_);
v___x_3936_ = lean_box(0);
v_isShared_3937_ = v_isSharedCheck_3944_;
goto v_resetjp_3935_;
}
v_resetjp_3935_:
{
lean_object* v___x_3938_; lean_object* v___x_3940_; 
v___x_3938_ = lean_box(0);
if (v_isShared_3937_ == 0)
{
lean_ctor_set(v___x_3936_, 2, v_zetaDeltaFVarIds_3927_);
v___x_3940_ = v___x_3936_;
goto v_reusejp_3939_;
}
else
{
lean_object* v_reuseFailAlloc_3943_; 
v_reuseFailAlloc_3943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3943_, 0, v_mctx_3931_);
lean_ctor_set(v_reuseFailAlloc_3943_, 1, v_cache_3932_);
lean_ctor_set(v_reuseFailAlloc_3943_, 2, v_zetaDeltaFVarIds_3927_);
lean_ctor_set(v_reuseFailAlloc_3943_, 3, v_postponed_3933_);
lean_ctor_set(v_reuseFailAlloc_3943_, 4, v_diag_3934_);
v___x_3940_ = v_reuseFailAlloc_3943_;
goto v_reusejp_3939_;
}
v_reusejp_3939_:
{
lean_object* v___x_3941_; uint8_t v_tag_3942_; 
v___x_3941_ = lean_st_ref_put(v___y_3926_, v___x_3940_);
v_tag_3942_ = 0;
struct lean_results_1 _res = {v___x_3938_, v_tag_3942_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__4___boxed(lean_object* v___y_3946_, lean_object* v_zetaDeltaFVarIds_3947_, lean_object* v_a_x3f_3948_, lean_object* v___y_3949_){
_start:
{
lean_object* v_res_3950_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_letToHave___lam__4(v___y_3946_, v_zetaDeltaFVarIds_3947_, v_a_x3f_3948_);
v_res_3950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3950_, 0, _res.v0);
}
lean_dec(v_a_x3f_3948_);
lean_dec(v___y_3946_);
return v_res_3950_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_3951_; lean_object* v___x_3952_; 
v___x_3951_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0);
v___x_3952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3952_, 0, v___x_3951_);
return v___x_3952_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_3954_; 
v___x_3954_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___closed__0);
return v___x_3954_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_3955_){
_start:
{
lean_object* v_res_3956_; 
v_res_3956_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg();
return v_res_3956_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0(void){
_start:
{
lean_object* v___x_3957_; 
v___x_3957_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg();
return v___x_3957_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__1(void){
_start:
{
lean_object* v___x_3958_; lean_object* v___x_3959_; 
v___x_3958_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0);
v___x_3959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3959_, 0, v___x_3958_);
return v___x_3959_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__2(void){
_start:
{
lean_object* v___x_3960_; lean_object* v___x_3961_; 
v___x_3960_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__1, &l_Lean_Meta_Sym_letToHave___lam__5___closed__1_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__1);
v___x_3961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3961_, 0, v___x_3960_);
lean_ctor_set(v___x_3961_, 1, v___x_3960_);
return v___x_3961_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__3(void){
_start:
{
lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; 
v___x_3962_ = lean_unsigned_to_nat(0u);
v___x_3963_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__1, &l_Lean_Meta_Sym_letToHave___lam__5___closed__1_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__1);
v___x_3964_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3964_, 0, v___x_3963_);
lean_ctor_set(v___x_3964_, 1, v___x_3963_);
lean_ctor_set(v___x_3964_, 2, v___x_3962_);
return v___x_3964_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__4(void){
_start:
{
lean_object* v___x_3965_; lean_object* v___x_3966_; 
v___x_3965_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0);
v___x_3966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3966_, 0, v___x_3965_);
lean_ctor_set(v___x_3966_, 1, v___x_3965_);
return v___x_3966_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__5(void){
_start:
{
lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; lean_object* v___x_3973_; 
v___x_3967_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0);
v___x_3968_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__4, &l_Lean_Meta_Sym_letToHave___lam__5___closed__4_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__4);
v___x_3969_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__3, &l_Lean_Meta_Sym_letToHave___lam__5___closed__3_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__3);
v___x_3970_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__2, &l_Lean_Meta_Sym_letToHave___lam__5___closed__2_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__2);
v___x_3971_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__1, &l_Lean_Meta_Sym_letToHave___lam__5___closed__1_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__1);
v___x_3972_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__0, &l_Lean_Meta_Sym_letToHave___lam__5___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0);
v___x_3973_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3973_, 0, v___x_3972_);
lean_ctor_set(v___x_3973_, 1, v___x_3971_);
lean_ctor_set(v___x_3973_, 2, v___x_3970_);
lean_ctor_set(v___x_3973_, 3, v___x_3971_);
lean_ctor_set(v___x_3973_, 4, v___x_3971_);
lean_ctor_set(v___x_3973_, 5, v___x_3971_);
lean_ctor_set(v___x_3973_, 6, v___x_3969_);
lean_ctor_set(v___x_3973_, 7, v___x_3968_);
lean_ctor_set(v___x_3973_, 8, v___x_3967_);
return v___x_3973_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave___lam__5(uint8_t v___x_3974_, lean_object* v___f_3975_, lean_object* v___f_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_){
_start:
{
lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v_cache_3986_; lean_object* v_a_3988_; lean_object* v___x_3993_; lean_object* v_mctx_3994_; lean_object* v_zetaDeltaFVarIds_3995_; lean_object* v_postponed_3996_; lean_object* v_diag_3997_; lean_object* v___x_3999_; uint8_t v_isShared_4000_; uint8_t v_isSharedCheck_4065_; 
v___x_3984_ = lean_box(1);
v___x_3985_ = lean_st_ref_get(v___y_3980_);
v_cache_3986_ = lean_ctor_get(v___x_3985_, 1);
lean_inc_ref(v_cache_3986_);
lean_dec(v___x_3985_);
v___x_3993_ = lean_st_ref_take(v___y_3980_);
v_mctx_3994_ = lean_ctor_get(v___x_3993_, 0);
v_zetaDeltaFVarIds_3995_ = lean_ctor_get(v___x_3993_, 2);
v_postponed_3996_ = lean_ctor_get(v___x_3993_, 3);
v_diag_3997_ = lean_ctor_get(v___x_3993_, 4);
v_isSharedCheck_4065_ = !lean_is_exclusive(v___x_3993_);
if (v_isSharedCheck_4065_ == 0)
{
lean_object* v_unused_4066_; 
v_unused_4066_ = lean_ctor_get(v___x_3993_, 1);
lean_dec(v_unused_4066_);
v___x_3999_ = v___x_3993_;
v_isShared_4000_ = v_isSharedCheck_4065_;
goto v_resetjp_3998_;
}
else
{
lean_inc(v_diag_3997_);
lean_inc(v_postponed_3996_);
lean_inc(v_zetaDeltaFVarIds_3995_);
lean_inc(v_mctx_3994_);
lean_dec(v___x_3993_);
v___x_3999_ = lean_box(0);
v_isShared_4000_ = v_isSharedCheck_4065_;
goto v_resetjp_3998_;
}
v___jp_3987_:
{
lean_object* v___x_3989_; lean_object* v___y_3990_; uint8_t v___y_3991_; uint8_t v_tag_3992_; 
v___x_3989_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_letToHave___lam__3(v___y_3980_, v_cache_3986_, v___x_3989_);
v___y_3990_ = _res.v0;
v___y_3991_ = _res.v1;
}
lean_dec(v___y_3990_);
v_tag_3992_ = 1;
struct lean_results_1 _res = {v_a_3988_, v_tag_3992_};
return _res;
}
v_resetjp_3998_:
{
lean_object* v___x_4001_; lean_object* v___x_4003_; 
v___x_4001_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__5, &l_Lean_Meta_Sym_letToHave___lam__5___closed__5_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__5);
if (v_isShared_4000_ == 0)
{
lean_ctor_set(v___x_3999_, 1, v___x_4001_);
v___x_4003_ = v___x_3999_;
goto v_reusejp_4002_;
}
else
{
lean_object* v_reuseFailAlloc_4064_; 
v_reuseFailAlloc_4064_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4064_, 0, v_mctx_3994_);
lean_ctor_set(v_reuseFailAlloc_4064_, 1, v___x_4001_);
lean_ctor_set(v_reuseFailAlloc_4064_, 2, v_zetaDeltaFVarIds_3995_);
lean_ctor_set(v_reuseFailAlloc_4064_, 3, v_postponed_3996_);
lean_ctor_set(v_reuseFailAlloc_4064_, 4, v_diag_3997_);
v___x_4003_ = v_reuseFailAlloc_4064_;
goto v_reusejp_4002_;
}
v_reusejp_4002_:
{
lean_object* v___x_4004_; lean_object* v_keyedConfig_4005_; lean_object* v_zetaDeltaSet_4006_; lean_object* v_lctx_4007_; lean_object* v_localInstances_4008_; lean_object* v_defEqCtx_x3f_4009_; lean_object* v_synthPendingDepth_4010_; lean_object* v_customCanUnfoldPredicate_x3f_4011_; uint8_t v_univApprox_4012_; uint8_t v_inTypeClassResolution_4013_; uint8_t v_cacheInferType_4014_; uint8_t v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v_mctx_4018_; lean_object* v_cache_4019_; lean_object* v_zetaDeltaFVarIds_4020_; lean_object* v_postponed_4021_; lean_object* v_diag_4022_; lean_object* v___x_4024_; uint8_t v_isShared_4025_; uint8_t v_isSharedCheck_4063_; 
v___x_4004_ = lean_st_ref_put(v___y_3980_, v___x_4003_);
v_keyedConfig_4005_ = lean_ctor_get(v___y_3979_, 0);
v_zetaDeltaSet_4006_ = lean_ctor_get(v___y_3979_, 1);
v_lctx_4007_ = lean_ctor_get(v___y_3979_, 2);
v_localInstances_4008_ = lean_ctor_get(v___y_3979_, 3);
v_defEqCtx_x3f_4009_ = lean_ctor_get(v___y_3979_, 4);
v_synthPendingDepth_4010_ = lean_ctor_get(v___y_3979_, 5);
v_customCanUnfoldPredicate_x3f_4011_ = lean_ctor_get(v___y_3979_, 6);
v_univApprox_4012_ = lean_ctor_get_uint8(v___y_3979_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4013_ = lean_ctor_get_uint8(v___y_3979_, sizeof(void*)*7 + 2);
v_cacheInferType_4014_ = lean_ctor_get_uint8(v___y_3979_, sizeof(void*)*7 + 3);
v___x_4015_ = 1;
lean_inc(v_customCanUnfoldPredicate_x3f_4011_);
lean_inc(v_synthPendingDepth_4010_);
lean_inc(v_defEqCtx_x3f_4009_);
lean_inc_ref(v_localInstances_4008_);
lean_inc_ref(v_lctx_4007_);
lean_inc(v_zetaDeltaSet_4006_);
lean_inc_ref(v_keyedConfig_4005_);
v___x_4016_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4016_, 0, v_keyedConfig_4005_);
lean_ctor_set(v___x_4016_, 1, v_zetaDeltaSet_4006_);
lean_ctor_set(v___x_4016_, 2, v_lctx_4007_);
lean_ctor_set(v___x_4016_, 3, v_localInstances_4008_);
lean_ctor_set(v___x_4016_, 4, v_defEqCtx_x3f_4009_);
lean_ctor_set(v___x_4016_, 5, v_synthPendingDepth_4010_);
lean_ctor_set(v___x_4016_, 6, v_customCanUnfoldPredicate_x3f_4011_);
lean_ctor_set_uint8(v___x_4016_, sizeof(void*)*7, v___x_4015_);
lean_ctor_set_uint8(v___x_4016_, sizeof(void*)*7 + 1, v_univApprox_4012_);
lean_ctor_set_uint8(v___x_4016_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4013_);
lean_ctor_set_uint8(v___x_4016_, sizeof(void*)*7 + 3, v_cacheInferType_4014_);
v___x_4017_ = lean_st_ref_take(v___y_3980_);
v_mctx_4018_ = lean_ctor_get(v___x_4017_, 0);
v_cache_4019_ = lean_ctor_get(v___x_4017_, 1);
v_zetaDeltaFVarIds_4020_ = lean_ctor_get(v___x_4017_, 2);
v_postponed_4021_ = lean_ctor_get(v___x_4017_, 3);
v_diag_4022_ = lean_ctor_get(v___x_4017_, 4);
v_isSharedCheck_4063_ = !lean_is_exclusive(v___x_4017_);
if (v_isSharedCheck_4063_ == 0)
{
v___x_4024_ = v___x_4017_;
v_isShared_4025_ = v_isSharedCheck_4063_;
goto v_resetjp_4023_;
}
else
{
lean_inc(v_diag_4022_);
lean_inc(v_postponed_4021_);
lean_inc(v_zetaDeltaFVarIds_4020_);
lean_inc(v_cache_4019_);
lean_inc(v_mctx_4018_);
lean_dec(v___x_4017_);
v___x_4024_ = lean_box(0);
v_isShared_4025_ = v_isSharedCheck_4063_;
goto v_resetjp_4023_;
}
v_resetjp_4023_:
{
lean_object* v_a_4027_; lean_object* v_a_4032_; lean_object* v___x_4040_; 
if (v_isShared_4025_ == 0)
{
lean_ctor_set(v___x_4024_, 2, v___x_3984_);
v___x_4040_ = v___x_4024_;
goto v_reusejp_4039_;
}
else
{
lean_object* v_reuseFailAlloc_4062_; 
v_reuseFailAlloc_4062_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4062_, 0, v_mctx_4018_);
lean_ctor_set(v_reuseFailAlloc_4062_, 1, v_cache_4019_);
lean_ctor_set(v_reuseFailAlloc_4062_, 2, v___x_3984_);
lean_ctor_set(v_reuseFailAlloc_4062_, 3, v_postponed_4021_);
lean_ctor_set(v_reuseFailAlloc_4062_, 4, v_diag_4022_);
v___x_4040_ = v_reuseFailAlloc_4062_;
goto v_reusejp_4039_;
}
v___jp_4026_:
{
lean_object* v___x_4028_; lean_object* v___y_4029_; uint8_t v___y_4030_; 
v___x_4028_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_letToHave___lam__4(v___y_3980_, v_zetaDeltaFVarIds_4020_, v___x_4028_);
v___y_4029_ = _res.v0;
v___y_4030_ = _res.v1;
}
lean_dec(v___y_4029_);
v_a_3988_ = v_a_4027_;
goto v___jp_3987_;
}
v___jp_4031_:
{
lean_object* v___x_4033_; lean_object* v___y_4034_; uint8_t v___y_4035_; lean_object* v___y_4036_; uint8_t v___y_4037_; uint8_t v_tag_4038_; 
lean_inc(v_a_4032_);
v___x_4033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4033_, 0, v_a_4032_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_letToHave___lam__4(v___y_3980_, v_zetaDeltaFVarIds_4020_, v___x_4033_);
v___y_4034_ = _res.v0;
v___y_4035_ = _res.v1;
}
lean_dec(v___y_4034_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_letToHave___lam__3(v___y_3980_, v_cache_3986_, v___x_4033_);
v___y_4036_ = _res.v0;
v___y_4037_ = _res.v1;
}
lean_dec_ref_known(v___x_4033_, 1);
lean_dec(v___y_4036_);
v_tag_4038_ = 0;
struct lean_results_1 _res = {v_a_4032_, v_tag_4038_};
return _res;
}
v_reusejp_4039_:
{
lean_object* v___x_4041_; lean_object* v___x_4042_; uint8_t v_transparency_4043_; uint8_t v___x_4044_; 
v___x_4041_ = lean_st_ref_put(v___y_3980_, v___x_4040_);
v___x_4042_ = l_Lean_Meta_Context_config(v___x_4016_);
lean_dec_ref_known(v___x_4016_, 7);
v_transparency_4043_ = lean_ctor_get_uint8(v___x_4042_, 9);
v___x_4044_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4043_, v___x_3974_);
if (v___x_4044_ == 0)
{
lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; uint64_t v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; lean_object* v___x_4052_; 
lean_dec_ref(v___x_4042_);
lean_inc_ref(v_keyedConfig_4005_);
v___x_4045_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3974_, v_keyedConfig_4005_);
lean_inc_n(v_customCanUnfoldPredicate_x3f_4011_, 2);
lean_inc_n(v_synthPendingDepth_4010_, 2);
lean_inc_n(v_defEqCtx_x3f_4009_, 2);
lean_inc_ref_n(v_localInstances_4008_, 2);
lean_inc_ref_n(v_lctx_4007_, 3);
lean_inc_n(v_zetaDeltaSet_4006_, 2);
v___x_4046_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4046_, 0, v___x_4045_);
lean_ctor_set(v___x_4046_, 1, v_zetaDeltaSet_4006_);
lean_ctor_set(v___x_4046_, 2, v_lctx_4007_);
lean_ctor_set(v___x_4046_, 3, v_localInstances_4008_);
lean_ctor_set(v___x_4046_, 4, v_defEqCtx_x3f_4009_);
lean_ctor_set(v___x_4046_, 5, v_synthPendingDepth_4010_);
lean_ctor_set(v___x_4046_, 6, v_customCanUnfoldPredicate_x3f_4011_);
lean_ctor_set_uint8(v___x_4046_, sizeof(void*)*7, v___x_4015_);
lean_ctor_set_uint8(v___x_4046_, sizeof(void*)*7 + 1, v_univApprox_4012_);
lean_ctor_set_uint8(v___x_4046_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4013_);
lean_ctor_set_uint8(v___x_4046_, sizeof(void*)*7 + 3, v_cacheInferType_4014_);
v___x_4047_ = l_Lean_Meta_Context_config(v___x_4046_);
lean_dec_ref_known(v___x_4046_, 7);
v___x_4048_ = lean_apply_1(v___f_3975_, v___x_4047_);
v___x_4049_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4048_);
v___x_4050_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4050_, 0, v___x_4048_);
lean_ctor_set_uint64(v___x_4050_, sizeof(void*)*1, v___x_4049_);
v___x_4051_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4051_, 0, v___x_4050_);
lean_ctor_set(v___x_4051_, 1, v_zetaDeltaSet_4006_);
lean_ctor_set(v___x_4051_, 2, v_lctx_4007_);
lean_ctor_set(v___x_4051_, 3, v_localInstances_4008_);
lean_ctor_set(v___x_4051_, 4, v_defEqCtx_x3f_4009_);
lean_ctor_set(v___x_4051_, 5, v_synthPendingDepth_4010_);
lean_ctor_set(v___x_4051_, 6, v_customCanUnfoldPredicate_x3f_4011_);
lean_ctor_set_uint8(v___x_4051_, sizeof(void*)*7, v___x_4015_);
lean_ctor_set_uint8(v___x_4051_, sizeof(void*)*7 + 1, v_univApprox_4012_);
lean_ctor_set_uint8(v___x_4051_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4013_);
lean_ctor_set_uint8(v___x_4051_, sizeof(void*)*7 + 3, v_cacheInferType_4014_);
lean_inc(v___y_3982_);
lean_inc_ref(v___y_3981_);
lean_inc(v___y_3980_);
lean_inc(v___y_3978_);
lean_inc_ref(v___y_3977_);
v___x_4052_ = lean_apply_8(v___f_3976_, v_lctx_4007_, v___y_3977_, v___y_3978_, v___x_4051_, v___y_3980_, v___y_3981_, v___y_3982_, lean_box(0));
if (lean_ptr_tag(v___x_4052_) == 0)
{
lean_object* v_a_4053_; 
v_a_4053_ = lean_ctor_get(v___x_4052_, 0);
lean_inc(v_a_4053_);
lean_dec_ref_known(v___x_4052_, 1);
v_a_4032_ = v_a_4053_;
goto v___jp_4031_;
}
else
{
lean_object* v_a_4054_; 
v_a_4054_ = lean_ctor_get(v___x_4052_, 0);
lean_inc(v_a_4054_);
lean_dec_ref_known(v___x_4052_, 1);
v_a_4027_ = v_a_4054_;
goto v___jp_4026_;
}
}
else
{
lean_object* v___x_4055_; uint64_t v___x_4056_; lean_object* v___x_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; 
v___x_4055_ = lean_apply_1(v___f_3975_, v___x_4042_);
v___x_4056_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4055_);
v___x_4057_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4057_, 0, v___x_4055_);
lean_ctor_set_uint64(v___x_4057_, sizeof(void*)*1, v___x_4056_);
lean_inc(v_customCanUnfoldPredicate_x3f_4011_);
lean_inc(v_synthPendingDepth_4010_);
lean_inc(v_defEqCtx_x3f_4009_);
lean_inc_ref(v_localInstances_4008_);
lean_inc_ref_n(v_lctx_4007_, 2);
lean_inc(v_zetaDeltaSet_4006_);
v___x_4058_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4058_, 0, v___x_4057_);
lean_ctor_set(v___x_4058_, 1, v_zetaDeltaSet_4006_);
lean_ctor_set(v___x_4058_, 2, v_lctx_4007_);
lean_ctor_set(v___x_4058_, 3, v_localInstances_4008_);
lean_ctor_set(v___x_4058_, 4, v_defEqCtx_x3f_4009_);
lean_ctor_set(v___x_4058_, 5, v_synthPendingDepth_4010_);
lean_ctor_set(v___x_4058_, 6, v_customCanUnfoldPredicate_x3f_4011_);
lean_ctor_set_uint8(v___x_4058_, sizeof(void*)*7, v___x_4015_);
lean_ctor_set_uint8(v___x_4058_, sizeof(void*)*7 + 1, v_univApprox_4012_);
lean_ctor_set_uint8(v___x_4058_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4013_);
lean_ctor_set_uint8(v___x_4058_, sizeof(void*)*7 + 3, v_cacheInferType_4014_);
lean_inc(v___y_3982_);
lean_inc_ref(v___y_3981_);
lean_inc(v___y_3980_);
lean_inc(v___y_3978_);
lean_inc_ref(v___y_3977_);
v___x_4059_ = lean_apply_8(v___f_3976_, v_lctx_4007_, v___y_3977_, v___y_3978_, v___x_4058_, v___y_3980_, v___y_3981_, v___y_3982_, lean_box(0));
if (lean_ptr_tag(v___x_4059_) == 0)
{
lean_object* v_a_4060_; 
v_a_4060_ = lean_ctor_get(v___x_4059_, 0);
lean_inc(v_a_4060_);
lean_dec_ref_known(v___x_4059_, 1);
v_a_4032_ = v_a_4060_;
goto v___jp_4031_;
}
else
{
lean_object* v_a_4061_; 
v_a_4061_ = lean_ctor_get(v___x_4059_, 0);
lean_inc(v_a_4061_);
lean_dec_ref_known(v___x_4059_, 1);
v_a_4027_ = v_a_4061_;
goto v___jp_4026_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__5___boxed(lean_object* v___x_4067_, lean_object* v___f_4068_, lean_object* v___f_4069_, lean_object* v___y_4070_, lean_object* v___y_4071_, lean_object* v___y_4072_, lean_object* v___y_4073_, lean_object* v___y_4074_, lean_object* v___y_4075_, lean_object* v___y_4076_){
_start:
{
uint8_t v___x_17769__boxed_4077_; lean_object* v_res_4078_; 
v___x_17769__boxed_4077_ = lean_unbox(v___x_4067_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_letToHave___lam__5(v___x_17769__boxed_4077_, v___f_4068_, v___f_4069_, v___y_4070_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_, v___y_4075_);
v_res_4078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4078_, 0, _res.v0);
}
lean_dec(v___y_4075_);
lean_dec_ref(v___y_4074_);
lean_dec(v___y_4073_);
lean_dec_ref(v___y_4072_);
lean_dec(v___y_4071_);
lean_dec_ref(v___y_4070_);
return v_res_4078_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg(lean_object* v_msg_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_){
_start:
{
lean_object* v_ref_4085_; lean_object* v___y_4086_; uint8_t v___y_4087_; lean_object* v___x_4088_; uint8_t v_tag_4089_; 
v_ref_4085_ = lean_ctor_get(v___y_4082_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0(v_msg_4079_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_);
v___y_4086_ = _res.v0;
v___y_4087_ = _res.v1;
}
lean_inc(v_ref_4085_);
v___x_4088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4088_, 0, v_ref_4085_);
lean_ctor_set(v___x_4088_, 1, v___y_4086_);
v_tag_4089_ = 1;
struct lean_results_1 _res = {v___x_4088_, v_tag_4089_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg___boxed(lean_object* v_msg_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_){
_start:
{
lean_object* v_res_4096_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg(v_msg_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_);
v_res_4096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4096_, 0, _res.v0);
}
lean_dec(v___y_4094_);
lean_dec_ref(v___y_4093_);
lean_dec(v___y_4092_);
lean_dec_ref(v___y_4091_);
return v_res_4096_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0(lean_object* v___y_4097_, uint8_t v_isExporting_4098_, lean_object* v___x_4099_, lean_object* v___y_4100_, lean_object* v___x_4101_, lean_object* v_a_x3f_4102_){
_start:
{
lean_object* v___x_4104_; lean_object* v_env_4105_; lean_object* v_nextMacroScope_4106_; lean_object* v_ngen_4107_; lean_object* v_auxDeclNGen_4108_; lean_object* v_traceState_4109_; lean_object* v_recordedDeps_4110_; lean_object* v_messages_4111_; lean_object* v_infoState_4112_; lean_object* v_snapshotTasks_4113_; lean_object* v___x_4115_; uint8_t v_isShared_4116_; uint8_t v_isSharedCheck_4138_; 
v___x_4104_ = lean_st_ref_take(v___y_4097_);
v_env_4105_ = lean_ctor_get(v___x_4104_, 0);
v_nextMacroScope_4106_ = lean_ctor_get(v___x_4104_, 1);
v_ngen_4107_ = lean_ctor_get(v___x_4104_, 2);
v_auxDeclNGen_4108_ = lean_ctor_get(v___x_4104_, 3);
v_traceState_4109_ = lean_ctor_get(v___x_4104_, 4);
v_recordedDeps_4110_ = lean_ctor_get(v___x_4104_, 6);
v_messages_4111_ = lean_ctor_get(v___x_4104_, 7);
v_infoState_4112_ = lean_ctor_get(v___x_4104_, 8);
v_snapshotTasks_4113_ = lean_ctor_get(v___x_4104_, 9);
v_isSharedCheck_4138_ = !lean_is_exclusive(v___x_4104_);
if (v_isSharedCheck_4138_ == 0)
{
lean_object* v_unused_4139_; 
v_unused_4139_ = lean_ctor_get(v___x_4104_, 5);
lean_dec(v_unused_4139_);
v___x_4115_ = v___x_4104_;
v_isShared_4116_ = v_isSharedCheck_4138_;
goto v_resetjp_4114_;
}
else
{
lean_inc(v_snapshotTasks_4113_);
lean_inc(v_infoState_4112_);
lean_inc(v_messages_4111_);
lean_inc(v_recordedDeps_4110_);
lean_inc(v_traceState_4109_);
lean_inc(v_auxDeclNGen_4108_);
lean_inc(v_ngen_4107_);
lean_inc(v_nextMacroScope_4106_);
lean_inc(v_env_4105_);
lean_dec(v___x_4104_);
v___x_4115_ = lean_box(0);
v_isShared_4116_ = v_isSharedCheck_4138_;
goto v_resetjp_4114_;
}
v_resetjp_4114_:
{
lean_object* v___x_4117_; lean_object* v___x_4119_; 
v___x_4117_ = l_Lean_Environment_setExporting(v_env_4105_, v_isExporting_4098_);
if (v_isShared_4116_ == 0)
{
lean_ctor_set(v___x_4115_, 5, v___x_4099_);
lean_ctor_set(v___x_4115_, 0, v___x_4117_);
v___x_4119_ = v___x_4115_;
goto v_reusejp_4118_;
}
else
{
lean_object* v_reuseFailAlloc_4137_; 
v_reuseFailAlloc_4137_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4137_, 0, v___x_4117_);
lean_ctor_set(v_reuseFailAlloc_4137_, 1, v_nextMacroScope_4106_);
lean_ctor_set(v_reuseFailAlloc_4137_, 2, v_ngen_4107_);
lean_ctor_set(v_reuseFailAlloc_4137_, 3, v_auxDeclNGen_4108_);
lean_ctor_set(v_reuseFailAlloc_4137_, 4, v_traceState_4109_);
lean_ctor_set(v_reuseFailAlloc_4137_, 5, v___x_4099_);
lean_ctor_set(v_reuseFailAlloc_4137_, 6, v_recordedDeps_4110_);
lean_ctor_set(v_reuseFailAlloc_4137_, 7, v_messages_4111_);
lean_ctor_set(v_reuseFailAlloc_4137_, 8, v_infoState_4112_);
lean_ctor_set(v_reuseFailAlloc_4137_, 9, v_snapshotTasks_4113_);
v___x_4119_ = v_reuseFailAlloc_4137_;
goto v_reusejp_4118_;
}
v_reusejp_4118_:
{
lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v_mctx_4122_; lean_object* v_zetaDeltaFVarIds_4123_; lean_object* v_postponed_4124_; lean_object* v_diag_4125_; lean_object* v___x_4127_; uint8_t v_isShared_4128_; uint8_t v_isSharedCheck_4135_; 
v___x_4120_ = lean_st_ref_put(v___y_4097_, v___x_4119_);
v___x_4121_ = lean_st_ref_take(v___y_4100_);
v_mctx_4122_ = lean_ctor_get(v___x_4121_, 0);
v_zetaDeltaFVarIds_4123_ = lean_ctor_get(v___x_4121_, 2);
v_postponed_4124_ = lean_ctor_get(v___x_4121_, 3);
v_diag_4125_ = lean_ctor_get(v___x_4121_, 4);
v_isSharedCheck_4135_ = !lean_is_exclusive(v___x_4121_);
if (v_isSharedCheck_4135_ == 0)
{
lean_object* v_unused_4136_; 
v_unused_4136_ = lean_ctor_get(v___x_4121_, 1);
lean_dec(v_unused_4136_);
v___x_4127_ = v___x_4121_;
v_isShared_4128_ = v_isSharedCheck_4135_;
goto v_resetjp_4126_;
}
else
{
lean_inc(v_diag_4125_);
lean_inc(v_postponed_4124_);
lean_inc(v_zetaDeltaFVarIds_4123_);
lean_inc(v_mctx_4122_);
lean_dec(v___x_4121_);
v___x_4127_ = lean_box(0);
v_isShared_4128_ = v_isSharedCheck_4135_;
goto v_resetjp_4126_;
}
v_resetjp_4126_:
{
lean_object* v___x_4129_; lean_object* v___x_4131_; 
v___x_4129_ = lean_box(0);
if (v_isShared_4128_ == 0)
{
lean_ctor_set(v___x_4127_, 1, v___x_4101_);
v___x_4131_ = v___x_4127_;
goto v_reusejp_4130_;
}
else
{
lean_object* v_reuseFailAlloc_4134_; 
v_reuseFailAlloc_4134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4134_, 0, v_mctx_4122_);
lean_ctor_set(v_reuseFailAlloc_4134_, 1, v___x_4101_);
lean_ctor_set(v_reuseFailAlloc_4134_, 2, v_zetaDeltaFVarIds_4123_);
lean_ctor_set(v_reuseFailAlloc_4134_, 3, v_postponed_4124_);
lean_ctor_set(v_reuseFailAlloc_4134_, 4, v_diag_4125_);
v___x_4131_ = v_reuseFailAlloc_4134_;
goto v_reusejp_4130_;
}
v_reusejp_4130_:
{
lean_object* v___x_4132_; uint8_t v_tag_4133_; 
v___x_4132_ = lean_st_ref_put(v___y_4100_, v___x_4131_);
v_tag_4133_ = 0;
struct lean_results_1 _res = {v___x_4129_, v_tag_4133_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0___boxed(lean_object* v___y_4140_, lean_object* v_isExporting_4141_, lean_object* v___x_4142_, lean_object* v___y_4143_, lean_object* v___x_4144_, lean_object* v_a_x3f_4145_, lean_object* v___y_4146_){
_start:
{
uint8_t v_isExporting_boxed_4147_; lean_object* v_res_4148_; 
v_isExporting_boxed_4147_ = lean_unbox(v_isExporting_4141_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0(v___y_4140_, v_isExporting_boxed_4147_, v___x_4142_, v___y_4143_, v___x_4144_, v_a_x3f_4145_);
v_res_4148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4148_, 0, _res.v0);
}
lean_dec(v_a_x3f_4145_);
lean_dec(v___y_4143_);
lean_dec(v___y_4140_);
return v_res_4148_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_4149_; lean_object* v___x_4150_; 
v___x_4149_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0);
v___x_4150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4150_, 0, v___x_4149_);
return v___x_4150_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_4151_; lean_object* v___x_4152_; 
v___x_4151_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0);
v___x_4152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4152_, 0, v___x_4151_);
lean_ctor_set(v___x_4152_, 1, v___x_4151_);
return v___x_4152_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_4153_; lean_object* v___x_4154_; 
v___x_4153_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0);
v___x_4154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4154_, 0, v___x_4153_);
lean_ctor_set(v___x_4154_, 1, v___x_4153_);
return v___x_4154_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; 
v___x_4155_ = lean_unsigned_to_nat(0u);
v___x_4156_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0);
v___x_4157_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4157_, 0, v___x_4156_);
lean_ctor_set(v___x_4157_, 1, v___x_4156_);
lean_ctor_set(v___x_4157_, 2, v___x_4155_);
return v___x_4157_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__4(void){
_start:
{
lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; 
v___x_4158_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0);
v___x_4159_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__4, &l_Lean_Meta_Sym_letToHave___lam__5___closed__4_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__4);
v___x_4160_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__3);
v___x_4161_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__2);
v___x_4162_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0);
v___x_4163_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__0, &l_Lean_Meta_Sym_letToHave___lam__5___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0);
v___x_4164_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_4164_, 0, v___x_4163_);
lean_ctor_set(v___x_4164_, 1, v___x_4162_);
lean_ctor_set(v___x_4164_, 2, v___x_4161_);
lean_ctor_set(v___x_4164_, 3, v___x_4162_);
lean_ctor_set(v___x_4164_, 4, v___x_4162_);
lean_ctor_set(v___x_4164_, 5, v___x_4162_);
lean_ctor_set(v___x_4164_, 6, v___x_4160_);
lean_ctor_set(v___x_4164_, 7, v___x_4159_);
lean_ctor_set(v___x_4164_, 8, v___x_4158_);
return v___x_4164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg(lean_object* v_x_4165_, uint8_t v_isExporting_4166_, lean_object* v___y_4167_, lean_object* v___y_4168_, lean_object* v___y_4169_, lean_object* v___y_4170_, lean_object* v___y_4171_, lean_object* v___y_4172_){
_start:
{
lean_object* v___x_4174_; lean_object* v_env_4175_; lean_object* v___x_4176_; uint8_t v_isModule_4177_; 
v___x_4174_ = lean_st_ref_get(v___y_4172_);
v_env_4175_ = lean_ctor_get(v___x_4174_, 0);
lean_inc_ref(v_env_4175_);
lean_dec(v___x_4174_);
v___x_4176_ = l_Lean_Environment_header(v_env_4175_);
v_isModule_4177_ = lean_ctor_get_uint8(v___x_4176_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4176_);
if (v_isModule_4177_ == 0)
{
lean_object* v___x_4178_; 
lean_dec_ref(v_env_4175_);
lean_inc(v___y_4172_);
lean_inc_ref(v___y_4171_);
lean_inc(v___y_4170_);
lean_inc_ref(v___y_4169_);
lean_inc(v___y_4168_);
lean_inc_ref(v___y_4167_);
v___x_4178_ = lean_apply_7(v_x_4165_, v___y_4167_, v___y_4168_, v___y_4169_, v___y_4170_, v___y_4171_, v___y_4172_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4178_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4178_);
lean_dec_ref(v___x_4178_);
return _res;
}
else
{
uint8_t v_isExporting_4179_; 
v_isExporting_4179_ = lean_ctor_get_uint8(v_env_4175_, sizeof(void*)*13);
lean_dec_ref(v_env_4175_);
if (v_isExporting_4166_ == 0)
{
if (v_isExporting_4179_ == 0)
{
lean_object* v___x_4234_; 
lean_inc(v___y_4172_);
lean_inc_ref(v___y_4171_);
lean_inc(v___y_4170_);
lean_inc_ref(v___y_4169_);
lean_inc(v___y_4168_);
lean_inc_ref(v___y_4167_);
v___x_4234_ = lean_apply_7(v_x_4165_, v___y_4167_, v___y_4168_, v___y_4169_, v___y_4170_, v___y_4171_, v___y_4172_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4234_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4234_);
lean_dec_ref(v___x_4234_);
return _res;
}
else
{
goto v___jp_4180_;
}
}
else
{
if (v_isExporting_4179_ == 0)
{
goto v___jp_4180_;
}
else
{
lean_object* v___x_4235_; 
lean_inc(v___y_4172_);
lean_inc_ref(v___y_4171_);
lean_inc(v___y_4170_);
lean_inc_ref(v___y_4169_);
lean_inc(v___y_4168_);
lean_inc_ref(v___y_4167_);
v___x_4235_ = lean_apply_7(v_x_4165_, v___y_4167_, v___y_4168_, v___y_4169_, v___y_4170_, v___y_4171_, v___y_4172_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4235_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4235_);
lean_dec_ref(v___x_4235_);
return _res;
}
}
v___jp_4180_:
{
lean_object* v___x_4181_; lean_object* v_env_4182_; lean_object* v_nextMacroScope_4183_; lean_object* v_ngen_4184_; lean_object* v_auxDeclNGen_4185_; lean_object* v_traceState_4186_; lean_object* v_recordedDeps_4187_; lean_object* v_messages_4188_; lean_object* v_infoState_4189_; lean_object* v_snapshotTasks_4190_; lean_object* v___x_4192_; uint8_t v_isShared_4193_; uint8_t v_isSharedCheck_4232_; 
v___x_4181_ = lean_st_ref_take(v___y_4172_);
v_env_4182_ = lean_ctor_get(v___x_4181_, 0);
v_nextMacroScope_4183_ = lean_ctor_get(v___x_4181_, 1);
v_ngen_4184_ = lean_ctor_get(v___x_4181_, 2);
v_auxDeclNGen_4185_ = lean_ctor_get(v___x_4181_, 3);
v_traceState_4186_ = lean_ctor_get(v___x_4181_, 4);
v_recordedDeps_4187_ = lean_ctor_get(v___x_4181_, 6);
v_messages_4188_ = lean_ctor_get(v___x_4181_, 7);
v_infoState_4189_ = lean_ctor_get(v___x_4181_, 8);
v_snapshotTasks_4190_ = lean_ctor_get(v___x_4181_, 9);
v_isSharedCheck_4232_ = !lean_is_exclusive(v___x_4181_);
if (v_isSharedCheck_4232_ == 0)
{
lean_object* v_unused_4233_; 
v_unused_4233_ = lean_ctor_get(v___x_4181_, 5);
lean_dec(v_unused_4233_);
v___x_4192_ = v___x_4181_;
v_isShared_4193_ = v_isSharedCheck_4232_;
goto v_resetjp_4191_;
}
else
{
lean_inc(v_snapshotTasks_4190_);
lean_inc(v_infoState_4189_);
lean_inc(v_messages_4188_);
lean_inc(v_recordedDeps_4187_);
lean_inc(v_traceState_4186_);
lean_inc(v_auxDeclNGen_4185_);
lean_inc(v_ngen_4184_);
lean_inc(v_nextMacroScope_4183_);
lean_inc(v_env_4182_);
lean_dec(v___x_4181_);
v___x_4192_ = lean_box(0);
v_isShared_4193_ = v_isSharedCheck_4232_;
goto v_resetjp_4191_;
}
v_resetjp_4191_:
{
lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4197_; 
v___x_4194_ = l_Lean_Environment_setExporting(v_env_4182_, v_isExporting_4166_);
v___x_4195_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__1);
if (v_isShared_4193_ == 0)
{
lean_ctor_set(v___x_4192_, 5, v___x_4195_);
lean_ctor_set(v___x_4192_, 0, v___x_4194_);
v___x_4197_ = v___x_4192_;
goto v_reusejp_4196_;
}
else
{
lean_object* v_reuseFailAlloc_4231_; 
v_reuseFailAlloc_4231_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4231_, 0, v___x_4194_);
lean_ctor_set(v_reuseFailAlloc_4231_, 1, v_nextMacroScope_4183_);
lean_ctor_set(v_reuseFailAlloc_4231_, 2, v_ngen_4184_);
lean_ctor_set(v_reuseFailAlloc_4231_, 3, v_auxDeclNGen_4185_);
lean_ctor_set(v_reuseFailAlloc_4231_, 4, v_traceState_4186_);
lean_ctor_set(v_reuseFailAlloc_4231_, 5, v___x_4195_);
lean_ctor_set(v_reuseFailAlloc_4231_, 6, v_recordedDeps_4187_);
lean_ctor_set(v_reuseFailAlloc_4231_, 7, v_messages_4188_);
lean_ctor_set(v_reuseFailAlloc_4231_, 8, v_infoState_4189_);
lean_ctor_set(v_reuseFailAlloc_4231_, 9, v_snapshotTasks_4190_);
v___x_4197_ = v_reuseFailAlloc_4231_;
goto v_reusejp_4196_;
}
v_reusejp_4196_:
{
lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v_mctx_4200_; lean_object* v_zetaDeltaFVarIds_4201_; lean_object* v_postponed_4202_; lean_object* v_diag_4203_; lean_object* v___x_4205_; uint8_t v_isShared_4206_; uint8_t v_isSharedCheck_4229_; 
v___x_4198_ = lean_st_ref_put(v___y_4172_, v___x_4197_);
v___x_4199_ = lean_st_ref_take(v___y_4170_);
v_mctx_4200_ = lean_ctor_get(v___x_4199_, 0);
v_zetaDeltaFVarIds_4201_ = lean_ctor_get(v___x_4199_, 2);
v_postponed_4202_ = lean_ctor_get(v___x_4199_, 3);
v_diag_4203_ = lean_ctor_get(v___x_4199_, 4);
v_isSharedCheck_4229_ = !lean_is_exclusive(v___x_4199_);
if (v_isSharedCheck_4229_ == 0)
{
lean_object* v_unused_4230_; 
v_unused_4230_ = lean_ctor_get(v___x_4199_, 1);
lean_dec(v_unused_4230_);
v___x_4205_ = v___x_4199_;
v_isShared_4206_ = v_isSharedCheck_4229_;
goto v_resetjp_4204_;
}
else
{
lean_inc(v_diag_4203_);
lean_inc(v_postponed_4202_);
lean_inc(v_zetaDeltaFVarIds_4201_);
lean_inc(v_mctx_4200_);
lean_dec(v___x_4199_);
v___x_4205_ = lean_box(0);
v_isShared_4206_ = v_isSharedCheck_4229_;
goto v_resetjp_4204_;
}
v_resetjp_4204_:
{
lean_object* v___x_4207_; lean_object* v___x_4209_; 
v___x_4207_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__4);
if (v_isShared_4206_ == 0)
{
lean_ctor_set(v___x_4205_, 1, v___x_4207_);
v___x_4209_ = v___x_4205_;
goto v_reusejp_4208_;
}
else
{
lean_object* v_reuseFailAlloc_4228_; 
v_reuseFailAlloc_4228_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4228_, 0, v_mctx_4200_);
lean_ctor_set(v_reuseFailAlloc_4228_, 1, v___x_4207_);
lean_ctor_set(v_reuseFailAlloc_4228_, 2, v_zetaDeltaFVarIds_4201_);
lean_ctor_set(v_reuseFailAlloc_4228_, 3, v_postponed_4202_);
lean_ctor_set(v_reuseFailAlloc_4228_, 4, v_diag_4203_);
v___x_4209_ = v_reuseFailAlloc_4228_;
goto v_reusejp_4208_;
}
v_reusejp_4208_:
{
lean_object* v___x_4210_; lean_object* v_r_4211_; 
v___x_4210_ = lean_st_ref_put(v___y_4170_, v___x_4209_);
lean_inc(v___y_4172_);
lean_inc_ref(v___y_4171_);
lean_inc(v___y_4170_);
lean_inc_ref(v___y_4169_);
lean_inc(v___y_4168_);
lean_inc_ref(v___y_4167_);
v_r_4211_ = lean_apply_7(v_x_4165_, v___y_4167_, v___y_4168_, v___y_4169_, v___y_4170_, v___y_4171_, v___y_4172_, lean_box(0));
if (lean_ptr_tag(v_r_4211_) == 0)
{
lean_object* v_a_4212_; lean_object* v___x_4214_; uint8_t v_isShared_4215_; uint8_t v_isSharedCheck_4222_; 
v_a_4212_ = lean_ctor_get(v_r_4211_, 0);
v_isSharedCheck_4222_ = !lean_is_exclusive(v_r_4211_);
if (v_isSharedCheck_4222_ == 0)
{
v___x_4214_ = v_r_4211_;
v_isShared_4215_ = v_isSharedCheck_4222_;
goto v_resetjp_4213_;
}
else
{
lean_inc(v_a_4212_);
lean_dec(v_r_4211_);
v___x_4214_ = lean_box(0);
v_isShared_4215_ = v_isSharedCheck_4222_;
goto v_resetjp_4213_;
}
v_resetjp_4213_:
{
lean_object* v___x_4217_; 
lean_inc(v_a_4212_);
if (v_isShared_4215_ == 0)
{
lean_ctor_set_tag(v___x_4214_, 1);
v___x_4217_ = v___x_4214_;
goto v_reusejp_4216_;
}
else
{
lean_object* v_reuseFailAlloc_4221_; 
v_reuseFailAlloc_4221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4221_, 0, v_a_4212_);
v___x_4217_ = v_reuseFailAlloc_4221_;
goto v_reusejp_4216_;
}
v_reusejp_4216_:
{
lean_object* v___y_4218_; uint8_t v___y_4219_; uint8_t v_tag_4220_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0(v___y_4172_, v_isExporting_4179_, v___x_4195_, v___y_4170_, v___x_4207_, v___x_4217_);
v___y_4218_ = _res.v0;
v___y_4219_ = _res.v1;
}
lean_dec_ref(v___x_4217_);
lean_dec(v___y_4218_);
v_tag_4220_ = 0;
struct lean_results_1 _res = {v_a_4212_, v_tag_4220_};
return _res;
}
}
}
else
{
lean_object* v_a_4223_; lean_object* v___x_4224_; lean_object* v___y_4225_; uint8_t v___y_4226_; uint8_t v_tag_4227_; 
v_a_4223_ = lean_ctor_get(v_r_4211_, 0);
lean_inc(v_a_4223_);
lean_dec_ref_known(v_r_4211_, 1);
v___x_4224_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0(v___y_4172_, v_isExporting_4179_, v___x_4195_, v___y_4170_, v___x_4207_, v___x_4224_);
v___y_4225_ = _res.v0;
v___y_4226_ = _res.v1;
}
lean_dec(v___y_4225_);
v_tag_4227_ = 1;
struct lean_results_1 _res = {v_a_4223_, v_tag_4227_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___boxed(lean_object* v_x_4236_, lean_object* v_isExporting_4237_, lean_object* v___y_4238_, lean_object* v___y_4239_, lean_object* v___y_4240_, lean_object* v___y_4241_, lean_object* v___y_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_){
_start:
{
uint8_t v_isExporting_boxed_4245_; lean_object* v_res_4246_; 
v_isExporting_boxed_4245_ = lean_unbox(v_isExporting_4237_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg(v_x_4236_, v_isExporting_boxed_4245_, v___y_4238_, v___y_4239_, v___y_4240_, v___y_4241_, v___y_4242_, v___y_4243_);
v_res_4246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4246_, 0, _res.v0);
}
lean_dec(v___y_4243_);
lean_dec_ref(v___y_4242_);
lean_dec(v___y_4241_);
lean_dec_ref(v___y_4240_);
lean_dec(v___y_4239_);
lean_dec_ref(v___y_4238_);
return v_res_4246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg(lean_object* v_x_4247_, uint8_t v_when_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_, lean_object* v___y_4254_){
_start:
{
if (v_when_4248_ == 0)
{
lean_object* v___x_4256_; 
lean_inc(v___y_4254_);
lean_inc_ref(v___y_4253_);
lean_inc(v___y_4252_);
lean_inc_ref(v___y_4251_);
lean_inc(v___y_4250_);
lean_inc_ref(v___y_4249_);
v___x_4256_ = lean_apply_7(v_x_4247_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_, v___y_4254_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4256_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4256_);
lean_dec_ref(v___x_4256_);
return _res;
}
else
{
uint8_t v___x_4257_; 
v___x_4257_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg(v_x_4247_, v___x_4257_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_, v___y_4254_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg___boxed(lean_object* v_x_4260_, lean_object* v_when_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_, lean_object* v___y_4267_, lean_object* v___y_4268_){
_start:
{
uint8_t v_when_boxed_4269_; lean_object* v_res_4270_; 
v_when_boxed_4269_ = lean_unbox(v_when_4261_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg(v_x_4260_, v_when_boxed_4269_, v___y_4262_, v___y_4263_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_);
v_res_4270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4270_, 0, _res.v0);
}
lean_dec(v___y_4267_);
lean_dec_ref(v___y_4266_);
lean_dec(v___y_4265_);
lean_dec_ref(v___y_4264_);
lean_dec(v___y_4263_);
lean_dec_ref(v___y_4262_);
return v_res_4270_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___closed__2(void){
_start:
{
lean_object* v___x_4273_; lean_object* v___x_4274_; 
v___x_4273_ = ((lean_object*)(l_Lean_Meta_Sym_letToHave___closed__1));
v___x_4274_ = l_Lean_stringToMessageData(v___x_4273_);
return v___x_4274_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_letToHave(lean_object* v_e_4275_, lean_object* v_a_4276_, lean_object* v_a_4277_, lean_object* v_a_4278_, lean_object* v_a_4279_, lean_object* v_a_4280_, lean_object* v_a_4281_){
_start:
{
lean_object* v___f_4283_; lean_object* v___f_4284_; lean_object* v___y_4286_; lean_object* v___y_4287_; lean_object* v___y_4288_; lean_object* v___y_4289_; lean_object* v___y_4290_; lean_object* v___y_4291_; uint8_t v___x_4301_; 
v___f_4283_ = ((lean_object*)(l_Lean_Meta_Sym_letToHave___closed__0));
lean_inc_ref(v_e_4275_);
v___f_4284_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_letToHave___lam__2___boxed), 9, 1);
lean_closure_set(v___f_4284_, 0, v_e_4275_);
v___x_4301_ = l_Lean_Expr_hasLooseBVars(v_e_4275_);
lean_dec_ref(v_e_4275_);
if (v___x_4301_ == 0)
{
v___y_4286_ = v_a_4276_;
v___y_4287_ = v_a_4277_;
v___y_4288_ = v_a_4278_;
v___y_4289_ = v_a_4279_;
v___y_4290_ = v_a_4280_;
v___y_4291_ = v_a_4281_;
goto v___jp_4285_;
}
else
{
lean_object* v___x_4302_; lean_object* v___y_4303_; uint8_t v___y_4304_; uint8_t v_tag_4305_; 
lean_dec_ref(v___f_4284_);
v___x_4302_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___closed__2, &l_Lean_Meta_Sym_letToHave___closed__2_once, _init_l_Lean_Meta_Sym_letToHave___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg(v___x_4302_, v_a_4278_, v_a_4279_, v_a_4280_, v_a_4281_);
v___y_4303_ = _res.v0;
v___y_4304_ = _res.v1;
}
v_tag_4305_ = 1;
struct lean_results_1 _res = {v___y_4303_, v_tag_4305_};
return _res;
}
v___jp_4285_:
{
uint8_t v___x_4292_; lean_object* v___x_4293_; lean_object* v___f_4294_; uint8_t v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; uint8_t v___x_4298_; 
v___x_4292_ = 0;
v___x_4293_ = lean_box(v___x_4292_);
v___f_4294_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_letToHave___lam__5___boxed), 10, 3);
lean_closure_set(v___f_4294_, 0, v___x_4293_);
lean_closure_set(v___f_4294_, 1, v___f_4283_);
lean_closure_set(v___f_4294_, 2, v___f_4284_);
v___x_4295_ = 0;
v___x_4296_ = lean_box(v___x_4295_);
v___x_4297_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___boxed), 10, 3);
lean_closure_set(v___x_4297_, 0, lean_box(0));
lean_closure_set(v___x_4297_, 1, v___f_4294_);
lean_closure_set(v___x_4297_, 2, v___x_4296_);
v___x_4298_ = 1;
return l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg(v___x_4297_, v___x_4298_, v___y_4286_, v___y_4287_, v___y_4288_, v___y_4289_, v___y_4290_, v___y_4291_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___boxed(lean_object* v_e_4306_, lean_object* v_a_4307_, lean_object* v_a_4308_, lean_object* v_a_4309_, lean_object* v_a_4310_, lean_object* v_a_4311_, lean_object* v_a_4312_, lean_object* v_a_4313_){
_start:
{
lean_object* v_res_4314_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_letToHave(v_e_4306_, v_a_4307_, v_a_4308_, v_a_4309_, v_a_4310_, v_a_4311_, v_a_4312_);
v_res_4314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4314_, 0, _res.v0);
}
lean_dec(v_a_4312_);
lean_dec_ref(v_a_4311_);
lean_dec(v_a_4310_);
lean_dec_ref(v_a_4309_);
lean_dec(v_a_4308_);
lean_dec_ref(v_a_4307_);
return v_res_4314_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1(lean_object* v_00_u03b2_4315_){
_start:
{
lean_object* v___x_4316_; 
v___x_4316_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__0, &l_Lean_Meta_Sym_letToHave___lam__5___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0);
return v___x_4316_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1___redArg(){
_start:
{
lean_object* v___x_4318_; 
v___x_4318_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__0, &l_Lean_Meta_Sym_letToHave___lam__5___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0);
return v___x_4318_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1___redArg___boxed(lean_object* v___dummy_4319_){
_start:
{
lean_object* v_res_4320_; 
v_res_4320_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1___redArg();
return v_res_4320_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1(lean_object* v_00_u03b2_4321_){
_start:
{
lean_object* v___x_4322_; 
v___x_4322_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__0, &l_Lean_Meta_Sym_letToHave___lam__5___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0);
return v___x_4322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4(lean_object* v_00_u03b1_4323_, lean_object* v_x_4324_, uint8_t v_when_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_, lean_object* v___y_4329_, lean_object* v___y_4330_, lean_object* v___y_4331_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg(v_x_4324_, v_when_4325_, v___y_4326_, v___y_4327_, v___y_4328_, v___y_4329_, v___y_4330_, v___y_4331_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___boxed(lean_object* v_00_u03b1_4335_, lean_object* v_x_4336_, lean_object* v_when_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_){
_start:
{
uint8_t v_when_boxed_4345_; lean_object* v_res_4346_; 
v_when_boxed_4345_ = lean_unbox(v_when_4337_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4(v_00_u03b1_4335_, v_x_4336_, v_when_boxed_4345_, v___y_4338_, v___y_4339_, v___y_4340_, v___y_4341_, v___y_4342_, v___y_4343_);
v_res_4346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4346_, 0, _res.v0);
}
lean_dec(v___y_4343_);
lean_dec_ref(v___y_4342_);
lean_dec(v___y_4341_);
lean_dec_ref(v___y_4340_);
lean_dec(v___y_4339_);
lean_dec_ref(v___y_4338_);
return v_res_4346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5(lean_object* v_00_u03b1_4347_, lean_object* v_msg_4348_, lean_object* v___y_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg(v_msg_4348_, v___y_4351_, v___y_4352_, v___y_4353_, v___y_4354_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___boxed(lean_object* v_00_u03b1_4358_, lean_object* v_msg_4359_, lean_object* v___y_4360_, lean_object* v___y_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_, lean_object* v___y_4364_, lean_object* v___y_4365_, lean_object* v___y_4366_){
_start:
{
lean_object* v_res_4367_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5(v_00_u03b1_4358_, v_msg_4359_, v___y_4360_, v___y_4361_, v___y_4362_, v___y_4363_, v___y_4364_, v___y_4365_);
v_res_4367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4367_, 0, _res.v0);
}
lean_dec(v___y_4365_);
lean_dec_ref(v___y_4364_);
lean_dec(v___y_4363_);
lean_dec_ref(v___y_4362_);
lean_dec(v___y_4361_);
lean_dec_ref(v___y_4360_);
return v_res_4367_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5(lean_object* v_00_u03b1_4368_, lean_object* v_x_4369_, uint8_t v_isExporting_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_, lean_object* v___y_4376_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg(v_x_4369_, v_isExporting_4370_, v___y_4371_, v___y_4372_, v___y_4373_, v___y_4374_, v___y_4375_, v___y_4376_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___boxed(lean_object* v_00_u03b1_4380_, lean_object* v_x_4381_, lean_object* v_isExporting_4382_, lean_object* v___y_4383_, lean_object* v___y_4384_, lean_object* v___y_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_){
_start:
{
uint8_t v_isExporting_boxed_4390_; lean_object* v_res_4391_; 
v_isExporting_boxed_4390_ = lean_unbox(v_isExporting_4382_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5(v_00_u03b1_4380_, v_x_4381_, v_isExporting_boxed_4390_, v___y_4383_, v___y_4384_, v___y_4385_, v___y_4386_, v___y_4387_, v___y_4388_);
v_res_4391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4391_, 0, _res.v0);
}
lean_dec(v___y_4388_);
lean_dec_ref(v___y_4387_);
lean_dec(v___y_4386_);
lean_dec_ref(v___y_4385_);
lean_dec(v___y_4384_);
lean_dec_ref(v___y_4383_);
return v_res_4391_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_ReplaceS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_LetToHave(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_ReplaceS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_LetToHave(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_ReplaceS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_LetToHave(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_ReplaceS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_LetToHave(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_LetToHave(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_LetToHave(builtin);
}
#ifdef __cplusplus
}
#endif
