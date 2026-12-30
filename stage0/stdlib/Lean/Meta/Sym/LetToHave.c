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
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Sym_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_getFVar_x21(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_LocalContext_mkLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getZetaDeltaFVarIds___redArg(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "`Sym.letToHave` failed, type error"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1;
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "\nis not definitionally equal to"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "`Sym.letToHave` failed, function expected"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_isClean(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_isClean___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.Sym.LetToHave"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "_private.Lean.Meta.Sym.LetToHave.0.Lean.Meta.Sym.LetToHave.inferTypeO"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Meta.Sym.LetToHave.0.Lean.Meta.Sym.LetToHave.checkFun"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Meta.Sym.LetToHave.0.Lean.Meta.Sym.LetToHave.checkApp"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "_private.Lean.Meta.Sym.LetToHave.0.Lean.Meta.Sym.LetToHave.visitCore"};
static const lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_letToHave___lam__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_letToHave___lam__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__4(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_letToHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_letToHave___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_letToHave___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_letToHave___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_letToHave___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "`Sym.letToHave` internal error, input term has loose bound variables"};
static const lean_object* l_Lean_Meta_Sym_letToHave___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_letToHave___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_letToHave___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_letToHave___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(lean_object* v_a_1_, lean_object* v_visited_2_, lean_object* v_types_3_, lean_object* v_subst_4_, lean_object* v_a_x3f_5_){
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
lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_17_ = lean_st_ref_put(v_a_1_, v___x_16_);
v___x_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_18_, 0, v___x_14_);
return v___x_18_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0___boxed(lean_object* v_a_24_, lean_object* v_visited_25_, lean_object* v_types_26_, lean_object* v_subst_27_, lean_object* v_a_x3f_28_, lean_object* v___y_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(v_a_24_, v_visited_25_, v_types_26_, v_subst_27_, v_a_x3f_28_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg(lean_object* v_x_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_){
_start:
{
lean_object* v___x_47_; lean_object* v_visited_48_; lean_object* v_types_49_; lean_object* v_subst_50_; lean_object* v_visitedClosed_51_; lean_object* v_hasDepLetCache_52_; lean_object* v_numConverted_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_91_; 
v___x_47_ = lean_st_ref_take(v_a_39_);
v_visited_48_ = lean_ctor_get(v___x_47_, 0);
v_types_49_ = lean_ctor_get(v___x_47_, 1);
v_subst_50_ = lean_ctor_get(v___x_47_, 2);
v_visitedClosed_51_ = lean_ctor_get(v___x_47_, 3);
v_hasDepLetCache_52_ = lean_ctor_get(v___x_47_, 4);
v_numConverted_53_ = lean_ctor_get(v___x_47_, 5);
v_isSharedCheck_91_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_91_ == 0)
{
v___x_55_ = v___x_47_;
v_isShared_56_ = v_isSharedCheck_91_;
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
v_isShared_56_ = v_isSharedCheck_91_;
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
lean_object* v_reuseFailAlloc_90_; 
v_reuseFailAlloc_90_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_90_, 0, v___x_57_);
lean_ctor_set(v_reuseFailAlloc_90_, 1, v___x_57_);
lean_ctor_set(v_reuseFailAlloc_90_, 2, v___x_57_);
lean_ctor_set(v_reuseFailAlloc_90_, 3, v_visitedClosed_51_);
lean_ctor_set(v_reuseFailAlloc_90_, 4, v_hasDepLetCache_52_);
lean_ctor_set(v_reuseFailAlloc_90_, 5, v_numConverted_53_);
v___x_59_ = v_reuseFailAlloc_90_;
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
lean_object* v_a_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_78_; 
v_a_62_ = lean_ctor_get(v_r_61_, 0);
v_isSharedCheck_78_ = !lean_is_exclusive(v_r_61_);
if (v_isSharedCheck_78_ == 0)
{
v___x_64_ = v_r_61_;
v_isShared_65_ = v_isSharedCheck_78_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_a_62_);
lean_dec(v_r_61_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_78_;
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
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v_a_62_);
v___x_67_ = v_reuseFailAlloc_77_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
lean_object* v___x_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_75_; 
v___x_68_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(v_a_39_, v_visited_48_, v_types_49_, v_subst_50_, v___x_67_);
lean_dec_ref(v___x_67_);
v_isSharedCheck_75_ = !lean_is_exclusive(v___x_68_);
if (v_isSharedCheck_75_ == 0)
{
lean_object* v_unused_76_; 
v_unused_76_ = lean_ctor_get(v___x_68_, 0);
lean_dec(v_unused_76_);
v___x_70_ = v___x_68_;
v_isShared_71_ = v_isSharedCheck_75_;
goto v_resetjp_69_;
}
else
{
lean_dec(v___x_68_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_75_;
goto v_resetjp_69_;
}
v_resetjp_69_:
{
lean_object* v___x_73_; 
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 0, v_a_62_);
v___x_73_ = v___x_70_;
goto v_reusejp_72_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v_a_62_);
v___x_73_ = v_reuseFailAlloc_74_;
goto v_reusejp_72_;
}
v_reusejp_72_:
{
return v___x_73_;
}
}
}
}
}
else
{
lean_object* v_a_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_83_; uint8_t v_isShared_84_; uint8_t v_isSharedCheck_88_; 
v_a_79_ = lean_ctor_get(v_r_61_, 0);
lean_inc(v_a_79_);
lean_dec_ref_known(v_r_61_, 1);
v___x_80_ = lean_box(0);
v___x_81_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(v_a_39_, v_visited_48_, v_types_49_, v_subst_50_, v___x_80_);
v_isSharedCheck_88_ = !lean_is_exclusive(v___x_81_);
if (v_isSharedCheck_88_ == 0)
{
lean_object* v_unused_89_; 
v_unused_89_ = lean_ctor_get(v___x_81_, 0);
lean_dec(v_unused_89_);
v___x_83_ = v___x_81_;
v_isShared_84_ = v_isSharedCheck_88_;
goto v_resetjp_82_;
}
else
{
lean_dec(v___x_81_);
v___x_83_ = lean_box(0);
v_isShared_84_ = v_isSharedCheck_88_;
goto v_resetjp_82_;
}
v_resetjp_82_:
{
lean_object* v___x_86_; 
if (v_isShared_84_ == 0)
{
lean_ctor_set_tag(v___x_83_, 1);
lean_ctor_set(v___x_83_, 0, v_a_79_);
v___x_86_ = v___x_83_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v_a_79_);
v___x_86_ = v_reuseFailAlloc_87_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
return v___x_86_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___boxed(lean_object* v_x_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg(v_x_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_);
lean_dec(v_a_100_);
lean_dec_ref(v_a_99_);
lean_dec(v_a_98_);
lean_dec_ref(v_a_97_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
lean_dec(v_a_94_);
lean_dec_ref(v_a_93_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope(lean_object* v_00_u03b1_103_, lean_object* v_x_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_){
_start:
{
lean_object* v___x_114_; lean_object* v_visited_115_; lean_object* v_types_116_; lean_object* v_subst_117_; lean_object* v_visitedClosed_118_; lean_object* v_hasDepLetCache_119_; lean_object* v_numConverted_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_158_; 
v___x_114_ = lean_st_ref_take(v_a_106_);
v_visited_115_ = lean_ctor_get(v___x_114_, 0);
v_types_116_ = lean_ctor_get(v___x_114_, 1);
v_subst_117_ = lean_ctor_get(v___x_114_, 2);
v_visitedClosed_118_ = lean_ctor_get(v___x_114_, 3);
v_hasDepLetCache_119_ = lean_ctor_get(v___x_114_, 4);
v_numConverted_120_ = lean_ctor_get(v___x_114_, 5);
v_isSharedCheck_158_ = !lean_is_exclusive(v___x_114_);
if (v_isSharedCheck_158_ == 0)
{
v___x_122_ = v___x_114_;
v_isShared_123_ = v_isSharedCheck_158_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_numConverted_120_);
lean_inc(v_hasDepLetCache_119_);
lean_inc(v_visitedClosed_118_);
lean_inc(v_subst_117_);
lean_inc(v_types_116_);
lean_inc(v_visited_115_);
lean_dec(v___x_114_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_158_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v___x_124_; lean_object* v___x_126_; 
v___x_124_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 2, v___x_124_);
lean_ctor_set(v___x_122_, 1, v___x_124_);
lean_ctor_set(v___x_122_, 0, v___x_124_);
v___x_126_ = v___x_122_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_157_; 
v_reuseFailAlloc_157_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_157_, 0, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_157_, 1, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_157_, 2, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_157_, 3, v_visitedClosed_118_);
lean_ctor_set(v_reuseFailAlloc_157_, 4, v_hasDepLetCache_119_);
lean_ctor_set(v_reuseFailAlloc_157_, 5, v_numConverted_120_);
v___x_126_ = v_reuseFailAlloc_157_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
lean_object* v___x_127_; lean_object* v_r_128_; 
v___x_127_ = lean_st_ref_put(v_a_106_, v___x_126_);
lean_inc(v_a_112_);
lean_inc_ref(v_a_111_);
lean_inc(v_a_110_);
lean_inc_ref(v_a_109_);
lean_inc(v_a_108_);
lean_inc_ref(v_a_107_);
lean_inc(v_a_106_);
lean_inc_ref(v_a_105_);
v_r_128_ = lean_apply_9(v_x_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, lean_box(0));
if (lean_ptr_tag(v_r_128_) == 0)
{
lean_object* v_a_129_; lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_145_; 
v_a_129_ = lean_ctor_get(v_r_128_, 0);
v_isSharedCheck_145_ = !lean_is_exclusive(v_r_128_);
if (v_isSharedCheck_145_ == 0)
{
v___x_131_ = v_r_128_;
v_isShared_132_ = v_isSharedCheck_145_;
goto v_resetjp_130_;
}
else
{
lean_inc(v_a_129_);
lean_dec(v_r_128_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_145_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v___x_134_; 
lean_inc(v_a_129_);
if (v_isShared_132_ == 0)
{
lean_ctor_set_tag(v___x_131_, 1);
v___x_134_ = v___x_131_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v_a_129_);
v___x_134_ = v_reuseFailAlloc_144_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
lean_object* v___x_135_; lean_object* v___x_137_; uint8_t v_isShared_138_; uint8_t v_isSharedCheck_142_; 
v___x_135_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(v_a_106_, v_visited_115_, v_types_116_, v_subst_117_, v___x_134_);
lean_dec_ref(v___x_134_);
v_isSharedCheck_142_ = !lean_is_exclusive(v___x_135_);
if (v_isSharedCheck_142_ == 0)
{
lean_object* v_unused_143_; 
v_unused_143_ = lean_ctor_get(v___x_135_, 0);
lean_dec(v_unused_143_);
v___x_137_ = v___x_135_;
v_isShared_138_ = v_isSharedCheck_142_;
goto v_resetjp_136_;
}
else
{
lean_dec(v___x_135_);
v___x_137_ = lean_box(0);
v_isShared_138_ = v_isSharedCheck_142_;
goto v_resetjp_136_;
}
v_resetjp_136_:
{
lean_object* v___x_140_; 
if (v_isShared_138_ == 0)
{
lean_ctor_set(v___x_137_, 0, v_a_129_);
v___x_140_ = v___x_137_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v_a_129_);
v___x_140_ = v_reuseFailAlloc_141_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
return v___x_140_;
}
}
}
}
}
else
{
lean_object* v_a_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_155_; 
v_a_146_ = lean_ctor_get(v_r_128_, 0);
lean_inc(v_a_146_);
lean_dec_ref_known(v_r_128_, 1);
v___x_147_ = lean_box(0);
v___x_148_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___lam__0(v_a_106_, v_visited_115_, v_types_116_, v_subst_117_, v___x_147_);
v_isSharedCheck_155_ = !lean_is_exclusive(v___x_148_);
if (v_isSharedCheck_155_ == 0)
{
lean_object* v_unused_156_; 
v_unused_156_ = lean_ctor_get(v___x_148_, 0);
lean_dec(v_unused_156_);
v___x_150_ = v___x_148_;
v_isShared_151_ = v_isSharedCheck_155_;
goto v_resetjp_149_;
}
else
{
lean_dec(v___x_148_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_155_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_153_; 
if (v_isShared_151_ == 0)
{
lean_ctor_set_tag(v___x_150_, 1);
lean_ctor_set(v___x_150_, 0, v_a_146_);
v___x_153_ = v___x_150_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v_a_146_);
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
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___boxed(lean_object* v_00_u03b1_159_, lean_object* v_x_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_){
_start:
{
lean_object* v_res_170_; 
v_res_170_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope(v_00_u03b1_159_, v_x_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_);
lean_dec(v_a_168_);
lean_dec_ref(v_a_167_);
lean_dec(v_a_166_);
lean_dec_ref(v_a_165_);
lean_dec(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec_ref(v_a_161_);
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_171_, lean_object* v_x_172_){
_start:
{
if (!lean_is_scalar(v_x_172_))
{
lean_object* v_key_173_; lean_object* v_value_174_; lean_object* v_tail_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_201_; 
v_key_173_ = lean_ctor_get(v_x_172_, 0);
v_value_174_ = lean_ctor_get(v_x_172_, 1);
v_tail_175_ = lean_ctor_get(v_x_172_, 2);
v_isSharedCheck_201_ = !lean_is_exclusive(v_x_172_);
if (v_isSharedCheck_201_ == 0)
{
v___x_177_ = v_x_172_;
v_isShared_178_ = v_isSharedCheck_201_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_tail_175_);
lean_inc(v_value_174_);
lean_inc(v_key_173_);
lean_dec(v_x_172_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_201_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v___x_179_; size_t v___x_180_; size_t v___x_181_; size_t v___x_182_; uint64_t v___x_183_; uint64_t v___x_184_; uint64_t v___x_185_; uint64_t v_fold_186_; uint64_t v___x_187_; uint64_t v___x_188_; uint64_t v___x_189_; size_t v___x_190_; size_t v___x_191_; size_t v___x_192_; size_t v___x_193_; size_t v___x_194_; lean_object* v___x_195_; lean_object* v___x_197_; 
v___x_179_ = lean_array_get_size(v_x_171_);
v___x_180_ = lean_ptr_addr(v_key_173_);
v___x_181_ = ((size_t)3ULL);
v___x_182_ = lean_usize_shift_right(v___x_180_, v___x_181_);
v___x_183_ = lean_usize_to_uint64(v___x_182_);
v___x_184_ = 32ULL;
v___x_185_ = lean_uint64_shift_right(v___x_183_, v___x_184_);
v_fold_186_ = lean_uint64_xor(v___x_183_, v___x_185_);
v___x_187_ = 16ULL;
v___x_188_ = lean_uint64_shift_right(v_fold_186_, v___x_187_);
v___x_189_ = lean_uint64_xor(v_fold_186_, v___x_188_);
v___x_190_ = lean_uint64_to_usize(v___x_189_);
v___x_191_ = lean_usize_of_nat(v___x_179_);
v___x_192_ = ((size_t)1ULL);
v___x_193_ = lean_usize_sub(v___x_191_, v___x_192_);
v___x_194_ = lean_usize_land(v___x_190_, v___x_193_);
v___x_195_ = lean_array_uget_borrowed(v_x_171_, v___x_194_);
lean_inc(v___x_195_);
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 2, v___x_195_);
v___x_197_ = v___x_177_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v_key_173_);
lean_ctor_set(v_reuseFailAlloc_200_, 1, v_value_174_);
lean_ctor_set(v_reuseFailAlloc_200_, 2, v___x_195_);
v___x_197_ = v_reuseFailAlloc_200_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_198_; 
v___x_198_ = lean_array_uset(v_x_171_, v___x_194_, v___x_197_);
v_x_171_ = v___x_198_;
v_x_172_ = v_tail_175_;
goto _start;
}
}
}
else
{
return v_x_171_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4___redArg(lean_object* v_i_202_, lean_object* v_source_203_, lean_object* v_target_204_){
_start:
{
lean_object* v___x_205_; uint8_t v___x_206_; 
v___x_205_ = lean_array_get_size(v_source_203_);
v___x_206_ = lean_nat_dec_lt(v_i_202_, v___x_205_);
if (v___x_206_ == 0)
{
lean_dec_ref(v_source_203_);
lean_dec(v_i_202_);
return v_target_204_;
}
else
{
lean_object* v_xs_207_; lean_object* v_es_208_; lean_object* v___x_209_; lean_object* v_source_210_; lean_object* v_target_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v_xs_207_ = lean_ensure_exclusive_array(v_source_203_);
v_es_208_ = lean_array_fget_borrowed(v_xs_207_, v_i_202_);
v___x_209_ = lean_box(0);
v_source_210_ = lean_array_fset_exclusive_no_dec(v_xs_207_, v_i_202_, v___x_209_);
v_target_211_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4_spec__5___redArg(v_target_204_, v_es_208_);
v___x_212_ = lean_unsigned_to_nat(1u);
v___x_213_ = lean_nat_add(v_i_202_, v___x_212_);
lean_dec(v_i_202_);
v_i_202_ = v___x_213_;
v_source_203_ = v_source_210_;
v_target_204_ = v_target_211_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3___redArg(lean_object* v_data_215_){
_start:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v_nbuckets_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_216_ = lean_array_get_size(v_data_215_);
v___x_217_ = lean_unsigned_to_nat(2u);
v_nbuckets_218_ = lean_nat_mul(v___x_216_, v___x_217_);
v___x_219_ = lean_unsigned_to_nat(0u);
v___x_220_ = lean_box(0);
v___x_221_ = lean_mk_array(v_nbuckets_218_, v___x_220_);
v___x_222_ = lean_array_propagate_mark(v_data_215_, v___x_221_);
v___x_223_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4___redArg(v___x_219_, v_data_215_, v___x_222_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4___redArg(lean_object* v_a_224_, lean_object* v_b_225_, lean_object* v_x_226_){
_start:
{
if (!lean_is_scalar(v_x_226_))
{
lean_object* v_key_227_; lean_object* v_value_228_; lean_object* v_tail_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_243_; 
v_key_227_ = lean_ctor_get(v_x_226_, 0);
v_value_228_ = lean_ctor_get(v_x_226_, 1);
v_tail_229_ = lean_ctor_get(v_x_226_, 2);
v_isSharedCheck_243_ = !lean_is_exclusive(v_x_226_);
if (v_isSharedCheck_243_ == 0)
{
v___x_231_ = v_x_226_;
v_isShared_232_ = v_isSharedCheck_243_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_tail_229_);
lean_inc(v_value_228_);
lean_inc(v_key_227_);
lean_dec(v_x_226_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_243_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
size_t v___x_233_; size_t v___x_234_; uint8_t v___x_235_; 
v___x_233_ = lean_ptr_addr(v_key_227_);
v___x_234_ = lean_ptr_addr(v_a_224_);
v___x_235_ = lean_usize_dec_eq(v___x_233_, v___x_234_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; lean_object* v___x_238_; 
v___x_236_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4___redArg(v_a_224_, v_b_225_, v_tail_229_);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 2, v___x_236_);
v___x_238_ = v___x_231_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v_key_227_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_value_228_);
lean_ctor_set(v_reuseFailAlloc_239_, 2, v___x_236_);
v___x_238_ = v_reuseFailAlloc_239_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
return v___x_238_;
}
}
else
{
lean_object* v___x_241_; 
lean_dec(v_value_228_);
lean_dec(v_key_227_);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 1, v_b_225_);
lean_ctor_set(v___x_231_, 0, v_a_224_);
v___x_241_ = v___x_231_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v_a_224_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v_b_225_);
lean_ctor_set(v_reuseFailAlloc_242_, 2, v_tail_229_);
v___x_241_ = v_reuseFailAlloc_242_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
return v___x_241_;
}
}
}
}
else
{
lean_dec(v_b_225_);
lean_dec_ref(v_a_224_);
return v_x_226_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg(lean_object* v_a_244_, lean_object* v_x_245_){
_start:
{
if (!lean_is_scalar(v_x_245_))
{
lean_object* v_key_247_; lean_object* v_tail_248_; size_t v___x_249_; size_t v___x_250_; uint8_t v___x_251_; 
v_key_247_ = lean_ctor_get(v_x_245_, 0);
v_tail_248_ = lean_ctor_get(v_x_245_, 2);
v___x_249_ = lean_ptr_addr(v_key_247_);
v___x_250_ = lean_ptr_addr(v_a_244_);
v___x_251_ = lean_usize_dec_eq(v___x_249_, v___x_250_);
if (v___x_251_ == 0)
{
v_x_245_ = v_tail_248_;
goto _start;
}
else
{
return v___x_251_;
}
}
else
{
uint8_t v___x_246_; 
v___x_246_ = 0;
return v___x_246_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg___boxed(lean_object* v_a_253_, lean_object* v_x_254_){
_start:
{
uint8_t v_res_255_; lean_object* v_r_256_; 
v_res_255_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg(v_a_253_, v_x_254_);
lean_dec(v_x_254_);
lean_dec_ref(v_a_253_);
v_r_256_ = lean_box(v_res_255_);
return v_r_256_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(lean_object* v_m_257_, lean_object* v_a_258_, lean_object* v_b_259_){
_start:
{
lean_object* v_size_260_; lean_object* v_buckets_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_307_; 
v_size_260_ = lean_ctor_get(v_m_257_, 0);
v_buckets_261_ = lean_ctor_get(v_m_257_, 1);
v_isSharedCheck_307_ = !lean_is_exclusive(v_m_257_);
if (v_isSharedCheck_307_ == 0)
{
v___x_263_ = v_m_257_;
v_isShared_264_ = v_isSharedCheck_307_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_buckets_261_);
lean_inc(v_size_260_);
lean_dec(v_m_257_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_307_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v___x_265_; size_t v___x_266_; size_t v___x_267_; size_t v___x_268_; uint64_t v___x_269_; uint64_t v___x_270_; uint64_t v___x_271_; uint64_t v_fold_272_; uint64_t v___x_273_; uint64_t v___x_274_; uint64_t v___x_275_; size_t v___x_276_; size_t v___x_277_; size_t v___x_278_; size_t v___x_279_; size_t v___x_280_; lean_object* v_bkt_281_; uint8_t v___x_282_; 
v___x_265_ = lean_array_get_size(v_buckets_261_);
v___x_266_ = lean_ptr_addr(v_a_258_);
v___x_267_ = ((size_t)3ULL);
v___x_268_ = lean_usize_shift_right(v___x_266_, v___x_267_);
v___x_269_ = lean_usize_to_uint64(v___x_268_);
v___x_270_ = 32ULL;
v___x_271_ = lean_uint64_shift_right(v___x_269_, v___x_270_);
v_fold_272_ = lean_uint64_xor(v___x_269_, v___x_271_);
v___x_273_ = 16ULL;
v___x_274_ = lean_uint64_shift_right(v_fold_272_, v___x_273_);
v___x_275_ = lean_uint64_xor(v_fold_272_, v___x_274_);
v___x_276_ = lean_uint64_to_usize(v___x_275_);
v___x_277_ = lean_usize_of_nat(v___x_265_);
v___x_278_ = ((size_t)1ULL);
v___x_279_ = lean_usize_sub(v___x_277_, v___x_278_);
v___x_280_ = lean_usize_land(v___x_276_, v___x_279_);
v_bkt_281_ = lean_array_uget_borrowed(v_buckets_261_, v___x_280_);
v___x_282_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg(v_a_258_, v_bkt_281_);
if (v___x_282_ == 0)
{
lean_object* v___x_283_; lean_object* v_size_x27_284_; lean_object* v___x_285_; lean_object* v_buckets_x27_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_283_ = lean_unsigned_to_nat(1u);
v_size_x27_284_ = lean_nat_add(v_size_260_, v___x_283_);
lean_dec(v_size_260_);
lean_inc(v_bkt_281_);
v___x_285_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_285_, 0, v_a_258_);
lean_ctor_set(v___x_285_, 1, v_b_259_);
lean_ctor_set(v___x_285_, 2, v_bkt_281_);
v_buckets_x27_286_ = lean_array_uset(v_buckets_261_, v___x_280_, v___x_285_);
v___x_287_ = lean_unsigned_to_nat(4u);
v___x_288_ = lean_nat_mul(v_size_x27_284_, v___x_287_);
v___x_289_ = lean_unsigned_to_nat(3u);
v___x_290_ = lean_nat_div(v___x_288_, v___x_289_);
lean_dec(v___x_288_);
v___x_291_ = lean_array_get_size(v_buckets_x27_286_);
v___x_292_ = lean_nat_dec_le(v___x_290_, v___x_291_);
lean_dec(v___x_290_);
if (v___x_292_ == 0)
{
lean_object* v_val_293_; lean_object* v___x_295_; 
v_val_293_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3___redArg(v_buckets_x27_286_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 1, v_val_293_);
lean_ctor_set(v___x_263_, 0, v_size_x27_284_);
v___x_295_ = v___x_263_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v_size_x27_284_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v_val_293_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
else
{
lean_object* v___x_298_; 
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 1, v_buckets_x27_286_);
lean_ctor_set(v___x_263_, 0, v_size_x27_284_);
v___x_298_ = v___x_263_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_size_x27_284_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_buckets_x27_286_);
v___x_298_ = v_reuseFailAlloc_299_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
return v___x_298_;
}
}
}
else
{
lean_object* v___x_300_; lean_object* v_buckets_x27_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_305_; 
lean_inc(v_bkt_281_);
v___x_300_ = lean_box(0);
v_buckets_x27_301_ = lean_array_uset(v_buckets_261_, v___x_280_, v___x_300_);
v___x_302_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4___redArg(v_a_258_, v_b_259_, v_bkt_281_);
v___x_303_ = lean_array_uset(v_buckets_x27_301_, v___x_280_, v___x_302_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 1, v___x_303_);
v___x_305_ = v___x_263_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v_size_260_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v___x_303_);
v___x_305_ = v_reuseFailAlloc_306_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
return v___x_305_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg(lean_object* v_a_308_, lean_object* v_x_309_){
_start:
{
if (!lean_is_scalar(v_x_309_))
{
lean_object* v_key_311_; lean_object* v_value_312_; lean_object* v_tail_313_; size_t v___x_314_; size_t v___x_315_; uint8_t v___x_316_; 
v_key_311_ = lean_ctor_get(v_x_309_, 0);
v_value_312_ = lean_ctor_get(v_x_309_, 1);
v_tail_313_ = lean_ctor_get(v_x_309_, 2);
v___x_314_ = lean_ptr_addr(v_key_311_);
v___x_315_ = lean_ptr_addr(v_a_308_);
v___x_316_ = lean_usize_dec_eq(v___x_314_, v___x_315_);
if (v___x_316_ == 0)
{
v_x_309_ = v_tail_313_;
goto _start;
}
else
{
lean_object* v___x_318_; 
lean_inc(v_value_312_);
v___x_318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_318_, 0, v_value_312_);
return v___x_318_;
}
}
else
{
lean_object* v___x_310_; 
v___x_310_ = lean_box(0);
return v___x_310_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg___boxed(lean_object* v_a_319_, lean_object* v_x_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg(v_a_319_, v_x_320_);
lean_dec(v_x_320_);
lean_dec_ref(v_a_319_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(lean_object* v_m_322_, lean_object* v_a_323_){
_start:
{
lean_object* v_buckets_324_; lean_object* v___x_325_; size_t v___x_326_; size_t v___x_327_; size_t v___x_328_; uint64_t v___x_329_; uint64_t v___x_330_; uint64_t v___x_331_; uint64_t v_fold_332_; uint64_t v___x_333_; uint64_t v___x_334_; uint64_t v___x_335_; size_t v___x_336_; size_t v___x_337_; size_t v___x_338_; size_t v___x_339_; size_t v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; 
v_buckets_324_ = lean_ctor_get(v_m_322_, 1);
v___x_325_ = lean_array_get_size(v_buckets_324_);
v___x_326_ = lean_ptr_addr(v_a_323_);
v___x_327_ = ((size_t)3ULL);
v___x_328_ = lean_usize_shift_right(v___x_326_, v___x_327_);
v___x_329_ = lean_usize_to_uint64(v___x_328_);
v___x_330_ = 32ULL;
v___x_331_ = lean_uint64_shift_right(v___x_329_, v___x_330_);
v_fold_332_ = lean_uint64_xor(v___x_329_, v___x_331_);
v___x_333_ = 16ULL;
v___x_334_ = lean_uint64_shift_right(v_fold_332_, v___x_333_);
v___x_335_ = lean_uint64_xor(v_fold_332_, v___x_334_);
v___x_336_ = lean_uint64_to_usize(v___x_335_);
v___x_337_ = lean_usize_of_nat(v___x_325_);
v___x_338_ = ((size_t)1ULL);
v___x_339_ = lean_usize_sub(v___x_337_, v___x_338_);
v___x_340_ = lean_usize_land(v___x_336_, v___x_339_);
v___x_341_ = lean_array_uget_borrowed(v_buckets_324_, v___x_340_);
v___x_342_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg(v_a_323_, v___x_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg___boxed(lean_object* v_m_343_, lean_object* v_a_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_m_343_, v_a_344_);
lean_dec_ref(v_a_344_);
lean_dec_ref(v_m_343_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(lean_object* v_e_346_, lean_object* v_k_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
lean_object* v___x_357_; lean_object* v_hasDepLetCache_358_; lean_object* v___x_359_; 
v___x_357_ = lean_st_ref_get(v_a_349_);
v_hasDepLetCache_358_ = lean_ctor_get(v___x_357_, 4);
lean_inc_ref(v_hasDepLetCache_358_);
lean_dec(v___x_357_);
v___x_359_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_hasDepLetCache_358_, v_e_346_);
lean_dec_ref(v_hasDepLetCache_358_);
if (lean_obj_tag(v___x_359_) == 1)
{
lean_object* v_val_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_367_; 
lean_dec_ref(v_k_347_);
lean_dec_ref(v_e_346_);
v_val_360_ = lean_ctor_get(v___x_359_, 0);
v_isSharedCheck_367_ = !lean_is_exclusive(v___x_359_);
if (v_isSharedCheck_367_ == 0)
{
v___x_362_ = v___x_359_;
v_isShared_363_ = v_isSharedCheck_367_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_val_360_);
lean_dec(v___x_359_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_367_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
lean_object* v___x_365_; 
if (v_isShared_363_ == 0)
{
lean_ctor_set_tag(v___x_362_, 0);
v___x_365_ = v___x_362_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v_val_360_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
return v___x_365_;
}
}
}
else
{
lean_object* v___x_368_; 
lean_dec(v___x_359_);
lean_inc(v_a_355_);
lean_inc_ref(v_a_354_);
lean_inc(v_a_353_);
lean_inc_ref(v_a_352_);
lean_inc(v_a_351_);
lean_inc_ref(v_a_350_);
lean_inc(v_a_349_);
lean_inc_ref(v_a_348_);
v___x_368_ = lean_apply_9(v_k_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, lean_box(0));
if (lean_ptr_tag(v___x_368_) == 0)
{
lean_object* v_a_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_392_; 
v_a_369_ = lean_ctor_get(v___x_368_, 0);
v_isSharedCheck_392_ = !lean_is_exclusive(v___x_368_);
if (v_isSharedCheck_392_ == 0)
{
v___x_371_ = v___x_368_;
v_isShared_372_ = v_isSharedCheck_392_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_a_369_);
lean_dec(v___x_368_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_392_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_373_; lean_object* v_visited_374_; lean_object* v_types_375_; lean_object* v_subst_376_; lean_object* v_visitedClosed_377_; lean_object* v_hasDepLetCache_378_; lean_object* v_numConverted_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_391_; 
v___x_373_ = lean_st_ref_take(v_a_349_);
v_visited_374_ = lean_ctor_get(v___x_373_, 0);
v_types_375_ = lean_ctor_get(v___x_373_, 1);
v_subst_376_ = lean_ctor_get(v___x_373_, 2);
v_visitedClosed_377_ = lean_ctor_get(v___x_373_, 3);
v_hasDepLetCache_378_ = lean_ctor_get(v___x_373_, 4);
v_numConverted_379_ = lean_ctor_get(v___x_373_, 5);
v_isSharedCheck_391_ = !lean_is_exclusive(v___x_373_);
if (v_isSharedCheck_391_ == 0)
{
v___x_381_ = v___x_373_;
v_isShared_382_ = v_isSharedCheck_391_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_numConverted_379_);
lean_inc(v_hasDepLetCache_378_);
lean_inc(v_visitedClosed_377_);
lean_inc(v_subst_376_);
lean_inc(v_types_375_);
lean_inc(v_visited_374_);
lean_dec(v___x_373_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_391_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_383_; lean_object* v___x_385_; 
lean_inc(v_a_369_);
v___x_383_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_hasDepLetCache_378_, v_e_346_, v_a_369_);
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 4, v___x_383_);
v___x_385_ = v___x_381_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v_visited_374_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v_types_375_);
lean_ctor_set(v_reuseFailAlloc_390_, 2, v_subst_376_);
lean_ctor_set(v_reuseFailAlloc_390_, 3, v_visitedClosed_377_);
lean_ctor_set(v_reuseFailAlloc_390_, 4, v___x_383_);
lean_ctor_set(v_reuseFailAlloc_390_, 5, v_numConverted_379_);
v___x_385_ = v_reuseFailAlloc_390_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
lean_object* v___x_386_; lean_object* v___x_388_; 
v___x_386_ = lean_st_ref_put(v_a_349_, v___x_385_);
if (v_isShared_372_ == 0)
{
v___x_388_ = v___x_371_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v_a_369_);
v___x_388_ = v_reuseFailAlloc_389_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
return v___x_388_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_346_);
return v___x_368_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached___boxed(lean_object* v_e_393_, lean_object* v_k_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_){
_start:
{
lean_object* v_res_404_; 
v_res_404_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_393_, v_k_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
lean_dec(v_a_402_);
lean_dec_ref(v_a_401_);
lean_dec(v_a_400_);
lean_dec_ref(v_a_399_);
lean_dec(v_a_398_);
lean_dec_ref(v_a_397_);
lean_dec(v_a_396_);
lean_dec_ref(v_a_395_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0(lean_object* v_00_u03b2_405_, lean_object* v_m_406_, lean_object* v_a_407_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_m_406_, v_a_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___boxed(lean_object* v_00_u03b2_409_, lean_object* v_m_410_, lean_object* v_a_411_){
_start:
{
lean_object* v_res_412_; 
v_res_412_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0(v_00_u03b2_409_, v_m_410_, v_a_411_);
lean_dec_ref(v_a_411_);
lean_dec_ref(v_m_410_);
return v_res_412_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1(lean_object* v_00_u03b2_413_, lean_object* v_m_414_, lean_object* v_a_415_, lean_object* v_b_416_){
_start:
{
lean_object* v___x_417_; 
v___x_417_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_m_414_, v_a_415_, v_b_416_);
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0(lean_object* v_00_u03b2_418_, lean_object* v_a_419_, lean_object* v_x_420_){
_start:
{
lean_object* v___x_421_; 
v___x_421_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___redArg(v_a_419_, v_x_420_);
return v___x_421_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0___boxed(lean_object* v_00_u03b2_422_, lean_object* v_a_423_, lean_object* v_x_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0_spec__0(v_00_u03b2_422_, v_a_423_, v_x_424_);
lean_dec(v_x_424_);
lean_dec_ref(v_a_423_);
return v_res_425_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2(lean_object* v_00_u03b2_426_, lean_object* v_a_427_, lean_object* v_x_428_){
_start:
{
uint8_t v___x_429_; 
v___x_429_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___redArg(v_a_427_, v_x_428_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2___boxed(lean_object* v_00_u03b2_430_, lean_object* v_a_431_, lean_object* v_x_432_){
_start:
{
uint8_t v_res_433_; lean_object* v_r_434_; 
v_res_433_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__2(v_00_u03b2_430_, v_a_431_, v_x_432_);
lean_dec(v_x_432_);
lean_dec_ref(v_a_431_);
v_r_434_ = lean_box(v_res_433_);
return v_r_434_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3(lean_object* v_00_u03b2_435_, lean_object* v_data_436_){
_start:
{
lean_object* v___x_437_; 
v___x_437_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3___redArg(v_data_436_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4(lean_object* v_00_u03b2_438_, lean_object* v_a_439_, lean_object* v_b_440_, lean_object* v_x_441_){
_start:
{
lean_object* v___x_442_; 
v___x_442_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__4___redArg(v_a_439_, v_b_440_, v_x_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_443_, lean_object* v_i_444_, lean_object* v_source_445_, lean_object* v_target_446_){
_start:
{
lean_object* v___x_447_; 
v___x_447_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4___redArg(v_i_444_, v_source_445_, v_target_446_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_448_, lean_object* v_x_449_, lean_object* v_x_450_){
_start:
{
lean_object* v___x_451_; 
v___x_451_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1_spec__3_spec__4_spec__5___redArg(v_x_449_, v_x_450_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__0___boxed(lean_object* v_t_452_, lean_object* v_b_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_){
_start:
{
lean_object* v_res_463_; 
v_res_463_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__0(v_t_452_, v_b_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec_ref(v___y_456_);
lean_dec(v___y_455_);
lean_dec_ref(v___y_454_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1(lean_object* v_type_464_, lean_object* v_value_465_, lean_object* v_body_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_type_464_, v___y_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_);
if (lean_ptr_tag(v___x_476_) == 0)
{
lean_object* v_a_477_; uint8_t v___x_478_; 
v_a_477_ = lean_ctor_get(v___x_476_, 0);
v___x_478_ = lean_unbox(v_a_477_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; 
lean_dec_ref_known(v___x_476_, 1);
v___x_479_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_value_465_, v___y_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_);
if (lean_ptr_tag(v___x_479_) == 0)
{
lean_object* v_a_480_; uint8_t v___x_481_; 
v_a_480_ = lean_ctor_get(v___x_479_, 0);
v___x_481_ = lean_unbox(v_a_480_);
if (v___x_481_ == 0)
{
lean_object* v___x_482_; 
lean_dec_ref_known(v___x_479_, 1);
v___x_482_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_body_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_);
return v___x_482_;
}
else
{
lean_dec_ref(v_body_466_);
return v___x_479_;
}
}
else
{
lean_dec_ref(v_body_466_);
return v___x_479_;
}
}
else
{
lean_dec_ref(v_body_466_);
lean_dec_ref(v_value_465_);
return v___x_476_;
}
}
else
{
lean_dec_ref(v_body_466_);
lean_dec_ref(v_value_465_);
return v___x_476_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1___boxed(lean_object* v_type_483_, lean_object* v_value_484_, lean_object* v_body_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1(v_type_483_, v_value_484_, v_body_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_);
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
lean_dec(v___y_491_);
lean_dec_ref(v___y_490_);
lean_dec(v___y_489_);
lean_dec_ref(v___y_488_);
lean_dec(v___y_487_);
lean_dec_ref(v___y_486_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2(lean_object* v_fn_496_, lean_object* v_arg_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_){
_start:
{
lean_object* v___x_507_; 
v___x_507_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_fn_496_, v___y_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_);
if (lean_ptr_tag(v___x_507_) == 0)
{
lean_object* v_a_508_; uint8_t v___x_509_; 
v_a_508_ = lean_ctor_get(v___x_507_, 0);
v___x_509_ = lean_unbox(v_a_508_);
if (v___x_509_ == 0)
{
lean_object* v___x_510_; 
lean_dec_ref_known(v___x_507_, 1);
v___x_510_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_arg_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_);
return v___x_510_;
}
else
{
lean_dec_ref(v_arg_497_);
return v___x_507_;
}
}
else
{
lean_dec_ref(v_arg_497_);
return v___x_507_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2___boxed(lean_object* v_fn_511_, lean_object* v_arg_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2(v_fn_511_, v_arg_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_);
lean_dec(v___y_520_);
lean_dec_ref(v___y_519_);
lean_dec(v___y_518_);
lean_dec_ref(v___y_517_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec(v___y_514_);
lean_dec_ref(v___y_513_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___boxed(lean_object* v_e_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_){
_start:
{
lean_object* v_res_533_; 
v_res_533_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_e_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_);
lean_dec(v_a_531_);
lean_dec_ref(v_a_530_);
lean_dec(v_a_529_);
lean_dec_ref(v_a_528_);
lean_dec(v_a_527_);
lean_dec_ref(v_a_526_);
lean_dec(v_a_525_);
lean_dec_ref(v_a_524_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(lean_object* v_e_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_){
_start:
{
lean_object* v_t_545_; lean_object* v_b_546_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v___y_552_; lean_object* v___y_553_; lean_object* v___y_554_; 
switch(lean_ptr_tag(v_e_534_))
{
case 8:
{
uint8_t v_nondep_557_; 
v_nondep_557_ = lean_ctor_get_uint8(v_e_534_, sizeof(void*)*4 + 8);
if (v_nondep_557_ == 0)
{
uint8_t v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
lean_dec_ref_known(v_e_534_, 4);
v___x_558_ = 1;
v___x_559_ = lean_box(v___x_558_);
v___x_560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
return v___x_560_;
}
else
{
lean_object* v_type_561_; lean_object* v_value_562_; lean_object* v_body_563_; lean_object* v___f_564_; lean_object* v___x_565_; 
v_type_561_ = lean_ctor_get(v_e_534_, 1);
v_value_562_ = lean_ctor_get(v_e_534_, 2);
v_body_563_ = lean_ctor_get(v_e_534_, 3);
lean_inc_ref(v_body_563_);
lean_inc_ref(v_value_562_);
lean_inc_ref(v_type_561_);
v___f_564_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__1___boxed), 12, 3);
lean_closure_set(v___f_564_, 0, v_type_561_);
lean_closure_set(v___f_564_, 1, v_value_562_);
lean_closure_set(v___f_564_, 2, v_body_563_);
v___x_565_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_534_, v___f_564_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, v_a_542_);
return v___x_565_;
}
}
case 5:
{
lean_object* v_fn_566_; lean_object* v_arg_567_; lean_object* v___f_568_; lean_object* v___x_569_; 
v_fn_566_ = lean_ctor_get(v_e_534_, 0);
v_arg_567_ = lean_ctor_get(v_e_534_, 1);
lean_inc_ref(v_arg_567_);
lean_inc_ref(v_fn_566_);
v___f_568_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__2___boxed), 11, 2);
lean_closure_set(v___f_568_, 0, v_fn_566_);
lean_closure_set(v___f_568_, 1, v_arg_567_);
v___x_569_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_534_, v___f_568_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, v_a_542_);
return v___x_569_;
}
case 6:
{
lean_object* v_binderType_570_; lean_object* v_body_571_; 
v_binderType_570_ = lean_ctor_get(v_e_534_, 1);
v_body_571_ = lean_ctor_get(v_e_534_, 2);
lean_inc_ref(v_body_571_);
lean_inc_ref(v_binderType_570_);
v_t_545_ = v_binderType_570_;
v_b_546_ = v_body_571_;
v___y_547_ = v_a_535_;
v___y_548_ = v_a_536_;
v___y_549_ = v_a_537_;
v___y_550_ = v_a_538_;
v___y_551_ = v_a_539_;
v___y_552_ = v_a_540_;
v___y_553_ = v_a_541_;
v___y_554_ = v_a_542_;
goto v___jp_544_;
}
case 7:
{
lean_object* v_binderType_572_; lean_object* v_body_573_; 
v_binderType_572_ = lean_ctor_get(v_e_534_, 1);
v_body_573_ = lean_ctor_get(v_e_534_, 2);
lean_inc_ref(v_body_573_);
lean_inc_ref(v_binderType_572_);
v_t_545_ = v_binderType_572_;
v_b_546_ = v_body_573_;
v___y_547_ = v_a_535_;
v___y_548_ = v_a_536_;
v___y_549_ = v_a_537_;
v___y_550_ = v_a_538_;
v___y_551_ = v_a_539_;
v___y_552_ = v_a_540_;
v___y_553_ = v_a_541_;
v___y_554_ = v_a_542_;
goto v___jp_544_;
}
case 10:
{
lean_object* v_expr_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v_expr_574_ = lean_ctor_get(v_e_534_, 1);
lean_inc_ref(v_expr_574_);
v___x_575_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___boxed), 10, 1);
lean_closure_set(v___x_575_, 0, v_expr_574_);
v___x_576_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_534_, v___x_575_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, v_a_542_);
return v___x_576_;
}
case 11:
{
lean_object* v_struct_577_; lean_object* v___x_578_; lean_object* v___x_579_; 
v_struct_577_ = lean_ctor_get(v_e_534_, 2);
lean_inc_ref(v_struct_577_);
v___x_578_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___boxed), 10, 1);
lean_closure_set(v___x_578_, 0, v_struct_577_);
v___x_579_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_534_, v___x_578_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, v_a_542_);
return v___x_579_;
}
default: 
{
uint8_t v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
lean_dec_ref(v_e_534_);
v___x_580_ = 0;
v___x_581_ = lean_box(v___x_580_);
v___x_582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
return v___x_582_;
}
}
v___jp_544_:
{
lean_object* v___f_555_; lean_object* v___x_556_; 
v___f_555_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__0___boxed), 11, 2);
lean_closure_set(v___f_555_, 0, v_t_545_);
lean_closure_set(v___f_555_, 1, v_b_546_);
v___x_556_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached(v_e_534_, v___f_555_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
return v___x_556_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet___lam__0(lean_object* v_t_583_, lean_object* v_b_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_){
_start:
{
lean_object* v___x_594_; 
v___x_594_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_t_583_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_);
if (lean_ptr_tag(v___x_594_) == 0)
{
lean_object* v_a_595_; uint8_t v___x_596_; 
v_a_595_ = lean_ctor_get(v___x_594_, 0);
v___x_596_ = lean_unbox(v_a_595_);
if (v___x_596_ == 0)
{
lean_object* v___x_597_; 
lean_dec_ref_known(v___x_594_, 1);
v___x_597_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_b_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_);
return v___x_597_;
}
else
{
lean_dec_ref(v_b_584_);
return v___x_594_;
}
}
else
{
lean_dec_ref(v_b_584_);
return v___x_594_;
}
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0(void){
_start:
{
lean_object* v___x_598_; 
v___x_598_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1(lean_object* v_msg_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_){
_start:
{
lean_object* v___x_607_; lean_object* v___x_8854__overap_608_; lean_object* v___x_609_; 
v___x_607_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___closed__0);
v___x_8854__overap_608_ = lean_panic_fn_borrowed(v___x_607_, v_msg_599_);
lean_inc(v___y_605_);
lean_inc_ref(v___y_604_);
lean_inc(v___y_603_);
lean_inc_ref(v___y_602_);
lean_inc(v___y_601_);
lean_inc_ref(v___y_600_);
v___x_609_ = lean_apply_7(v___x_8854__overap_608_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, lean_box(0));
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1___boxed(lean_object* v_msg_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
lean_object* v_res_618_; 
v_res_618_ = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1(v_msg_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_);
lean_dec(v___y_616_);
lean_dec_ref(v___y_615_);
lean_dec(v___y_614_);
lean_dec_ref(v___y_613_);
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1(lean_object* v_f_619_, lean_object* v_a_620_, lean_object* v___y_621_, uint8_t v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
lean_object* v___y_626_; lean_object* v___y_627_; 
if (v___y_622_ == 0)
{
v___y_626_ = v___y_621_;
v___y_627_ = v___y_624_;
goto v___jp_625_;
}
else
{
lean_object* v___x_649_; 
v___x_649_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_f_619_, v___y_622_, v___y_623_, v___y_624_);
if (lean_ptr_tag(v___x_649_) == 0)
{
lean_object* v_a_650_; lean_object* v___x_651_; 
v_a_650_ = lean_ctor_get(v___x_649_, 1);
lean_inc(v_a_650_);
lean_dec_ref_known(v___x_649_, 2);
v___x_651_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_a_620_, v___y_622_, v___y_623_, v_a_650_);
if (lean_ptr_tag(v___x_651_) == 0)
{
lean_object* v_a_652_; 
v_a_652_ = lean_ctor_get(v___x_651_, 1);
lean_inc(v_a_652_);
lean_dec_ref_known(v___x_651_, 2);
v___y_626_ = v___y_621_;
v___y_627_ = v_a_652_;
goto v___jp_625_;
}
else
{
lean_object* v_a_653_; lean_object* v_a_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_661_; 
lean_dec_ref(v___y_621_);
lean_dec_ref(v_a_620_);
lean_dec_ref(v_f_619_);
v_a_653_ = lean_ctor_get(v___x_651_, 0);
v_a_654_ = lean_ctor_get(v___x_651_, 1);
v_isSharedCheck_661_ = !lean_is_exclusive(v___x_651_);
if (v_isSharedCheck_661_ == 0)
{
v___x_656_ = v___x_651_;
v_isShared_657_ = v_isSharedCheck_661_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_a_654_);
lean_inc(v_a_653_);
lean_dec(v___x_651_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_661_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v___x_659_; 
if (v_isShared_657_ == 0)
{
v___x_659_ = v___x_656_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_660_; 
v_reuseFailAlloc_660_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_660_, 0, v_a_653_);
lean_ctor_set(v_reuseFailAlloc_660_, 1, v_a_654_);
v___x_659_ = v_reuseFailAlloc_660_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
return v___x_659_;
}
}
}
}
else
{
lean_object* v_a_662_; lean_object* v_a_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_670_; 
lean_dec_ref(v___y_621_);
lean_dec_ref(v_a_620_);
lean_dec_ref(v_f_619_);
v_a_662_ = lean_ctor_get(v___x_649_, 0);
v_a_663_ = lean_ctor_get(v___x_649_, 1);
v_isSharedCheck_670_ = !lean_is_exclusive(v___x_649_);
if (v_isSharedCheck_670_ == 0)
{
v___x_665_ = v___x_649_;
v_isShared_666_ = v_isSharedCheck_670_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_a_663_);
lean_inc(v_a_662_);
lean_dec(v___x_649_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_670_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_668_; 
if (v_isShared_666_ == 0)
{
v___x_668_ = v___x_665_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_a_662_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_a_663_);
v___x_668_ = v_reuseFailAlloc_669_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
return v___x_668_;
}
}
}
}
v___jp_625_:
{
lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_628_ = l_Lean_Expr_app___override(v_f_619_, v_a_620_);
v___x_629_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_628_, v___y_627_);
if (lean_ptr_tag(v___x_629_) == 0)
{
lean_object* v_a_630_; lean_object* v_a_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_639_; 
v_a_630_ = lean_ctor_get(v___x_629_, 0);
v_a_631_ = lean_ctor_get(v___x_629_, 1);
v_isSharedCheck_639_ = !lean_is_exclusive(v___x_629_);
if (v_isSharedCheck_639_ == 0)
{
v___x_633_ = v___x_629_;
v_isShared_634_ = v_isSharedCheck_639_;
goto v_resetjp_632_;
}
else
{
lean_inc(v_a_631_);
lean_inc(v_a_630_);
lean_dec(v___x_629_);
v___x_633_ = lean_box(0);
v_isShared_634_ = v_isSharedCheck_639_;
goto v_resetjp_632_;
}
v_resetjp_632_:
{
lean_object* v___x_635_; lean_object* v___x_637_; 
v___x_635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_635_, 0, v_a_630_);
lean_ctor_set(v___x_635_, 1, v___y_626_);
if (v_isShared_634_ == 0)
{
lean_ctor_set(v___x_633_, 0, v___x_635_);
v___x_637_ = v___x_633_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_635_);
lean_ctor_set(v_reuseFailAlloc_638_, 1, v_a_631_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
else
{
lean_object* v_a_640_; lean_object* v_a_641_; lean_object* v___x_643_; uint8_t v_isShared_644_; uint8_t v_isSharedCheck_648_; 
lean_dec_ref(v___y_626_);
v_a_640_ = lean_ctor_get(v___x_629_, 0);
v_a_641_ = lean_ctor_get(v___x_629_, 1);
v_isSharedCheck_648_ = !lean_is_exclusive(v___x_629_);
if (v_isSharedCheck_648_ == 0)
{
v___x_643_ = v___x_629_;
v_isShared_644_ = v_isSharedCheck_648_;
goto v_resetjp_642_;
}
else
{
lean_inc(v_a_641_);
lean_inc(v_a_640_);
lean_dec(v___x_629_);
v___x_643_ = lean_box(0);
v_isShared_644_ = v_isSharedCheck_648_;
goto v_resetjp_642_;
}
v_resetjp_642_:
{
lean_object* v___x_646_; 
if (v_isShared_644_ == 0)
{
v___x_646_ = v___x_643_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_647_; 
v_reuseFailAlloc_647_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_647_, 0, v_a_640_);
lean_ctor_set(v_reuseFailAlloc_647_, 1, v_a_641_);
v___x_646_ = v_reuseFailAlloc_647_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
return v___x_646_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1___boxed(lean_object* v_f_671_, lean_object* v_a_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_){
_start:
{
uint8_t v___y_21269__boxed_677_; lean_object* v_res_678_; 
v___y_21269__boxed_677_ = lean_unbox(v___y_674_);
v_res_678_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1(v_f_671_, v_a_672_, v___y_673_, v___y_21269__boxed_677_, v___y_675_, v___y_676_);
lean_dec_ref(v___y_675_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(lean_object* v_a_679_, lean_object* v_x_680_){
_start:
{
if (!lean_is_scalar(v_x_680_))
{
lean_object* v_key_682_; lean_object* v_value_683_; lean_object* v_tail_684_; lean_object* v_fst_685_; lean_object* v_snd_686_; lean_object* v_fst_687_; lean_object* v_snd_688_; size_t v___x_689_; size_t v___x_690_; uint8_t v___x_691_; 
v_key_682_ = lean_ctor_get(v_x_680_, 0);
v_value_683_ = lean_ctor_get(v_x_680_, 1);
v_tail_684_ = lean_ctor_get(v_x_680_, 2);
v_fst_685_ = lean_ctor_get(v_key_682_, 0);
v_snd_686_ = lean_ctor_get(v_key_682_, 1);
v_fst_687_ = lean_ctor_get(v_a_679_, 0);
v_snd_688_ = lean_ctor_get(v_a_679_, 1);
v___x_689_ = lean_ptr_addr(v_fst_685_);
v___x_690_ = lean_ptr_addr(v_fst_687_);
v___x_691_ = lean_usize_dec_eq(v___x_689_, v___x_690_);
if (v___x_691_ == 0)
{
v_x_680_ = v_tail_684_;
goto _start;
}
else
{
uint8_t v___x_693_; 
v___x_693_ = lean_nat_dec_eq(v_snd_686_, v_snd_688_);
if (v___x_693_ == 0)
{
v_x_680_ = v_tail_684_;
goto _start;
}
else
{
lean_object* v___x_695_; 
lean_inc(v_value_683_);
v___x_695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_695_, 0, v_value_683_);
return v___x_695_;
}
}
}
else
{
lean_object* v___x_681_; 
v___x_681_ = lean_box(0);
return v___x_681_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg___boxed(lean_object* v_a_696_, lean_object* v_x_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_696_, v_x_697_);
lean_dec(v_x_697_);
lean_dec_ref(v_a_696_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg(lean_object* v_m_699_, lean_object* v_a_700_){
_start:
{
lean_object* v_buckets_701_; lean_object* v_fst_702_; lean_object* v_snd_703_; lean_object* v___x_704_; size_t v___x_705_; size_t v___x_706_; size_t v___x_707_; uint64_t v___x_708_; uint64_t v___x_709_; uint64_t v___x_710_; uint64_t v___x_711_; uint64_t v___x_712_; uint64_t v_fold_713_; uint64_t v___x_714_; uint64_t v___x_715_; uint64_t v___x_716_; size_t v___x_717_; size_t v___x_718_; size_t v___x_719_; size_t v___x_720_; size_t v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v_buckets_701_ = lean_ctor_get(v_m_699_, 1);
v_fst_702_ = lean_ctor_get(v_a_700_, 0);
v_snd_703_ = lean_ctor_get(v_a_700_, 1);
v___x_704_ = lean_array_get_size(v_buckets_701_);
v___x_705_ = lean_ptr_addr(v_fst_702_);
v___x_706_ = ((size_t)3ULL);
v___x_707_ = lean_usize_shift_right(v___x_705_, v___x_706_);
v___x_708_ = lean_usize_to_uint64(v___x_707_);
v___x_709_ = lean_uint64_of_nat(v_snd_703_);
v___x_710_ = lean_uint64_mix_hash(v___x_708_, v___x_709_);
v___x_711_ = 32ULL;
v___x_712_ = lean_uint64_shift_right(v___x_710_, v___x_711_);
v_fold_713_ = lean_uint64_xor(v___x_710_, v___x_712_);
v___x_714_ = 16ULL;
v___x_715_ = lean_uint64_shift_right(v_fold_713_, v___x_714_);
v___x_716_ = lean_uint64_xor(v_fold_713_, v___x_715_);
v___x_717_ = lean_uint64_to_usize(v___x_716_);
v___x_718_ = lean_usize_of_nat(v___x_704_);
v___x_719_ = ((size_t)1ULL);
v___x_720_ = lean_usize_sub(v___x_718_, v___x_719_);
v___x_721_ = lean_usize_land(v___x_717_, v___x_720_);
v___x_722_ = lean_array_uget_borrowed(v_buckets_701_, v___x_721_);
v___x_723_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_700_, v___x_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_m_724_, lean_object* v_a_725_){
_start:
{
lean_object* v_res_726_; 
v_res_726_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg(v_m_724_, v_a_725_);
lean_dec_ref(v_a_725_);
lean_dec_ref(v_m_724_);
return v_res_726_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7(lean_object* v_msg_734_, lean_object* v___y_735_, uint8_t v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
lean_object* v___f_739_; lean_object* v___f_740_; lean_object* v___f_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___f_751_; lean_object* v___f_752_; lean_object* v___f_753_; lean_object* v___f_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_20783__overap_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v___f_739_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__0));
v___f_740_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__1));
v___f_741_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__2));
v___x_742_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__3));
v___x_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_743_, 0, v___x_742_);
lean_ctor_set(v___x_743_, 1, v___f_739_);
v___x_744_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__4));
v___x_745_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__5));
v___x_746_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_746_, 0, v___x_743_);
lean_ctor_set(v___x_746_, 1, v___x_744_);
lean_ctor_set(v___x_746_, 2, v___f_740_);
lean_ctor_set(v___x_746_, 3, v___f_741_);
lean_ctor_set(v___x_746_, 4, v___x_745_);
v___x_747_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___closed__6));
v___x_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_748_, 0, v___x_746_);
lean_ctor_set(v___x_748_, 1, v___x_747_);
v___x_749_ = l_ReaderT_instMonad___redArg(v___x_748_);
v___x_750_ = l_ReaderT_instMonad___redArg(v___x_749_);
lean_inc_ref_n(v___x_750_, 6);
v___f_751_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_751_, 0, v___x_750_);
v___f_752_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_752_, 0, v___x_750_);
v___f_753_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_753_, 0, v___x_750_);
v___f_754_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_754_, 0, v___x_750_);
v___x_755_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_755_, 0, lean_box(0));
lean_closure_set(v___x_755_, 1, lean_box(0));
lean_closure_set(v___x_755_, 2, v___x_750_);
v___x_756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
lean_ctor_set(v___x_756_, 1, v___f_751_);
v___x_757_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_757_, 0, lean_box(0));
lean_closure_set(v___x_757_, 1, lean_box(0));
lean_closure_set(v___x_757_, 2, v___x_750_);
v___x_758_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_758_, 0, v___x_756_);
lean_ctor_set(v___x_758_, 1, v___x_757_);
lean_ctor_set(v___x_758_, 2, v___f_752_);
lean_ctor_set(v___x_758_, 3, v___f_753_);
lean_ctor_set(v___x_758_, 4, v___f_754_);
v___x_759_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_759_, 0, lean_box(0));
lean_closure_set(v___x_759_, 1, lean_box(0));
lean_closure_set(v___x_759_, 2, v___x_750_);
v___x_760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_760_, 0, v___x_758_);
lean_ctor_set(v___x_760_, 1, v___x_759_);
v___x_761_ = l_Lean_instInhabitedExpr;
v___x_762_ = l_instInhabitedOfMonad___redArg(v___x_760_, v___x_761_);
v___x_20783__overap_763_ = lean_panic_fn_borrowed(v___x_762_, v_msg_734_);
lean_dec(v___x_762_);
v___x_764_ = lean_box(v___y_736_);
lean_inc_ref(v___y_737_);
v___x_765_ = lean_apply_4(v___x_20783__overap_763_, v___y_735_, v___x_764_, v___y_737_, v___y_738_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7___boxed(lean_object* v_msg_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_){
_start:
{
uint8_t v___y_21466__boxed_771_; lean_object* v_res_772_; 
v___y_21466__boxed_771_ = lean_unbox(v___y_768_);
v_res_772_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7(v_msg_766_, v___y_767_, v___y_21466__boxed_771_, v___y_769_, v___y_770_);
lean_dec_ref(v___y_769_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__6(lean_object* v_structName_773_, lean_object* v_idx_774_, lean_object* v_struct_775_, lean_object* v___y_776_, uint8_t v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_){
_start:
{
lean_object* v___y_781_; lean_object* v___y_782_; 
if (v___y_777_ == 0)
{
v___y_781_ = v___y_776_;
v___y_782_ = v___y_779_;
goto v___jp_780_;
}
else
{
lean_object* v___x_804_; 
v___x_804_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_struct_775_, v___y_777_, v___y_778_, v___y_779_);
if (lean_ptr_tag(v___x_804_) == 0)
{
lean_object* v_a_805_; 
v_a_805_ = lean_ctor_get(v___x_804_, 1);
lean_inc(v_a_805_);
lean_dec_ref_known(v___x_804_, 2);
v___y_781_ = v___y_776_;
v___y_782_ = v_a_805_;
goto v___jp_780_;
}
else
{
lean_object* v_a_806_; lean_object* v_a_807_; lean_object* v___x_809_; uint8_t v_isShared_810_; uint8_t v_isSharedCheck_814_; 
lean_dec_ref(v___y_776_);
lean_dec_ref(v_struct_775_);
lean_dec(v_idx_774_);
lean_dec(v_structName_773_);
v_a_806_ = lean_ctor_get(v___x_804_, 0);
v_a_807_ = lean_ctor_get(v___x_804_, 1);
v_isSharedCheck_814_ = !lean_is_exclusive(v___x_804_);
if (v_isSharedCheck_814_ == 0)
{
v___x_809_ = v___x_804_;
v_isShared_810_ = v_isSharedCheck_814_;
goto v_resetjp_808_;
}
else
{
lean_inc(v_a_807_);
lean_inc(v_a_806_);
lean_dec(v___x_804_);
v___x_809_ = lean_box(0);
v_isShared_810_ = v_isSharedCheck_814_;
goto v_resetjp_808_;
}
v_resetjp_808_:
{
lean_object* v___x_812_; 
if (v_isShared_810_ == 0)
{
v___x_812_ = v___x_809_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v_a_806_);
lean_ctor_set(v_reuseFailAlloc_813_, 1, v_a_807_);
v___x_812_ = v_reuseFailAlloc_813_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
return v___x_812_;
}
}
}
}
v___jp_780_:
{
lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_783_ = l_Lean_Expr_proj___override(v_structName_773_, v_idx_774_, v_struct_775_);
v___x_784_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_783_, v___y_782_);
if (lean_ptr_tag(v___x_784_) == 0)
{
lean_object* v_a_785_; lean_object* v_a_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_794_; 
v_a_785_ = lean_ctor_get(v___x_784_, 0);
v_a_786_ = lean_ctor_get(v___x_784_, 1);
v_isSharedCheck_794_ = !lean_is_exclusive(v___x_784_);
if (v_isSharedCheck_794_ == 0)
{
v___x_788_ = v___x_784_;
v_isShared_789_ = v_isSharedCheck_794_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_a_786_);
lean_inc(v_a_785_);
lean_dec(v___x_784_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_794_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
lean_object* v___x_790_; lean_object* v___x_792_; 
v___x_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_790_, 0, v_a_785_);
lean_ctor_set(v___x_790_, 1, v___y_781_);
if (v_isShared_789_ == 0)
{
lean_ctor_set(v___x_788_, 0, v___x_790_);
v___x_792_ = v___x_788_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v___x_790_);
lean_ctor_set(v_reuseFailAlloc_793_, 1, v_a_786_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
else
{
lean_object* v_a_795_; lean_object* v_a_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_803_; 
lean_dec_ref(v___y_781_);
v_a_795_ = lean_ctor_get(v___x_784_, 0);
v_a_796_ = lean_ctor_get(v___x_784_, 1);
v_isSharedCheck_803_ = !lean_is_exclusive(v___x_784_);
if (v_isSharedCheck_803_ == 0)
{
v___x_798_ = v___x_784_;
v_isShared_799_ = v_isSharedCheck_803_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_a_796_);
lean_inc(v_a_795_);
lean_dec(v___x_784_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_803_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v___x_801_; 
if (v_isShared_799_ == 0)
{
v___x_801_ = v___x_798_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v_a_795_);
lean_ctor_set(v_reuseFailAlloc_802_, 1, v_a_796_);
v___x_801_ = v_reuseFailAlloc_802_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
return v___x_801_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__6___boxed(lean_object* v_structName_815_, lean_object* v_idx_816_, lean_object* v_struct_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_){
_start:
{
uint8_t v___y_21537__boxed_822_; lean_object* v_res_823_; 
v___y_21537__boxed_822_ = lean_unbox(v___y_819_);
v_res_823_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__6(v_structName_815_, v_idx_816_, v_struct_817_, v___y_818_, v___y_21537__boxed_822_, v___y_820_, v___y_821_);
lean_dec_ref(v___y_820_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4(lean_object* v_x_824_, lean_object* v_t_825_, lean_object* v_v_826_, lean_object* v_b_827_, uint8_t v_nondep_828_, lean_object* v___y_829_, uint8_t v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_){
_start:
{
lean_object* v___y_834_; lean_object* v___y_835_; 
if (v___y_830_ == 0)
{
v___y_834_ = v___y_829_;
v___y_835_ = v___y_832_;
goto v___jp_833_;
}
else
{
lean_object* v___x_857_; 
v___x_857_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_825_, v___y_830_, v___y_831_, v___y_832_);
if (lean_ptr_tag(v___x_857_) == 0)
{
lean_object* v_a_858_; lean_object* v___x_859_; 
v_a_858_ = lean_ctor_get(v___x_857_, 1);
lean_inc(v_a_858_);
lean_dec_ref_known(v___x_857_, 2);
v___x_859_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_v_826_, v___y_830_, v___y_831_, v_a_858_);
if (lean_ptr_tag(v___x_859_) == 0)
{
lean_object* v_a_860_; lean_object* v___x_861_; 
v_a_860_ = lean_ctor_get(v___x_859_, 1);
lean_inc(v_a_860_);
lean_dec_ref_known(v___x_859_, 2);
v___x_861_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_827_, v___y_830_, v___y_831_, v_a_860_);
if (lean_ptr_tag(v___x_861_) == 0)
{
lean_object* v_a_862_; 
v_a_862_ = lean_ctor_get(v___x_861_, 1);
lean_inc(v_a_862_);
lean_dec_ref_known(v___x_861_, 2);
v___y_834_ = v___y_829_;
v___y_835_ = v_a_862_;
goto v___jp_833_;
}
else
{
lean_object* v_a_863_; lean_object* v_a_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_871_; 
lean_dec_ref(v___y_829_);
lean_dec_ref(v_b_827_);
lean_dec_ref(v_v_826_);
lean_dec_ref(v_t_825_);
lean_dec(v_x_824_);
v_a_863_ = lean_ctor_get(v___x_861_, 0);
v_a_864_ = lean_ctor_get(v___x_861_, 1);
v_isSharedCheck_871_ = !lean_is_exclusive(v___x_861_);
if (v_isSharedCheck_871_ == 0)
{
v___x_866_ = v___x_861_;
v_isShared_867_ = v_isSharedCheck_871_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_a_864_);
lean_inc(v_a_863_);
lean_dec(v___x_861_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_871_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v___x_869_; 
if (v_isShared_867_ == 0)
{
v___x_869_ = v___x_866_;
goto v_reusejp_868_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v_a_863_);
lean_ctor_set(v_reuseFailAlloc_870_, 1, v_a_864_);
v___x_869_ = v_reuseFailAlloc_870_;
goto v_reusejp_868_;
}
v_reusejp_868_:
{
return v___x_869_;
}
}
}
}
else
{
lean_object* v_a_872_; lean_object* v_a_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_880_; 
lean_dec_ref(v___y_829_);
lean_dec_ref(v_b_827_);
lean_dec_ref(v_v_826_);
lean_dec_ref(v_t_825_);
lean_dec(v_x_824_);
v_a_872_ = lean_ctor_get(v___x_859_, 0);
v_a_873_ = lean_ctor_get(v___x_859_, 1);
v_isSharedCheck_880_ = !lean_is_exclusive(v___x_859_);
if (v_isSharedCheck_880_ == 0)
{
v___x_875_ = v___x_859_;
v_isShared_876_ = v_isSharedCheck_880_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_a_873_);
lean_inc(v_a_872_);
lean_dec(v___x_859_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_880_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
lean_object* v___x_878_; 
if (v_isShared_876_ == 0)
{
v___x_878_ = v___x_875_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_a_872_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v_a_873_);
v___x_878_ = v_reuseFailAlloc_879_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
return v___x_878_;
}
}
}
}
else
{
lean_object* v_a_881_; lean_object* v_a_882_; lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_889_; 
lean_dec_ref(v___y_829_);
lean_dec_ref(v_b_827_);
lean_dec_ref(v_v_826_);
lean_dec_ref(v_t_825_);
lean_dec(v_x_824_);
v_a_881_ = lean_ctor_get(v___x_857_, 0);
v_a_882_ = lean_ctor_get(v___x_857_, 1);
v_isSharedCheck_889_ = !lean_is_exclusive(v___x_857_);
if (v_isSharedCheck_889_ == 0)
{
v___x_884_ = v___x_857_;
v_isShared_885_ = v_isSharedCheck_889_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_a_882_);
lean_inc(v_a_881_);
lean_dec(v___x_857_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_889_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
lean_object* v___x_887_; 
if (v_isShared_885_ == 0)
{
v___x_887_ = v___x_884_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v_a_881_);
lean_ctor_set(v_reuseFailAlloc_888_, 1, v_a_882_);
v___x_887_ = v_reuseFailAlloc_888_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
return v___x_887_;
}
}
}
}
v___jp_833_:
{
lean_object* v___x_836_; lean_object* v___x_837_; 
v___x_836_ = l_Lean_Expr_letE___override(v_x_824_, v_t_825_, v_v_826_, v_b_827_, v_nondep_828_);
v___x_837_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_836_, v___y_835_);
if (lean_ptr_tag(v___x_837_) == 0)
{
lean_object* v_a_838_; lean_object* v_a_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_847_; 
v_a_838_ = lean_ctor_get(v___x_837_, 0);
v_a_839_ = lean_ctor_get(v___x_837_, 1);
v_isSharedCheck_847_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_847_ == 0)
{
v___x_841_ = v___x_837_;
v_isShared_842_ = v_isSharedCheck_847_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_a_839_);
lean_inc(v_a_838_);
lean_dec(v___x_837_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_847_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v___x_843_; lean_object* v___x_845_; 
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v_a_838_);
lean_ctor_set(v___x_843_, 1, v___y_834_);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 0, v___x_843_);
v___x_845_ = v___x_841_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v___x_843_);
lean_ctor_set(v_reuseFailAlloc_846_, 1, v_a_839_);
v___x_845_ = v_reuseFailAlloc_846_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
return v___x_845_;
}
}
}
else
{
lean_object* v_a_848_; lean_object* v_a_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_856_; 
lean_dec_ref(v___y_834_);
v_a_848_ = lean_ctor_get(v___x_837_, 0);
v_a_849_ = lean_ctor_get(v___x_837_, 1);
v_isSharedCheck_856_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_856_ == 0)
{
v___x_851_ = v___x_837_;
v_isShared_852_ = v_isSharedCheck_856_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_a_849_);
lean_inc(v_a_848_);
lean_dec(v___x_837_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_856_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v___x_854_; 
if (v_isShared_852_ == 0)
{
v___x_854_ = v___x_851_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v_a_848_);
lean_ctor_set(v_reuseFailAlloc_855_, 1, v_a_849_);
v___x_854_ = v_reuseFailAlloc_855_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
return v___x_854_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4___boxed(lean_object* v_x_890_, lean_object* v_t_891_, lean_object* v_v_892_, lean_object* v_b_893_, lean_object* v_nondep_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_){
_start:
{
uint8_t v_nondep_boxed_899_; uint8_t v___y_21620__boxed_900_; lean_object* v_res_901_; 
v_nondep_boxed_899_ = lean_unbox(v_nondep_894_);
v___y_21620__boxed_900_ = lean_unbox(v___y_896_);
v_res_901_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4(v_x_890_, v_t_891_, v_v_892_, v_b_893_, v_nondep_boxed_899_, v___y_895_, v___y_21620__boxed_900_, v___y_897_, v___y_898_);
lean_dec_ref(v___y_897_);
return v_res_901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2(lean_object* v_x_902_, uint8_t v_bi_903_, lean_object* v_t_904_, lean_object* v_b_905_, lean_object* v___y_906_, uint8_t v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_){
_start:
{
lean_object* v___y_911_; lean_object* v___y_912_; 
if (v___y_907_ == 0)
{
v___y_911_ = v___y_906_;
v___y_912_ = v___y_909_;
goto v___jp_910_;
}
else
{
lean_object* v___x_934_; 
v___x_934_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_904_, v___y_907_, v___y_908_, v___y_909_);
if (lean_ptr_tag(v___x_934_) == 0)
{
lean_object* v_a_935_; lean_object* v___x_936_; 
v_a_935_ = lean_ctor_get(v___x_934_, 1);
lean_inc(v_a_935_);
lean_dec_ref_known(v___x_934_, 2);
v___x_936_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_905_, v___y_907_, v___y_908_, v_a_935_);
if (lean_ptr_tag(v___x_936_) == 0)
{
lean_object* v_a_937_; 
v_a_937_ = lean_ctor_get(v___x_936_, 1);
lean_inc(v_a_937_);
lean_dec_ref_known(v___x_936_, 2);
v___y_911_ = v___y_906_;
v___y_912_ = v_a_937_;
goto v___jp_910_;
}
else
{
lean_object* v_a_938_; lean_object* v_a_939_; lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_946_; 
lean_dec_ref(v___y_906_);
lean_dec_ref(v_b_905_);
lean_dec_ref(v_t_904_);
lean_dec(v_x_902_);
v_a_938_ = lean_ctor_get(v___x_936_, 0);
v_a_939_ = lean_ctor_get(v___x_936_, 1);
v_isSharedCheck_946_ = !lean_is_exclusive(v___x_936_);
if (v_isSharedCheck_946_ == 0)
{
v___x_941_ = v___x_936_;
v_isShared_942_ = v_isSharedCheck_946_;
goto v_resetjp_940_;
}
else
{
lean_inc(v_a_939_);
lean_inc(v_a_938_);
lean_dec(v___x_936_);
v___x_941_ = lean_box(0);
v_isShared_942_ = v_isSharedCheck_946_;
goto v_resetjp_940_;
}
v_resetjp_940_:
{
lean_object* v___x_944_; 
if (v_isShared_942_ == 0)
{
v___x_944_ = v___x_941_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v_a_938_);
lean_ctor_set(v_reuseFailAlloc_945_, 1, v_a_939_);
v___x_944_ = v_reuseFailAlloc_945_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
return v___x_944_;
}
}
}
}
else
{
lean_object* v_a_947_; lean_object* v_a_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_955_; 
lean_dec_ref(v___y_906_);
lean_dec_ref(v_b_905_);
lean_dec_ref(v_t_904_);
lean_dec(v_x_902_);
v_a_947_ = lean_ctor_get(v___x_934_, 0);
v_a_948_ = lean_ctor_get(v___x_934_, 1);
v_isSharedCheck_955_ = !lean_is_exclusive(v___x_934_);
if (v_isSharedCheck_955_ == 0)
{
v___x_950_ = v___x_934_;
v_isShared_951_ = v_isSharedCheck_955_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_a_948_);
lean_inc(v_a_947_);
lean_dec(v___x_934_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_955_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v___x_953_; 
if (v_isShared_951_ == 0)
{
v___x_953_ = v___x_950_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v_a_947_);
lean_ctor_set(v_reuseFailAlloc_954_, 1, v_a_948_);
v___x_953_ = v_reuseFailAlloc_954_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
return v___x_953_;
}
}
}
}
v___jp_910_:
{
lean_object* v___x_913_; lean_object* v___x_914_; 
v___x_913_ = l_Lean_Expr_lam___override(v_x_902_, v_t_904_, v_b_905_, v_bi_903_);
v___x_914_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_913_, v___y_912_);
if (lean_ptr_tag(v___x_914_) == 0)
{
lean_object* v_a_915_; lean_object* v_a_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_924_; 
v_a_915_ = lean_ctor_get(v___x_914_, 0);
v_a_916_ = lean_ctor_get(v___x_914_, 1);
v_isSharedCheck_924_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_924_ == 0)
{
v___x_918_ = v___x_914_;
v_isShared_919_ = v_isSharedCheck_924_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_a_916_);
lean_inc(v_a_915_);
lean_dec(v___x_914_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_924_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_920_; lean_object* v___x_922_; 
v___x_920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_920_, 0, v_a_915_);
lean_ctor_set(v___x_920_, 1, v___y_911_);
if (v_isShared_919_ == 0)
{
lean_ctor_set(v___x_918_, 0, v___x_920_);
v___x_922_ = v___x_918_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_923_; 
v_reuseFailAlloc_923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_923_, 0, v___x_920_);
lean_ctor_set(v_reuseFailAlloc_923_, 1, v_a_916_);
v___x_922_ = v_reuseFailAlloc_923_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
return v___x_922_;
}
}
}
else
{
lean_object* v_a_925_; lean_object* v_a_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_933_; 
lean_dec_ref(v___y_911_);
v_a_925_ = lean_ctor_get(v___x_914_, 0);
v_a_926_ = lean_ctor_get(v___x_914_, 1);
v_isSharedCheck_933_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_933_ == 0)
{
v___x_928_ = v___x_914_;
v_isShared_929_ = v_isSharedCheck_933_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_a_926_);
lean_inc(v_a_925_);
lean_dec(v___x_914_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_933_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_931_; 
if (v_isShared_929_ == 0)
{
v___x_931_ = v___x_928_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v_a_925_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v_a_926_);
v___x_931_ = v_reuseFailAlloc_932_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
return v___x_931_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2___boxed(lean_object* v_x_956_, lean_object* v_bi_957_, lean_object* v_t_958_, lean_object* v_b_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_){
_start:
{
uint8_t v_bi_boxed_964_; uint8_t v___y_21749__boxed_965_; lean_object* v_res_966_; 
v_bi_boxed_964_ = lean_unbox(v_bi_957_);
v___y_21749__boxed_965_ = lean_unbox(v___y_961_);
v_res_966_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2(v_x_956_, v_bi_boxed_964_, v_t_958_, v_b_959_, v___y_960_, v___y_21749__boxed_965_, v___y_962_, v___y_963_);
lean_dec_ref(v___y_962_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__5(lean_object* v_d_967_, lean_object* v_e_968_, lean_object* v___y_969_, uint8_t v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_){
_start:
{
lean_object* v___y_974_; lean_object* v___y_975_; 
if (v___y_970_ == 0)
{
v___y_974_ = v___y_969_;
v___y_975_ = v___y_972_;
goto v___jp_973_;
}
else
{
lean_object* v___x_997_; 
v___x_997_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_e_968_, v___y_970_, v___y_971_, v___y_972_);
if (lean_ptr_tag(v___x_997_) == 0)
{
lean_object* v_a_998_; 
v_a_998_ = lean_ctor_get(v___x_997_, 1);
lean_inc(v_a_998_);
lean_dec_ref_known(v___x_997_, 2);
v___y_974_ = v___y_969_;
v___y_975_ = v_a_998_;
goto v___jp_973_;
}
else
{
lean_object* v_a_999_; lean_object* v_a_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1007_; 
lean_dec_ref(v___y_969_);
lean_dec_ref(v_e_968_);
lean_dec(v_d_967_);
v_a_999_ = lean_ctor_get(v___x_997_, 0);
v_a_1000_ = lean_ctor_get(v___x_997_, 1);
v_isSharedCheck_1007_ = !lean_is_exclusive(v___x_997_);
if (v_isSharedCheck_1007_ == 0)
{
v___x_1002_ = v___x_997_;
v_isShared_1003_ = v_isSharedCheck_1007_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_a_1000_);
lean_inc(v_a_999_);
lean_dec(v___x_997_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1007_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1005_; 
if (v_isShared_1003_ == 0)
{
v___x_1005_ = v___x_1002_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v_a_999_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_a_1000_);
v___x_1005_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
return v___x_1005_;
}
}
}
}
v___jp_973_:
{
lean_object* v___x_976_; lean_object* v___x_977_; 
v___x_976_ = l_Lean_Expr_mdata___override(v_d_967_, v_e_968_);
v___x_977_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_976_, v___y_975_);
if (lean_ptr_tag(v___x_977_) == 0)
{
lean_object* v_a_978_; lean_object* v_a_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_987_; 
v_a_978_ = lean_ctor_get(v___x_977_, 0);
v_a_979_ = lean_ctor_get(v___x_977_, 1);
v_isSharedCheck_987_ = !lean_is_exclusive(v___x_977_);
if (v_isSharedCheck_987_ == 0)
{
v___x_981_ = v___x_977_;
v_isShared_982_ = v_isSharedCheck_987_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_a_979_);
lean_inc(v_a_978_);
lean_dec(v___x_977_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_987_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_983_; lean_object* v___x_985_; 
v___x_983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_983_, 0, v_a_978_);
lean_ctor_set(v___x_983_, 1, v___y_974_);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 0, v___x_983_);
v___x_985_ = v___x_981_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v___x_983_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v_a_979_);
v___x_985_ = v_reuseFailAlloc_986_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
return v___x_985_;
}
}
}
else
{
lean_object* v_a_988_; lean_object* v_a_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_996_; 
lean_dec_ref(v___y_974_);
v_a_988_ = lean_ctor_get(v___x_977_, 0);
v_a_989_ = lean_ctor_get(v___x_977_, 1);
v_isSharedCheck_996_ = !lean_is_exclusive(v___x_977_);
if (v_isSharedCheck_996_ == 0)
{
v___x_991_ = v___x_977_;
v_isShared_992_ = v_isSharedCheck_996_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_a_989_);
lean_inc(v_a_988_);
lean_dec(v___x_977_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_996_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_994_; 
if (v_isShared_992_ == 0)
{
v___x_994_ = v___x_991_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v_a_988_);
lean_ctor_set(v_reuseFailAlloc_995_, 1, v_a_989_);
v___x_994_ = v_reuseFailAlloc_995_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
return v___x_994_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__5___boxed(lean_object* v_d_1008_, lean_object* v_e_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_){
_start:
{
uint8_t v___y_21855__boxed_1014_; lean_object* v_res_1015_; 
v___y_21855__boxed_1014_ = lean_unbox(v___y_1011_);
v_res_1015_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__5(v_d_1008_, v_e_1009_, v___y_1010_, v___y_21855__boxed_1014_, v___y_1012_, v___y_1013_);
lean_dec_ref(v___y_1012_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3(lean_object* v_x_1016_, uint8_t v_bi_1017_, lean_object* v_t_1018_, lean_object* v_b_1019_, lean_object* v___y_1020_, uint8_t v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_){
_start:
{
lean_object* v___y_1025_; lean_object* v___y_1026_; 
if (v___y_1021_ == 0)
{
v___y_1025_ = v___y_1020_;
v___y_1026_ = v___y_1023_;
goto v___jp_1024_;
}
else
{
lean_object* v___x_1048_; 
v___x_1048_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_1018_, v___y_1021_, v___y_1022_, v___y_1023_);
if (lean_ptr_tag(v___x_1048_) == 0)
{
lean_object* v_a_1049_; lean_object* v___x_1050_; 
v_a_1049_ = lean_ctor_get(v___x_1048_, 1);
lean_inc(v_a_1049_);
lean_dec_ref_known(v___x_1048_, 2);
v___x_1050_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_1019_, v___y_1021_, v___y_1022_, v_a_1049_);
if (lean_ptr_tag(v___x_1050_) == 0)
{
lean_object* v_a_1051_; 
v_a_1051_ = lean_ctor_get(v___x_1050_, 1);
lean_inc(v_a_1051_);
lean_dec_ref_known(v___x_1050_, 2);
v___y_1025_ = v___y_1020_;
v___y_1026_ = v_a_1051_;
goto v___jp_1024_;
}
else
{
lean_object* v_a_1052_; lean_object* v_a_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1060_; 
lean_dec_ref(v___y_1020_);
lean_dec_ref(v_b_1019_);
lean_dec_ref(v_t_1018_);
lean_dec(v_x_1016_);
v_a_1052_ = lean_ctor_get(v___x_1050_, 0);
v_a_1053_ = lean_ctor_get(v___x_1050_, 1);
v_isSharedCheck_1060_ = !lean_is_exclusive(v___x_1050_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1055_ = v___x_1050_;
v_isShared_1056_ = v_isSharedCheck_1060_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_a_1053_);
lean_inc(v_a_1052_);
lean_dec(v___x_1050_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1060_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
lean_object* v___x_1058_; 
if (v_isShared_1056_ == 0)
{
v___x_1058_ = v___x_1055_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v_a_1052_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v_a_1053_);
v___x_1058_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
return v___x_1058_;
}
}
}
}
else
{
lean_object* v_a_1061_; lean_object* v_a_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1069_; 
lean_dec_ref(v___y_1020_);
lean_dec_ref(v_b_1019_);
lean_dec_ref(v_t_1018_);
lean_dec(v_x_1016_);
v_a_1061_ = lean_ctor_get(v___x_1048_, 0);
v_a_1062_ = lean_ctor_get(v___x_1048_, 1);
v_isSharedCheck_1069_ = !lean_is_exclusive(v___x_1048_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1064_ = v___x_1048_;
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_a_1062_);
lean_inc(v_a_1061_);
lean_dec(v___x_1048_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1067_; 
if (v_isShared_1065_ == 0)
{
v___x_1067_ = v___x_1064_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_a_1061_);
lean_ctor_set(v_reuseFailAlloc_1068_, 1, v_a_1062_);
v___x_1067_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
return v___x_1067_;
}
}
}
}
v___jp_1024_:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1027_ = l_Lean_Expr_forallE___override(v_x_1016_, v_t_1018_, v_b_1019_, v_bi_1017_);
v___x_1028_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1027_, v___y_1026_);
if (lean_ptr_tag(v___x_1028_) == 0)
{
lean_object* v_a_1029_; lean_object* v_a_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1038_; 
v_a_1029_ = lean_ctor_get(v___x_1028_, 0);
v_a_1030_ = lean_ctor_get(v___x_1028_, 1);
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_1028_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1032_ = v___x_1028_;
v_isShared_1033_ = v_isSharedCheck_1038_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_a_1030_);
lean_inc(v_a_1029_);
lean_dec(v___x_1028_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1038_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v___x_1034_; lean_object* v___x_1036_; 
v___x_1034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1034_, 0, v_a_1029_);
lean_ctor_set(v___x_1034_, 1, v___y_1025_);
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 0, v___x_1034_);
v___x_1036_ = v___x_1032_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v___x_1034_);
lean_ctor_set(v_reuseFailAlloc_1037_, 1, v_a_1030_);
v___x_1036_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
return v___x_1036_;
}
}
}
else
{
lean_object* v_a_1039_; lean_object* v_a_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1047_; 
lean_dec_ref(v___y_1025_);
v_a_1039_ = lean_ctor_get(v___x_1028_, 0);
v_a_1040_ = lean_ctor_get(v___x_1028_, 1);
v_isSharedCheck_1047_ = !lean_is_exclusive(v___x_1028_);
if (v_isSharedCheck_1047_ == 0)
{
v___x_1042_ = v___x_1028_;
v_isShared_1043_ = v_isSharedCheck_1047_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_a_1040_);
lean_inc(v_a_1039_);
lean_dec(v___x_1028_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1047_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1045_; 
if (v_isShared_1043_ == 0)
{
v___x_1045_ = v___x_1042_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v_a_1039_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v_a_1040_);
v___x_1045_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
return v___x_1045_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3___boxed(lean_object* v_x_1070_, lean_object* v_bi_1071_, lean_object* v_t_1072_, lean_object* v_b_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_){
_start:
{
uint8_t v_bi_boxed_1078_; uint8_t v___y_21938__boxed_1079_; lean_object* v_res_1080_; 
v_bi_boxed_1078_ = lean_unbox(v_bi_1071_);
v___y_21938__boxed_1079_ = lean_unbox(v___y_1075_);
v_res_1080_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3(v_x_1070_, v_bi_boxed_1078_, v_t_1072_, v_b_1073_, v___y_1074_, v___y_21938__boxed_1079_, v___y_1076_, v___y_1077_);
lean_dec_ref(v___y_1076_);
return v_res_1080_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1084_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_1085_ = lean_unsigned_to_nat(67u);
v___x_1086_ = lean_unsigned_to_nat(35u);
v___x_1087_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__1));
v___x_1088_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__0));
v___x_1089_ = l_mkPanicMessageWithDecl(v___x_1088_, v___x_1087_, v___x_1086_, v___x_1085_, v___x_1084_);
return v___x_1089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0(lean_object* v___x_1090_, lean_object* v___x_1091_, lean_object* v_e_1092_, lean_object* v_offset_1093_, lean_object* v_a_1094_, uint8_t v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_){
_start:
{
switch(lean_ptr_tag(v_e_1092_))
{
case 5:
{
lean_object* v_fn_1098_; lean_object* v_arg_1099_; lean_object* v___x_1100_; 
v_fn_1098_ = lean_ctor_get(v_e_1092_, 0);
v_arg_1099_ = lean_ctor_get(v_e_1092_, 1);
lean_inc(v_offset_1093_);
lean_inc_ref(v_fn_1098_);
v___x_1100_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1090_, v___x_1091_, v_fn_1098_, v_offset_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_);
if (lean_ptr_tag(v___x_1100_) == 0)
{
lean_object* v_a_1101_; lean_object* v_a_1102_; lean_object* v_fst_1103_; lean_object* v_snd_1104_; lean_object* v___x_1105_; 
v_a_1101_ = lean_ctor_get(v___x_1100_, 0);
lean_inc(v_a_1101_);
v_a_1102_ = lean_ctor_get(v___x_1100_, 1);
lean_inc(v_a_1102_);
lean_dec_ref_known(v___x_1100_, 2);
v_fst_1103_ = lean_ctor_get(v_a_1101_, 0);
lean_inc(v_fst_1103_);
v_snd_1104_ = lean_ctor_get(v_a_1101_, 1);
lean_inc(v_snd_1104_);
lean_dec(v_a_1101_);
lean_inc_ref(v_arg_1099_);
v___x_1105_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1090_, v___x_1091_, v_arg_1099_, v_offset_1093_, v_snd_1104_, v_a_1095_, v_a_1096_, v_a_1102_);
if (lean_ptr_tag(v___x_1105_) == 0)
{
lean_object* v_a_1106_; lean_object* v_a_1107_; lean_object* v___x_1109_; uint8_t v_isShared_1110_; uint8_t v_isSharedCheck_1131_; 
v_a_1106_ = lean_ctor_get(v___x_1105_, 0);
v_a_1107_ = lean_ctor_get(v___x_1105_, 1);
v_isSharedCheck_1131_ = !lean_is_exclusive(v___x_1105_);
if (v_isSharedCheck_1131_ == 0)
{
v___x_1109_ = v___x_1105_;
v_isShared_1110_ = v_isSharedCheck_1131_;
goto v_resetjp_1108_;
}
else
{
lean_inc(v_a_1107_);
lean_inc(v_a_1106_);
lean_dec(v___x_1105_);
v___x_1109_ = lean_box(0);
v_isShared_1110_ = v_isSharedCheck_1131_;
goto v_resetjp_1108_;
}
v_resetjp_1108_:
{
lean_object* v_fst_1111_; lean_object* v_snd_1112_; lean_object* v___x_1114_; uint8_t v_isShared_1115_; uint8_t v_isSharedCheck_1130_; 
v_fst_1111_ = lean_ctor_get(v_a_1106_, 0);
v_snd_1112_ = lean_ctor_get(v_a_1106_, 1);
v_isSharedCheck_1130_ = !lean_is_exclusive(v_a_1106_);
if (v_isSharedCheck_1130_ == 0)
{
v___x_1114_ = v_a_1106_;
v_isShared_1115_ = v_isSharedCheck_1130_;
goto v_resetjp_1113_;
}
else
{
lean_inc(v_snd_1112_);
lean_inc(v_fst_1111_);
lean_dec(v_a_1106_);
v___x_1114_ = lean_box(0);
v_isShared_1115_ = v_isSharedCheck_1130_;
goto v_resetjp_1113_;
}
v_resetjp_1113_:
{
size_t v___x_1116_; size_t v___x_1117_; uint8_t v___x_1118_; 
v___x_1116_ = lean_ptr_addr(v_fn_1098_);
v___x_1117_ = lean_ptr_addr(v_fst_1103_);
v___x_1118_ = lean_usize_dec_eq(v___x_1116_, v___x_1117_);
if (v___x_1118_ == 0)
{
lean_object* v___x_1119_; 
lean_del_object(v___x_1114_);
lean_del_object(v___x_1109_);
lean_dec_ref_known(v_e_1092_, 2);
v___x_1119_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1(v_fst_1103_, v_fst_1111_, v_snd_1112_, v_a_1095_, v_a_1096_, v_a_1107_);
return v___x_1119_;
}
else
{
size_t v___x_1120_; size_t v___x_1121_; uint8_t v___x_1122_; 
v___x_1120_ = lean_ptr_addr(v_arg_1099_);
v___x_1121_ = lean_ptr_addr(v_fst_1111_);
v___x_1122_ = lean_usize_dec_eq(v___x_1120_, v___x_1121_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; 
lean_del_object(v___x_1114_);
lean_del_object(v___x_1109_);
lean_dec_ref_known(v_e_1092_, 2);
v___x_1123_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__1(v_fst_1103_, v_fst_1111_, v_snd_1112_, v_a_1095_, v_a_1096_, v_a_1107_);
return v___x_1123_;
}
else
{
lean_object* v___x_1125_; 
lean_dec(v_fst_1111_);
lean_dec(v_fst_1103_);
if (v_isShared_1115_ == 0)
{
lean_ctor_set(v___x_1114_, 0, v_e_1092_);
v___x_1125_ = v___x_1114_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v_e_1092_);
lean_ctor_set(v_reuseFailAlloc_1129_, 1, v_snd_1112_);
v___x_1125_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
lean_object* v___x_1127_; 
if (v_isShared_1110_ == 0)
{
lean_ctor_set(v___x_1109_, 0, v___x_1125_);
v___x_1127_ = v___x_1109_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1128_; 
v_reuseFailAlloc_1128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1128_, 0, v___x_1125_);
lean_ctor_set(v_reuseFailAlloc_1128_, 1, v_a_1107_);
v___x_1127_ = v_reuseFailAlloc_1128_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
return v___x_1127_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1103_);
lean_dec_ref_known(v_e_1092_, 2);
return v___x_1105_;
}
}
else
{
lean_dec_ref_known(v_e_1092_, 2);
lean_dec(v_offset_1093_);
return v___x_1100_;
}
}
case 6:
{
lean_object* v_binderName_1132_; lean_object* v_binderType_1133_; lean_object* v_body_1134_; uint8_t v_binderInfo_1135_; lean_object* v___x_1136_; 
v_binderName_1132_ = lean_ctor_get(v_e_1092_, 0);
v_binderType_1133_ = lean_ctor_get(v_e_1092_, 1);
v_body_1134_ = lean_ctor_get(v_e_1092_, 2);
v_binderInfo_1135_ = lean_ctor_get_uint8(v_e_1092_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1093_);
lean_inc_ref(v_binderType_1133_);
v___x_1136_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1090_, v___x_1091_, v_binderType_1133_, v_offset_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_);
if (lean_ptr_tag(v___x_1136_) == 0)
{
lean_object* v_a_1137_; lean_object* v_a_1138_; lean_object* v_fst_1139_; lean_object* v_snd_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; 
v_a_1137_ = lean_ctor_get(v___x_1136_, 0);
lean_inc(v_a_1137_);
v_a_1138_ = lean_ctor_get(v___x_1136_, 1);
lean_inc(v_a_1138_);
lean_dec_ref_known(v___x_1136_, 2);
v_fst_1139_ = lean_ctor_get(v_a_1137_, 0);
lean_inc(v_fst_1139_);
v_snd_1140_ = lean_ctor_get(v_a_1137_, 1);
lean_inc(v_snd_1140_);
lean_dec(v_a_1137_);
v___x_1141_ = lean_unsigned_to_nat(1u);
v___x_1142_ = lean_nat_add(v_offset_1093_, v___x_1141_);
lean_dec(v_offset_1093_);
lean_inc_ref(v_body_1134_);
v___x_1143_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1090_, v___x_1091_, v_body_1134_, v___x_1142_, v_snd_1140_, v_a_1095_, v_a_1096_, v_a_1138_);
if (lean_ptr_tag(v___x_1143_) == 0)
{
lean_object* v_a_1144_; lean_object* v_a_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1169_; 
v_a_1144_ = lean_ctor_get(v___x_1143_, 0);
v_a_1145_ = lean_ctor_get(v___x_1143_, 1);
v_isSharedCheck_1169_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1169_ == 0)
{
v___x_1147_ = v___x_1143_;
v_isShared_1148_ = v_isSharedCheck_1169_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_a_1145_);
lean_inc(v_a_1144_);
lean_dec(v___x_1143_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1169_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v_fst_1149_; lean_object* v_snd_1150_; lean_object* v___x_1152_; uint8_t v_isShared_1153_; uint8_t v_isSharedCheck_1168_; 
v_fst_1149_ = lean_ctor_get(v_a_1144_, 0);
v_snd_1150_ = lean_ctor_get(v_a_1144_, 1);
v_isSharedCheck_1168_ = !lean_is_exclusive(v_a_1144_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1152_ = v_a_1144_;
v_isShared_1153_ = v_isSharedCheck_1168_;
goto v_resetjp_1151_;
}
else
{
lean_inc(v_snd_1150_);
lean_inc(v_fst_1149_);
lean_dec(v_a_1144_);
v___x_1152_ = lean_box(0);
v_isShared_1153_ = v_isSharedCheck_1168_;
goto v_resetjp_1151_;
}
v_resetjp_1151_:
{
size_t v___x_1154_; size_t v___x_1155_; uint8_t v___x_1156_; 
v___x_1154_ = lean_ptr_addr(v_binderType_1133_);
v___x_1155_ = lean_ptr_addr(v_fst_1139_);
v___x_1156_ = lean_usize_dec_eq(v___x_1154_, v___x_1155_);
if (v___x_1156_ == 0)
{
lean_object* v___x_1157_; 
lean_inc(v_binderName_1132_);
lean_del_object(v___x_1152_);
lean_del_object(v___x_1147_);
lean_dec_ref_known(v_e_1092_, 3);
v___x_1157_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2(v_binderName_1132_, v_binderInfo_1135_, v_fst_1139_, v_fst_1149_, v_snd_1150_, v_a_1095_, v_a_1096_, v_a_1145_);
return v___x_1157_;
}
else
{
size_t v___x_1158_; size_t v___x_1159_; uint8_t v___x_1160_; 
v___x_1158_ = lean_ptr_addr(v_body_1134_);
v___x_1159_ = lean_ptr_addr(v_fst_1149_);
v___x_1160_ = lean_usize_dec_eq(v___x_1158_, v___x_1159_);
if (v___x_1160_ == 0)
{
lean_object* v___x_1161_; 
lean_inc(v_binderName_1132_);
lean_del_object(v___x_1152_);
lean_del_object(v___x_1147_);
lean_dec_ref_known(v_e_1092_, 3);
v___x_1161_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__2(v_binderName_1132_, v_binderInfo_1135_, v_fst_1139_, v_fst_1149_, v_snd_1150_, v_a_1095_, v_a_1096_, v_a_1145_);
return v___x_1161_;
}
else
{
lean_object* v___x_1163_; 
lean_dec(v_fst_1149_);
lean_dec(v_fst_1139_);
if (v_isShared_1153_ == 0)
{
lean_ctor_set(v___x_1152_, 0, v_e_1092_);
v___x_1163_ = v___x_1152_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_e_1092_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v_snd_1150_);
v___x_1163_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
lean_object* v___x_1165_; 
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 0, v___x_1163_);
v___x_1165_ = v___x_1147_;
goto v_reusejp_1164_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v___x_1163_);
lean_ctor_set(v_reuseFailAlloc_1166_, 1, v_a_1145_);
v___x_1165_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1164_;
}
v_reusejp_1164_:
{
return v___x_1165_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1139_);
lean_dec_ref_known(v_e_1092_, 3);
return v___x_1143_;
}
}
else
{
lean_dec_ref_known(v_e_1092_, 3);
lean_dec(v_offset_1093_);
return v___x_1136_;
}
}
case 7:
{
lean_object* v_binderName_1170_; lean_object* v_binderType_1171_; lean_object* v_body_1172_; uint8_t v_binderInfo_1173_; lean_object* v___x_1174_; 
v_binderName_1170_ = lean_ctor_get(v_e_1092_, 0);
v_binderType_1171_ = lean_ctor_get(v_e_1092_, 1);
v_body_1172_ = lean_ctor_get(v_e_1092_, 2);
v_binderInfo_1173_ = lean_ctor_get_uint8(v_e_1092_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1093_);
lean_inc_ref(v_binderType_1171_);
v___x_1174_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1090_, v___x_1091_, v_binderType_1171_, v_offset_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_);
if (lean_ptr_tag(v___x_1174_) == 0)
{
lean_object* v_a_1175_; lean_object* v_a_1176_; lean_object* v_fst_1177_; lean_object* v_snd_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; 
v_a_1175_ = lean_ctor_get(v___x_1174_, 0);
lean_inc(v_a_1175_);
v_a_1176_ = lean_ctor_get(v___x_1174_, 1);
lean_inc(v_a_1176_);
lean_dec_ref_known(v___x_1174_, 2);
v_fst_1177_ = lean_ctor_get(v_a_1175_, 0);
lean_inc(v_fst_1177_);
v_snd_1178_ = lean_ctor_get(v_a_1175_, 1);
lean_inc(v_snd_1178_);
lean_dec(v_a_1175_);
v___x_1179_ = lean_unsigned_to_nat(1u);
v___x_1180_ = lean_nat_add(v_offset_1093_, v___x_1179_);
lean_dec(v_offset_1093_);
lean_inc_ref(v_body_1172_);
v___x_1181_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1090_, v___x_1091_, v_body_1172_, v___x_1180_, v_snd_1178_, v_a_1095_, v_a_1096_, v_a_1176_);
if (lean_ptr_tag(v___x_1181_) == 0)
{
lean_object* v_a_1182_; lean_object* v_a_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1207_; 
v_a_1182_ = lean_ctor_get(v___x_1181_, 0);
v_a_1183_ = lean_ctor_get(v___x_1181_, 1);
v_isSharedCheck_1207_ = !lean_is_exclusive(v___x_1181_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1185_ = v___x_1181_;
v_isShared_1186_ = v_isSharedCheck_1207_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_a_1183_);
lean_inc(v_a_1182_);
lean_dec(v___x_1181_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1207_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
lean_object* v_fst_1187_; lean_object* v_snd_1188_; lean_object* v___x_1190_; uint8_t v_isShared_1191_; uint8_t v_isSharedCheck_1206_; 
v_fst_1187_ = lean_ctor_get(v_a_1182_, 0);
v_snd_1188_ = lean_ctor_get(v_a_1182_, 1);
v_isSharedCheck_1206_ = !lean_is_exclusive(v_a_1182_);
if (v_isSharedCheck_1206_ == 0)
{
v___x_1190_ = v_a_1182_;
v_isShared_1191_ = v_isSharedCheck_1206_;
goto v_resetjp_1189_;
}
else
{
lean_inc(v_snd_1188_);
lean_inc(v_fst_1187_);
lean_dec(v_a_1182_);
v___x_1190_ = lean_box(0);
v_isShared_1191_ = v_isSharedCheck_1206_;
goto v_resetjp_1189_;
}
v_resetjp_1189_:
{
size_t v___x_1192_; size_t v___x_1193_; uint8_t v___x_1194_; 
v___x_1192_ = lean_ptr_addr(v_binderType_1171_);
v___x_1193_ = lean_ptr_addr(v_fst_1177_);
v___x_1194_ = lean_usize_dec_eq(v___x_1192_, v___x_1193_);
if (v___x_1194_ == 0)
{
lean_object* v___x_1195_; 
lean_inc(v_binderName_1170_);
lean_del_object(v___x_1190_);
lean_del_object(v___x_1185_);
lean_dec_ref_known(v_e_1092_, 3);
v___x_1195_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3(v_binderName_1170_, v_binderInfo_1173_, v_fst_1177_, v_fst_1187_, v_snd_1188_, v_a_1095_, v_a_1096_, v_a_1183_);
return v___x_1195_;
}
else
{
size_t v___x_1196_; size_t v___x_1197_; uint8_t v___x_1198_; 
v___x_1196_ = lean_ptr_addr(v_body_1172_);
v___x_1197_ = lean_ptr_addr(v_fst_1187_);
v___x_1198_ = lean_usize_dec_eq(v___x_1196_, v___x_1197_);
if (v___x_1198_ == 0)
{
lean_object* v___x_1199_; 
lean_inc(v_binderName_1170_);
lean_del_object(v___x_1190_);
lean_del_object(v___x_1185_);
lean_dec_ref_known(v_e_1092_, 3);
v___x_1199_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__3(v_binderName_1170_, v_binderInfo_1173_, v_fst_1177_, v_fst_1187_, v_snd_1188_, v_a_1095_, v_a_1096_, v_a_1183_);
return v___x_1199_;
}
else
{
lean_object* v___x_1201_; 
lean_dec(v_fst_1187_);
lean_dec(v_fst_1177_);
if (v_isShared_1191_ == 0)
{
lean_ctor_set(v___x_1190_, 0, v_e_1092_);
v___x_1201_ = v___x_1190_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v_e_1092_);
lean_ctor_set(v_reuseFailAlloc_1205_, 1, v_snd_1188_);
v___x_1201_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
lean_object* v___x_1203_; 
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 0, v___x_1201_);
v___x_1203_ = v___x_1185_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v___x_1201_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v_a_1183_);
v___x_1203_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
return v___x_1203_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1177_);
lean_dec_ref_known(v_e_1092_, 3);
return v___x_1181_;
}
}
else
{
lean_dec_ref_known(v_e_1092_, 3);
lean_dec(v_offset_1093_);
return v___x_1174_;
}
}
case 8:
{
lean_object* v_declName_1208_; lean_object* v_type_1209_; lean_object* v_value_1210_; lean_object* v_body_1211_; uint8_t v_nondep_1212_; lean_object* v___x_1213_; 
v_declName_1208_ = lean_ctor_get(v_e_1092_, 0);
v_type_1209_ = lean_ctor_get(v_e_1092_, 1);
v_value_1210_ = lean_ctor_get(v_e_1092_, 2);
v_body_1211_ = lean_ctor_get(v_e_1092_, 3);
v_nondep_1212_ = lean_ctor_get_uint8(v_e_1092_, sizeof(void*)*4 + 8);
lean_inc(v_offset_1093_);
lean_inc_ref(v_type_1209_);
v___x_1213_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1090_, v___x_1091_, v_type_1209_, v_offset_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_);
if (lean_ptr_tag(v___x_1213_) == 0)
{
lean_object* v_a_1214_; lean_object* v_a_1215_; lean_object* v_fst_1216_; lean_object* v_snd_1217_; lean_object* v___x_1218_; 
v_a_1214_ = lean_ctor_get(v___x_1213_, 0);
lean_inc(v_a_1214_);
v_a_1215_ = lean_ctor_get(v___x_1213_, 1);
lean_inc(v_a_1215_);
lean_dec_ref_known(v___x_1213_, 2);
v_fst_1216_ = lean_ctor_get(v_a_1214_, 0);
lean_inc(v_fst_1216_);
v_snd_1217_ = lean_ctor_get(v_a_1214_, 1);
lean_inc(v_snd_1217_);
lean_dec(v_a_1214_);
lean_inc(v_offset_1093_);
lean_inc_ref(v_value_1210_);
v___x_1218_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1090_, v___x_1091_, v_value_1210_, v_offset_1093_, v_snd_1217_, v_a_1095_, v_a_1096_, v_a_1215_);
if (lean_ptr_tag(v___x_1218_) == 0)
{
lean_object* v_a_1219_; lean_object* v_a_1220_; lean_object* v_fst_1221_; lean_object* v_snd_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; 
v_a_1219_ = lean_ctor_get(v___x_1218_, 0);
lean_inc(v_a_1219_);
v_a_1220_ = lean_ctor_get(v___x_1218_, 1);
lean_inc(v_a_1220_);
lean_dec_ref_known(v___x_1218_, 2);
v_fst_1221_ = lean_ctor_get(v_a_1219_, 0);
lean_inc(v_fst_1221_);
v_snd_1222_ = lean_ctor_get(v_a_1219_, 1);
lean_inc(v_snd_1222_);
lean_dec(v_a_1219_);
v___x_1223_ = lean_unsigned_to_nat(1u);
v___x_1224_ = lean_nat_add(v_offset_1093_, v___x_1223_);
lean_dec(v_offset_1093_);
lean_inc_ref(v_body_1211_);
v___x_1225_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1090_, v___x_1091_, v_body_1211_, v___x_1224_, v_snd_1222_, v_a_1095_, v_a_1096_, v_a_1220_);
if (lean_ptr_tag(v___x_1225_) == 0)
{
lean_object* v_a_1226_; lean_object* v_a_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1255_; 
v_a_1226_ = lean_ctor_get(v___x_1225_, 0);
v_a_1227_ = lean_ctor_get(v___x_1225_, 1);
v_isSharedCheck_1255_ = !lean_is_exclusive(v___x_1225_);
if (v_isSharedCheck_1255_ == 0)
{
v___x_1229_ = v___x_1225_;
v_isShared_1230_ = v_isSharedCheck_1255_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_a_1227_);
lean_inc(v_a_1226_);
lean_dec(v___x_1225_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1255_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v_fst_1231_; lean_object* v_snd_1232_; lean_object* v___x_1234_; uint8_t v_isShared_1235_; uint8_t v_isSharedCheck_1254_; 
v_fst_1231_ = lean_ctor_get(v_a_1226_, 0);
v_snd_1232_ = lean_ctor_get(v_a_1226_, 1);
v_isSharedCheck_1254_ = !lean_is_exclusive(v_a_1226_);
if (v_isSharedCheck_1254_ == 0)
{
v___x_1234_ = v_a_1226_;
v_isShared_1235_ = v_isSharedCheck_1254_;
goto v_resetjp_1233_;
}
else
{
lean_inc(v_snd_1232_);
lean_inc(v_fst_1231_);
lean_dec(v_a_1226_);
v___x_1234_ = lean_box(0);
v_isShared_1235_ = v_isSharedCheck_1254_;
goto v_resetjp_1233_;
}
v_resetjp_1233_:
{
size_t v___x_1236_; size_t v___x_1237_; uint8_t v___x_1238_; 
v___x_1236_ = lean_ptr_addr(v_type_1209_);
v___x_1237_ = lean_ptr_addr(v_fst_1216_);
v___x_1238_ = lean_usize_dec_eq(v___x_1236_, v___x_1237_);
if (v___x_1238_ == 0)
{
lean_object* v___x_1239_; 
lean_inc(v_declName_1208_);
lean_del_object(v___x_1234_);
lean_del_object(v___x_1229_);
lean_dec_ref_known(v_e_1092_, 4);
v___x_1239_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4(v_declName_1208_, v_fst_1216_, v_fst_1221_, v_fst_1231_, v_nondep_1212_, v_snd_1232_, v_a_1095_, v_a_1096_, v_a_1227_);
return v___x_1239_;
}
else
{
size_t v___x_1240_; size_t v___x_1241_; uint8_t v___x_1242_; 
v___x_1240_ = lean_ptr_addr(v_value_1210_);
v___x_1241_ = lean_ptr_addr(v_fst_1221_);
v___x_1242_ = lean_usize_dec_eq(v___x_1240_, v___x_1241_);
if (v___x_1242_ == 0)
{
lean_object* v___x_1243_; 
lean_inc(v_declName_1208_);
lean_del_object(v___x_1234_);
lean_del_object(v___x_1229_);
lean_dec_ref_known(v_e_1092_, 4);
v___x_1243_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4(v_declName_1208_, v_fst_1216_, v_fst_1221_, v_fst_1231_, v_nondep_1212_, v_snd_1232_, v_a_1095_, v_a_1096_, v_a_1227_);
return v___x_1243_;
}
else
{
size_t v___x_1244_; size_t v___x_1245_; uint8_t v___x_1246_; 
v___x_1244_ = lean_ptr_addr(v_body_1211_);
v___x_1245_ = lean_ptr_addr(v_fst_1231_);
v___x_1246_ = lean_usize_dec_eq(v___x_1244_, v___x_1245_);
if (v___x_1246_ == 0)
{
lean_object* v___x_1247_; 
lean_inc(v_declName_1208_);
lean_del_object(v___x_1234_);
lean_del_object(v___x_1229_);
lean_dec_ref_known(v_e_1092_, 4);
v___x_1247_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__4(v_declName_1208_, v_fst_1216_, v_fst_1221_, v_fst_1231_, v_nondep_1212_, v_snd_1232_, v_a_1095_, v_a_1096_, v_a_1227_);
return v___x_1247_;
}
else
{
lean_object* v___x_1249_; 
lean_dec(v_fst_1231_);
lean_dec(v_fst_1221_);
lean_dec(v_fst_1216_);
if (v_isShared_1235_ == 0)
{
lean_ctor_set(v___x_1234_, 0, v_e_1092_);
v___x_1249_ = v___x_1234_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_e_1092_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v_snd_1232_);
v___x_1249_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
lean_object* v___x_1251_; 
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 0, v___x_1249_);
v___x_1251_ = v___x_1229_;
goto v_reusejp_1250_;
}
else
{
lean_object* v_reuseFailAlloc_1252_; 
v_reuseFailAlloc_1252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1252_, 0, v___x_1249_);
lean_ctor_set(v_reuseFailAlloc_1252_, 1, v_a_1227_);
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
}
}
}
else
{
lean_dec(v_fst_1221_);
lean_dec(v_fst_1216_);
lean_dec_ref_known(v_e_1092_, 4);
return v___x_1225_;
}
}
else
{
lean_dec(v_fst_1216_);
lean_dec_ref_known(v_e_1092_, 4);
lean_dec(v_offset_1093_);
return v___x_1218_;
}
}
else
{
lean_dec_ref_known(v_e_1092_, 4);
lean_dec(v_offset_1093_);
return v___x_1213_;
}
}
case 10:
{
lean_object* v_data_1256_; lean_object* v_expr_1257_; lean_object* v___x_1258_; 
v_data_1256_ = lean_ctor_get(v_e_1092_, 0);
v_expr_1257_ = lean_ctor_get(v_e_1092_, 1);
lean_inc_ref(v_expr_1257_);
v___x_1258_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1090_, v___x_1091_, v_expr_1257_, v_offset_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_);
if (lean_ptr_tag(v___x_1258_) == 0)
{
lean_object* v_a_1259_; lean_object* v_a_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1280_; 
v_a_1259_ = lean_ctor_get(v___x_1258_, 0);
v_a_1260_ = lean_ctor_get(v___x_1258_, 1);
v_isSharedCheck_1280_ = !lean_is_exclusive(v___x_1258_);
if (v_isSharedCheck_1280_ == 0)
{
v___x_1262_ = v___x_1258_;
v_isShared_1263_ = v_isSharedCheck_1280_;
goto v_resetjp_1261_;
}
else
{
lean_inc(v_a_1260_);
lean_inc(v_a_1259_);
lean_dec(v___x_1258_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1280_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v_fst_1264_; lean_object* v_snd_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1279_; 
v_fst_1264_ = lean_ctor_get(v_a_1259_, 0);
v_snd_1265_ = lean_ctor_get(v_a_1259_, 1);
v_isSharedCheck_1279_ = !lean_is_exclusive(v_a_1259_);
if (v_isSharedCheck_1279_ == 0)
{
v___x_1267_ = v_a_1259_;
v_isShared_1268_ = v_isSharedCheck_1279_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_snd_1265_);
lean_inc(v_fst_1264_);
lean_dec(v_a_1259_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1279_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
size_t v___x_1269_; size_t v___x_1270_; uint8_t v___x_1271_; 
v___x_1269_ = lean_ptr_addr(v_expr_1257_);
v___x_1270_ = lean_ptr_addr(v_fst_1264_);
v___x_1271_ = lean_usize_dec_eq(v___x_1269_, v___x_1270_);
if (v___x_1271_ == 0)
{
lean_object* v___x_1272_; 
lean_inc(v_data_1256_);
lean_del_object(v___x_1267_);
lean_del_object(v___x_1262_);
lean_dec_ref_known(v_e_1092_, 2);
v___x_1272_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__5(v_data_1256_, v_fst_1264_, v_snd_1265_, v_a_1095_, v_a_1096_, v_a_1260_);
return v___x_1272_;
}
else
{
lean_object* v___x_1274_; 
lean_dec(v_fst_1264_);
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 0, v_e_1092_);
v___x_1274_ = v___x_1267_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v_e_1092_);
lean_ctor_set(v_reuseFailAlloc_1278_, 1, v_snd_1265_);
v___x_1274_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
lean_object* v___x_1276_; 
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 0, v___x_1274_);
v___x_1276_ = v___x_1262_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v___x_1274_);
lean_ctor_set(v_reuseFailAlloc_1277_, 1, v_a_1260_);
v___x_1276_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
return v___x_1276_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1092_, 2);
return v___x_1258_;
}
}
case 11:
{
lean_object* v_typeName_1281_; lean_object* v_idx_1282_; lean_object* v_struct_1283_; lean_object* v___x_1284_; 
v_typeName_1281_ = lean_ctor_get(v_e_1092_, 0);
v_idx_1282_ = lean_ctor_get(v_e_1092_, 1);
v_struct_1283_ = lean_ctor_get(v_e_1092_, 2);
lean_inc_ref(v_struct_1283_);
v___x_1284_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1090_, v___x_1091_, v_struct_1283_, v_offset_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_);
if (lean_ptr_tag(v___x_1284_) == 0)
{
lean_object* v_a_1285_; lean_object* v_a_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1306_; 
v_a_1285_ = lean_ctor_get(v___x_1284_, 0);
v_a_1286_ = lean_ctor_get(v___x_1284_, 1);
v_isSharedCheck_1306_ = !lean_is_exclusive(v___x_1284_);
if (v_isSharedCheck_1306_ == 0)
{
v___x_1288_ = v___x_1284_;
v_isShared_1289_ = v_isSharedCheck_1306_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_a_1286_);
lean_inc(v_a_1285_);
lean_dec(v___x_1284_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1306_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
lean_object* v_fst_1290_; lean_object* v_snd_1291_; lean_object* v___x_1293_; uint8_t v_isShared_1294_; uint8_t v_isSharedCheck_1305_; 
v_fst_1290_ = lean_ctor_get(v_a_1285_, 0);
v_snd_1291_ = lean_ctor_get(v_a_1285_, 1);
v_isSharedCheck_1305_ = !lean_is_exclusive(v_a_1285_);
if (v_isSharedCheck_1305_ == 0)
{
v___x_1293_ = v_a_1285_;
v_isShared_1294_ = v_isSharedCheck_1305_;
goto v_resetjp_1292_;
}
else
{
lean_inc(v_snd_1291_);
lean_inc(v_fst_1290_);
lean_dec(v_a_1285_);
v___x_1293_ = lean_box(0);
v_isShared_1294_ = v_isSharedCheck_1305_;
goto v_resetjp_1292_;
}
v_resetjp_1292_:
{
size_t v___x_1295_; size_t v___x_1296_; uint8_t v___x_1297_; 
v___x_1295_ = lean_ptr_addr(v_struct_1283_);
v___x_1296_ = lean_ptr_addr(v_fst_1290_);
v___x_1297_ = lean_usize_dec_eq(v___x_1295_, v___x_1296_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1298_; 
lean_inc(v_idx_1282_);
lean_inc(v_typeName_1281_);
lean_del_object(v___x_1293_);
lean_del_object(v___x_1288_);
lean_dec_ref_known(v_e_1092_, 3);
v___x_1298_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__6(v_typeName_1281_, v_idx_1282_, v_fst_1290_, v_snd_1291_, v_a_1095_, v_a_1096_, v_a_1286_);
return v___x_1298_;
}
else
{
lean_object* v___x_1300_; 
lean_dec(v_fst_1290_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 0, v_e_1092_);
v___x_1300_ = v___x_1293_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v_e_1092_);
lean_ctor_set(v_reuseFailAlloc_1304_, 1, v_snd_1291_);
v___x_1300_ = v_reuseFailAlloc_1304_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
lean_object* v___x_1302_; 
if (v_isShared_1289_ == 0)
{
lean_ctor_set(v___x_1288_, 0, v___x_1300_);
v___x_1302_ = v___x_1288_;
goto v_reusejp_1301_;
}
else
{
lean_object* v_reuseFailAlloc_1303_; 
v_reuseFailAlloc_1303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1303_, 0, v___x_1300_);
lean_ctor_set(v_reuseFailAlloc_1303_, 1, v_a_1286_);
v___x_1302_ = v_reuseFailAlloc_1303_;
goto v_reusejp_1301_;
}
v_reusejp_1301_:
{
return v___x_1302_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1092_, 3);
return v___x_1284_;
}
}
default: 
{
lean_object* v___x_1307_; lean_object* v___x_1308_; 
lean_dec(v_offset_1093_);
lean_dec_ref(v_e_1092_);
v___x_1307_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__3, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__3_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__3);
v___x_1308_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__7(v___x_1307_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_);
return v___x_1308_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(lean_object* v___x_1309_, lean_object* v___x_1310_, lean_object* v_e_1311_, lean_object* v_offset_1312_, lean_object* v_a_1313_, uint8_t v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_){
_start:
{
lean_object* v_key_1317_; lean_object* v___x_1318_; 
lean_inc(v_offset_1312_);
lean_inc_ref(v_e_1311_);
v_key_1317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_1317_, 0, v_e_1311_);
lean_ctor_set(v_key_1317_, 1, v_offset_1312_);
v___x_1318_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg(v_a_1313_, v_key_1317_);
if (lean_obj_tag(v___x_1318_) == 1)
{
lean_object* v_val_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
lean_dec_ref_known(v_key_1317_, 2);
lean_dec(v_offset_1312_);
lean_dec_ref(v_e_1311_);
v_val_1319_ = lean_ctor_get(v___x_1318_, 0);
lean_inc(v_val_1319_);
lean_dec_ref_known(v___x_1318_, 1);
v___x_1320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1320_, 0, v_val_1319_);
lean_ctor_set(v___x_1320_, 1, v_a_1313_);
v___x_1321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
lean_ctor_set(v___x_1321_, 1, v_a_1316_);
return v___x_1321_;
}
else
{
lean_dec(v___x_1318_);
switch(lean_ptr_tag(v_e_1311_))
{
case 0:
{
lean_object* v_deBruijnIndex_1322_; uint8_t v___x_1323_; 
v_deBruijnIndex_1322_ = lean_ctor_get(v_e_1311_, 0);
v___x_1323_ = lean_nat_dec_le(v_offset_1312_, v_deBruijnIndex_1322_);
if (v___x_1323_ == 0)
{
lean_object* v___x_1324_; 
lean_dec(v_offset_1312_);
v___x_1324_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1324_;
}
else
{
lean_object* v_size_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; uint8_t v___x_1331_; 
lean_inc(v_deBruijnIndex_1322_);
lean_dec_ref_known(v_e_1311_, 1);
v_size_1325_ = lean_ctor_get(v___x_1310_, 2);
v___x_1326_ = l_Lean_instInhabitedExpr;
v___x_1327_ = lean_nat_sub(v_deBruijnIndex_1322_, v_offset_1312_);
lean_dec(v_offset_1312_);
lean_dec(v_deBruijnIndex_1322_);
v___x_1328_ = lean_nat_sub(v___x_1309_, v___x_1327_);
lean_dec(v___x_1327_);
v___x_1329_ = lean_unsigned_to_nat(1u);
v___x_1330_ = lean_nat_sub(v___x_1328_, v___x_1329_);
lean_dec(v___x_1328_);
v___x_1331_ = lean_nat_dec_lt(v___x_1330_, v_size_1325_);
if (v___x_1331_ == 0)
{
lean_object* v___x_1332_; lean_object* v___x_1333_; 
lean_dec(v___x_1330_);
v___x_1332_ = l_outOfBounds___redArg(v___x_1326_);
v___x_1333_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v___x_1332_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1333_;
}
else
{
lean_object* v___x_1334_; lean_object* v___x_1335_; 
v___x_1334_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1326_, v___x_1310_, v___x_1330_);
lean_dec(v___x_1330_);
v___x_1335_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v___x_1334_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1335_;
}
}
}
case 9:
{
lean_object* v___x_1336_; 
lean_dec(v_offset_1312_);
v___x_1336_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1336_;
}
case 2:
{
lean_object* v___x_1337_; 
lean_dec(v_offset_1312_);
v___x_1337_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1337_;
}
case 1:
{
lean_object* v___x_1338_; 
lean_dec(v_offset_1312_);
v___x_1338_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1338_;
}
case 4:
{
lean_object* v___x_1339_; 
lean_dec(v_offset_1312_);
v___x_1339_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1339_;
}
case 3:
{
lean_object* v___x_1340_; 
lean_dec(v_offset_1312_);
v___x_1340_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1340_;
}
default: 
{
lean_object* v___x_1341_; uint8_t v___x_1342_; 
v___x_1341_ = l_Lean_Expr_looseBVarRange(v_e_1311_);
v___x_1342_ = lean_nat_dec_le(v___x_1341_, v_offset_1312_);
lean_dec(v___x_1341_);
if (v___x_1342_ == 0)
{
switch(lean_ptr_tag(v_e_1311_))
{
case 9:
{
lean_object* v___x_1343_; 
lean_dec(v_offset_1312_);
v___x_1343_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1343_;
}
case 2:
{
lean_object* v___x_1344_; 
lean_dec(v_offset_1312_);
v___x_1344_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1344_;
}
case 0:
{
lean_object* v___x_1345_; 
lean_dec(v_offset_1312_);
v___x_1345_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1345_;
}
case 1:
{
lean_object* v___x_1346_; 
lean_dec(v_offset_1312_);
v___x_1346_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1346_;
}
case 4:
{
lean_object* v___x_1347_; 
lean_dec(v_offset_1312_);
v___x_1347_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1347_;
}
case 3:
{
lean_object* v___x_1348_; 
lean_dec(v_offset_1312_);
v___x_1348_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1348_;
}
default: 
{
lean_object* v___x_1349_; 
v___x_1349_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0(v___x_1309_, v___x_1310_, v_e_1311_, v_offset_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
if (lean_ptr_tag(v___x_1349_) == 0)
{
lean_object* v_a_1350_; lean_object* v_a_1351_; lean_object* v_fst_1352_; lean_object* v_snd_1353_; lean_object* v___x_1354_; 
v_a_1350_ = lean_ctor_get(v___x_1349_, 0);
lean_inc(v_a_1350_);
v_a_1351_ = lean_ctor_get(v___x_1349_, 1);
lean_inc(v_a_1351_);
lean_dec_ref_known(v___x_1349_, 2);
v_fst_1352_ = lean_ctor_get(v_a_1350_, 0);
lean_inc(v_fst_1352_);
v_snd_1353_ = lean_ctor_get(v_a_1350_, 1);
lean_inc(v_snd_1353_);
lean_dec(v_a_1350_);
v___x_1354_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_fst_1352_, v_snd_1353_, v_a_1314_, v_a_1315_, v_a_1351_);
return v___x_1354_;
}
else
{
lean_dec_ref_known(v_key_1317_, 2);
return v___x_1349_;
}
}
}
}
else
{
lean_object* v___x_1355_; 
lean_dec(v_offset_1312_);
v___x_1355_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1317_, v_e_1311_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
return v___x_1355_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0___boxed(lean_object* v___x_1356_, lean_object* v___x_1357_, lean_object* v_e_1358_, lean_object* v_offset_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_){
_start:
{
uint8_t v_a_boxed_1364_; lean_object* v_res_1365_; 
v_a_boxed_1364_ = lean_unbox(v_a_1361_);
v_res_1365_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0(v___x_1356_, v___x_1357_, v_e_1358_, v_offset_1359_, v_a_1360_, v_a_boxed_1364_, v_a_1362_, v_a_1363_);
lean_dec_ref(v_a_1362_);
lean_dec_ref(v___x_1357_);
lean_dec(v___x_1356_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___boxed(lean_object* v___x_1366_, lean_object* v___x_1367_, lean_object* v_e_1368_, lean_object* v_offset_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_){
_start:
{
uint8_t v_a_boxed_1374_; lean_object* v_res_1375_; 
v_a_boxed_1374_ = lean_unbox(v_a_1371_);
v_res_1375_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0(v___x_1366_, v___x_1367_, v_e_1368_, v_offset_1369_, v_a_1370_, v_a_boxed_1374_, v_a_1372_, v_a_1373_);
lean_dec_ref(v_a_1372_);
lean_dec_ref(v___x_1367_);
lean_dec(v___x_1366_);
return v_res_1375_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1376_ = lean_box(0);
v___x_1377_ = lean_unsigned_to_nat(16u);
v___x_1378_ = lean_mk_array(v___x_1377_, v___x_1376_);
return v___x_1378_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; 
v___x_1379_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__0, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__0);
v___x_1380_ = lean_unsigned_to_nat(0u);
v___x_1381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1381_, 0, v___x_1380_);
lean_ctor_set(v___x_1381_, 1, v___x_1379_);
return v___x_1381_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0(lean_object* v_e_1382_, lean_object* v_size_1383_, lean_object* v___x_1384_, lean_object* v_xs_1385_, uint8_t v_debug_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_){
_start:
{
lean_object* v___x_1389_; 
v___x_1389_ = lean_unsigned_to_nat(0u);
switch(lean_ptr_tag(v_e_1382_))
{
case 0:
{
lean_object* v_deBruijnIndex_1390_; uint8_t v___x_1391_; 
v_deBruijnIndex_1390_ = lean_ctor_get(v_e_1382_, 0);
v___x_1391_ = lean_nat_dec_le(v___x_1389_, v_deBruijnIndex_1390_);
if (v___x_1391_ == 0)
{
lean_object* v___x_1392_; 
v___x_1392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1392_, 0, v_e_1382_);
lean_ctor_set(v___x_1392_, 1, v___y_1388_);
return v___x_1392_;
}
else
{
lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; uint8_t v___x_1396_; 
lean_inc(v_deBruijnIndex_1390_);
lean_dec_ref_known(v_e_1382_, 1);
v___x_1393_ = lean_nat_sub(v_size_1383_, v_deBruijnIndex_1390_);
lean_dec(v_deBruijnIndex_1390_);
v___x_1394_ = lean_unsigned_to_nat(1u);
v___x_1395_ = lean_nat_sub(v___x_1393_, v___x_1394_);
lean_dec(v___x_1393_);
v___x_1396_ = lean_nat_dec_lt(v___x_1395_, v_size_1383_);
if (v___x_1396_ == 0)
{
lean_object* v___x_1397_; lean_object* v___x_1398_; 
lean_dec(v___x_1395_);
v___x_1397_ = l_outOfBounds___redArg(v___x_1384_);
v___x_1398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___x_1397_);
lean_ctor_set(v___x_1398_, 1, v___y_1388_);
return v___x_1398_;
}
else
{
lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1399_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1384_, v_xs_1385_, v___x_1395_);
lean_dec(v___x_1395_);
v___x_1400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1399_);
lean_ctor_set(v___x_1400_, 1, v___y_1388_);
return v___x_1400_;
}
}
}
case 9:
{
lean_object* v___x_1401_; 
v___x_1401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1401_, 0, v_e_1382_);
lean_ctor_set(v___x_1401_, 1, v___y_1388_);
return v___x_1401_;
}
case 2:
{
lean_object* v___x_1402_; 
v___x_1402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1402_, 0, v_e_1382_);
lean_ctor_set(v___x_1402_, 1, v___y_1388_);
return v___x_1402_;
}
case 1:
{
lean_object* v___x_1403_; 
v___x_1403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1403_, 0, v_e_1382_);
lean_ctor_set(v___x_1403_, 1, v___y_1388_);
return v___x_1403_;
}
case 4:
{
lean_object* v___x_1404_; 
v___x_1404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1404_, 0, v_e_1382_);
lean_ctor_set(v___x_1404_, 1, v___y_1388_);
return v___x_1404_;
}
case 3:
{
lean_object* v___x_1405_; 
v___x_1405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1405_, 0, v_e_1382_);
lean_ctor_set(v___x_1405_, 1, v___y_1388_);
return v___x_1405_;
}
default: 
{
lean_object* v___x_1406_; uint8_t v___x_1407_; 
v___x_1406_ = l_Lean_Expr_looseBVarRange(v_e_1382_);
v___x_1407_ = lean_nat_dec_le(v___x_1406_, v___x_1389_);
lean_dec(v___x_1406_);
if (v___x_1407_ == 0)
{
switch(lean_ptr_tag(v_e_1382_))
{
case 9:
{
lean_object* v___x_1408_; 
v___x_1408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1408_, 0, v_e_1382_);
lean_ctor_set(v___x_1408_, 1, v___y_1388_);
return v___x_1408_;
}
case 2:
{
lean_object* v___x_1409_; 
v___x_1409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1409_, 0, v_e_1382_);
lean_ctor_set(v___x_1409_, 1, v___y_1388_);
return v___x_1409_;
}
case 0:
{
lean_object* v___x_1410_; 
v___x_1410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1410_, 0, v_e_1382_);
lean_ctor_set(v___x_1410_, 1, v___y_1388_);
return v___x_1410_;
}
case 1:
{
lean_object* v___x_1411_; 
v___x_1411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1411_, 0, v_e_1382_);
lean_ctor_set(v___x_1411_, 1, v___y_1388_);
return v___x_1411_;
}
case 4:
{
lean_object* v___x_1412_; 
v___x_1412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1412_, 0, v_e_1382_);
lean_ctor_set(v___x_1412_, 1, v___y_1388_);
return v___x_1412_;
}
case 3:
{
lean_object* v___x_1413_; 
v___x_1413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1413_, 0, v_e_1382_);
lean_ctor_set(v___x_1413_, 1, v___y_1388_);
return v___x_1413_;
}
default: 
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1414_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___closed__1);
v___x_1415_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0(v_size_1383_, v_xs_1385_, v_e_1382_, v___x_1389_, v___x_1414_, v_debug_1386_, v___y_1387_, v___y_1388_);
if (lean_ptr_tag(v___x_1415_) == 0)
{
lean_object* v_a_1416_; lean_object* v_a_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1425_; 
v_a_1416_ = lean_ctor_get(v___x_1415_, 0);
v_a_1417_ = lean_ctor_get(v___x_1415_, 1);
v_isSharedCheck_1425_ = !lean_is_exclusive(v___x_1415_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1419_ = v___x_1415_;
v_isShared_1420_ = v_isSharedCheck_1425_;
goto v_resetjp_1418_;
}
else
{
lean_inc(v_a_1417_);
lean_inc(v_a_1416_);
lean_dec(v___x_1415_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1425_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
lean_object* v_fst_1421_; lean_object* v___x_1423_; 
v_fst_1421_ = lean_ctor_get(v_a_1416_, 0);
lean_inc(v_fst_1421_);
lean_dec(v_a_1416_);
if (v_isShared_1420_ == 0)
{
lean_ctor_set(v___x_1419_, 0, v_fst_1421_);
v___x_1423_ = v___x_1419_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v_fst_1421_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v_a_1417_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
}
else
{
lean_object* v_a_1426_; lean_object* v_a_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1434_; 
v_a_1426_ = lean_ctor_get(v___x_1415_, 0);
v_a_1427_ = lean_ctor_get(v___x_1415_, 1);
v_isSharedCheck_1434_ = !lean_is_exclusive(v___x_1415_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1429_ = v___x_1415_;
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_a_1427_);
lean_inc(v_a_1426_);
lean_dec(v___x_1415_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v___x_1432_; 
if (v_isShared_1430_ == 0)
{
v___x_1432_ = v___x_1429_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v_a_1426_);
lean_ctor_set(v_reuseFailAlloc_1433_, 1, v_a_1427_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
return v___x_1432_;
}
}
}
}
}
}
else
{
lean_object* v___x_1435_; 
v___x_1435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1435_, 0, v_e_1382_);
lean_ctor_set(v___x_1435_, 1, v___y_1388_);
return v___x_1435_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___boxed(lean_object* v_e_1436_, lean_object* v_size_1437_, lean_object* v___x_1438_, lean_object* v_xs_1439_, lean_object* v_debug_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_){
_start:
{
uint8_t v_debug_boxed_1443_; lean_object* v_res_1444_; 
v_debug_boxed_1443_ = lean_unbox(v_debug_1440_);
v_res_1444_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0(v_e_1436_, v_size_1437_, v___x_1438_, v_xs_1439_, v_debug_boxed_1443_, v___y_1441_, v___y_1442_);
lean_dec_ref(v___y_1441_);
lean_dec_ref(v_xs_1439_);
lean_dec_ref(v___x_1438_);
lean_dec(v_size_1437_);
return v_res_1444_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__2(void){
_start:
{
lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1447_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_1448_ = lean_unsigned_to_nat(16u);
v___x_1449_ = lean_unsigned_to_nat(62u);
v___x_1450_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__1));
v___x_1451_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__0));
v___x_1452_ = l_mkPanicMessageWithDecl(v___x_1451_, v___x_1450_, v___x_1449_, v___x_1448_, v___x_1447_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(lean_object* v_e_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_){
_start:
{
lean_object* v_a_1464_; uint8_t v___x_1482_; 
v___x_1482_ = l_Lean_Expr_hasLooseBVars(v_e_1453_);
if (v___x_1482_ == 0)
{
lean_object* v___x_1483_; 
v___x_1483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1483_, 0, v_e_1453_);
return v___x_1483_;
}
else
{
lean_object* v___x_1484_; uint8_t v___x_1485_; lean_object* v___x_1486_; lean_object* v_subst_1487_; lean_object* v___x_1488_; 
v___x_1484_ = l_Lean_instInhabitedExpr;
v___x_1485_ = 0;
v___x_1486_ = lean_st_ref_get(v_a_1455_);
v_subst_1487_ = lean_ctor_get(v___x_1486_, 2);
lean_inc_ref(v_subst_1487_);
lean_dec(v___x_1486_);
v___x_1488_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_subst_1487_, v_e_1453_);
lean_dec_ref(v_subst_1487_);
if (lean_obj_tag(v___x_1488_) == 1)
{
lean_object* v_val_1489_; lean_object* v___x_1491_; uint8_t v_isShared_1492_; uint8_t v_isSharedCheck_1496_; 
lean_dec_ref(v_e_1453_);
v_val_1489_ = lean_ctor_get(v___x_1488_, 0);
v_isSharedCheck_1496_ = !lean_is_exclusive(v___x_1488_);
if (v_isSharedCheck_1496_ == 0)
{
v___x_1491_ = v___x_1488_;
v_isShared_1492_ = v_isSharedCheck_1496_;
goto v_resetjp_1490_;
}
else
{
lean_inc(v_val_1489_);
lean_dec(v___x_1488_);
v___x_1491_ = lean_box(0);
v_isShared_1492_ = v_isSharedCheck_1496_;
goto v_resetjp_1490_;
}
v_resetjp_1490_:
{
lean_object* v___x_1494_; 
if (v_isShared_1492_ == 0)
{
lean_ctor_set_tag(v___x_1491_, 0);
v___x_1494_ = v___x_1491_;
goto v_reusejp_1493_;
}
else
{
lean_object* v_reuseFailAlloc_1495_; 
v_reuseFailAlloc_1495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1495_, 0, v_val_1489_);
v___x_1494_ = v_reuseFailAlloc_1495_;
goto v_reusejp_1493_;
}
v_reusejp_1493_:
{
return v___x_1494_;
}
}
}
else
{
lean_object* v_xs_1497_; lean_object* v_size_1498_; lean_object* v___x_1499_; uint8_t v_debug_1500_; lean_object* v___x_1501_; lean_object* v___f_1502_; lean_object* v___x_1503_; lean_object* v_env_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; 
lean_dec(v___x_1488_);
v_xs_1497_ = lean_ctor_get(v_a_1454_, 0);
v_size_1498_ = lean_ctor_get(v_xs_1497_, 2);
v___x_1499_ = lean_st_ref_get(v_a_1457_);
v_debug_1500_ = lean_ctor_get_uint8(v___x_1499_, sizeof(void*)*13);
lean_dec(v___x_1499_);
v___x_1501_ = lean_box(v_debug_1500_);
lean_inc_ref(v_xs_1497_);
lean_inc(v_size_1498_);
lean_inc_ref(v_e_1453_);
v___f_1502_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___lam__0___boxed), 7, 5);
lean_closure_set(v___f_1502_, 0, v_e_1453_);
lean_closure_set(v___f_1502_, 1, v_size_1498_);
lean_closure_set(v___f_1502_, 2, v___x_1484_);
lean_closure_set(v___f_1502_, 3, v_xs_1497_);
lean_closure_set(v___f_1502_, 4, v___x_1501_);
v___x_1503_ = lean_st_ref_get(v_a_1461_);
v_env_1504_ = lean_ctor_get(v___x_1503_, 0);
lean_inc_ref(v_env_1504_);
lean_dec(v___x_1503_);
v___x_1505_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1505_, 0, v_env_1504_);
lean_ctor_set_uint8(v___x_1505_, sizeof(void*)*1, v___x_1485_);
lean_ctor_set_uint8(v___x_1505_, sizeof(void*)*1 + 1, v___x_1485_);
v___x_1506_ = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_1502_, v___x_1505_, v_a_1457_);
if (lean_ptr_tag(v___x_1506_) == 0)
{
lean_object* v_a_1507_; 
v_a_1507_ = lean_ctor_get(v___x_1506_, 0);
lean_inc(v_a_1507_);
lean_dec_ref_known(v___x_1506_, 1);
if (lean_obj_tag(v_a_1507_) == 0)
{
lean_object* v___x_1508_; lean_object* v___x_1509_; 
lean_dec_ref_known(v_a_1507_, 1);
v___x_1508_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__2, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__2_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___closed__2);
v___x_1509_ = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__1(v___x_1508_, v_a_1456_, v_a_1457_, v_a_1458_, v_a_1459_, v_a_1460_, v_a_1461_);
if (lean_ptr_tag(v___x_1509_) == 0)
{
lean_object* v_a_1510_; 
v_a_1510_ = lean_ctor_get(v___x_1509_, 0);
lean_inc(v_a_1510_);
lean_dec_ref_known(v___x_1509_, 1);
v_a_1464_ = v_a_1510_;
goto v___jp_1463_;
}
else
{
lean_dec_ref(v_e_1453_);
return v___x_1509_;
}
}
else
{
lean_object* v_a_1511_; 
v_a_1511_ = lean_ctor_get(v_a_1507_, 0);
lean_inc(v_a_1511_);
lean_dec_ref_known(v_a_1507_, 1);
v_a_1464_ = v_a_1511_;
goto v___jp_1463_;
}
}
else
{
lean_object* v_a_1512_; lean_object* v___x_1514_; uint8_t v_isShared_1515_; uint8_t v_isSharedCheck_1519_; 
lean_dec_ref(v_e_1453_);
v_a_1512_ = lean_ctor_get(v___x_1506_, 0);
v_isSharedCheck_1519_ = !lean_is_exclusive(v___x_1506_);
if (v_isSharedCheck_1519_ == 0)
{
v___x_1514_ = v___x_1506_;
v_isShared_1515_ = v_isSharedCheck_1519_;
goto v_resetjp_1513_;
}
else
{
lean_inc(v_a_1512_);
lean_dec(v___x_1506_);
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
}
v___jp_1463_:
{
lean_object* v___x_1465_; lean_object* v_visited_1466_; lean_object* v_types_1467_; lean_object* v_subst_1468_; lean_object* v_visitedClosed_1469_; lean_object* v_hasDepLetCache_1470_; lean_object* v_numConverted_1471_; lean_object* v___x_1473_; uint8_t v_isShared_1474_; uint8_t v_isSharedCheck_1481_; 
v___x_1465_ = lean_st_ref_take(v_a_1455_);
v_visited_1466_ = lean_ctor_get(v___x_1465_, 0);
v_types_1467_ = lean_ctor_get(v___x_1465_, 1);
v_subst_1468_ = lean_ctor_get(v___x_1465_, 2);
v_visitedClosed_1469_ = lean_ctor_get(v___x_1465_, 3);
v_hasDepLetCache_1470_ = lean_ctor_get(v___x_1465_, 4);
v_numConverted_1471_ = lean_ctor_get(v___x_1465_, 5);
v_isSharedCheck_1481_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1481_ == 0)
{
v___x_1473_ = v___x_1465_;
v_isShared_1474_ = v_isSharedCheck_1481_;
goto v_resetjp_1472_;
}
else
{
lean_inc(v_numConverted_1471_);
lean_inc(v_hasDepLetCache_1470_);
lean_inc(v_visitedClosed_1469_);
lean_inc(v_subst_1468_);
lean_inc(v_types_1467_);
lean_inc(v_visited_1466_);
lean_dec(v___x_1465_);
v___x_1473_ = lean_box(0);
v_isShared_1474_ = v_isSharedCheck_1481_;
goto v_resetjp_1472_;
}
v_resetjp_1472_:
{
lean_object* v___x_1475_; lean_object* v___x_1477_; 
lean_inc_ref(v_a_1464_);
v___x_1475_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_subst_1468_, v_e_1453_, v_a_1464_);
if (v_isShared_1474_ == 0)
{
lean_ctor_set(v___x_1473_, 2, v___x_1475_);
v___x_1477_ = v___x_1473_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v_visited_1466_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v_types_1467_);
lean_ctor_set(v_reuseFailAlloc_1480_, 2, v___x_1475_);
lean_ctor_set(v_reuseFailAlloc_1480_, 3, v_visitedClosed_1469_);
lean_ctor_set(v_reuseFailAlloc_1480_, 4, v_hasDepLetCache_1470_);
lean_ctor_set(v_reuseFailAlloc_1480_, 5, v_numConverted_1471_);
v___x_1477_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1478_ = lean_st_ref_put(v_a_1455_, v___x_1477_);
v___x_1479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1479_, 0, v_a_1464_);
return v___x_1479_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv___boxed(lean_object* v_e_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_){
_start:
{
lean_object* v_res_1530_; 
v_res_1530_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_e_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_);
lean_dec(v_a_1528_);
lean_dec_ref(v_a_1527_);
lean_dec(v_a_1526_);
lean_dec_ref(v_a_1525_);
lean_dec(v_a_1524_);
lean_dec_ref(v_a_1523_);
lean_dec(v_a_1522_);
lean_dec_ref(v_a_1521_);
return v_res_1530_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1531_, lean_object* v_m_1532_, lean_object* v_a_1533_){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___redArg(v_m_1532_, v_a_1533_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1535_, lean_object* v_m_1536_, lean_object* v_a_1537_){
_start:
{
lean_object* v_res_1538_; 
v_res_1538_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2(v_00_u03b2_1535_, v_m_1536_, v_a_1537_);
lean_dec_ref(v_a_1537_);
lean_dec_ref(v_m_1536_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10(lean_object* v_00_u03b2_1539_, lean_object* v_a_1540_, lean_object* v_x_1541_){
_start:
{
lean_object* v___x_1542_; 
v___x_1542_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_1540_, v_x_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10___boxed(lean_object* v_00_u03b2_1543_, lean_object* v_a_1544_, lean_object* v_x_1545_){
_start:
{
lean_object* v_res_1546_; 
v_res_1546_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0_spec__0_spec__2_spec__10(v_00_u03b2_1543_, v_a_1544_, v_x_1545_);
lean_dec(v_x_1545_);
lean_dec_ref(v_a_1544_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0(lean_object* v_msgData_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_){
_start:
{
lean_object* v___x_1553_; lean_object* v_env_1554_; uint8_t v___x_1555_; lean_object* v_env_1556_; lean_object* v___x_1557_; lean_object* v_toCold_1558_; lean_object* v_mctx_1559_; lean_object* v_lctx_1560_; lean_object* v_options_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1553_ = lean_st_ref_get(v___y_1551_);
v_env_1554_ = lean_ctor_get(v___x_1553_, 0);
lean_inc_ref(v_env_1554_);
lean_dec(v___x_1553_);
v___x_1555_ = 0;
v_env_1556_ = l_Lean_Environment_setRecordingDeps(v_env_1554_, v___x_1555_);
v___x_1557_ = lean_st_ref_get(v___y_1549_);
v_toCold_1558_ = lean_ctor_get(v___y_1550_, 0);
v_mctx_1559_ = lean_ctor_get(v___x_1557_, 0);
lean_inc_ref(v_mctx_1559_);
lean_dec(v___x_1557_);
v_lctx_1560_ = lean_ctor_get(v___y_1548_, 2);
v_options_1561_ = lean_ctor_get(v_toCold_1558_, 2);
lean_inc_ref(v_options_1561_);
lean_inc_ref(v_lctx_1560_);
v___x_1562_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1562_, 0, v_env_1556_);
lean_ctor_set(v___x_1562_, 1, v_mctx_1559_);
lean_ctor_set(v___x_1562_, 2, v_lctx_1560_);
lean_ctor_set(v___x_1562_, 3, v_options_1561_);
v___x_1563_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1562_);
lean_ctor_set(v___x_1563_, 1, v_msgData_1547_);
v___x_1564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1563_);
return v___x_1564_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0___boxed(lean_object* v_msgData_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_){
_start:
{
lean_object* v_res_1571_; 
v_res_1571_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0(v_msgData_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_);
lean_dec(v___y_1569_);
lean_dec_ref(v___y_1568_);
lean_dec(v___y_1567_);
lean_dec_ref(v___y_1566_);
return v_res_1571_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(lean_object* v_msg_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_){
_start:
{
lean_object* v_ref_1578_; lean_object* v___x_1579_; lean_object* v_a_1580_; lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1588_; 
v_ref_1578_ = lean_ctor_get(v___y_1575_, 2);
v___x_1579_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0(v_msg_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
v_a_1580_ = lean_ctor_get(v___x_1579_, 0);
v_isSharedCheck_1588_ = !lean_is_exclusive(v___x_1579_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1582_ = v___x_1579_;
v_isShared_1583_ = v_isSharedCheck_1588_;
goto v_resetjp_1581_;
}
else
{
lean_inc(v_a_1580_);
lean_dec(v___x_1579_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1588_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
lean_object* v___x_1584_; lean_object* v___x_1586_; 
lean_inc(v_ref_1578_);
v___x_1584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1584_, 0, v_ref_1578_);
lean_ctor_set(v___x_1584_, 1, v_a_1580_);
if (v_isShared_1583_ == 0)
{
lean_ctor_set_tag(v___x_1582_, 1);
lean_ctor_set(v___x_1582_, 0, v___x_1584_);
v___x_1586_ = v___x_1582_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v___x_1584_);
v___x_1586_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
return v___x_1586_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg___boxed(lean_object* v_msg_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_){
_start:
{
lean_object* v_res_1595_; 
v_res_1595_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(v_msg_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_);
lean_dec(v___y_1593_);
lean_dec_ref(v___y_1592_);
lean_dec(v___y_1591_);
lean_dec_ref(v___y_1590_);
return v_res_1595_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1(void){
_start:
{
lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1597_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__0));
v___x_1598_ = l_Lean_stringToMessageData(v___x_1597_);
return v___x_1598_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3(void){
_start:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; 
v___x_1600_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__2));
v___x_1601_ = l_Lean_stringToMessageData(v___x_1600_);
return v___x_1601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(lean_object* v_t_1602_, lean_object* v_s_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_){
_start:
{
size_t v___x_1613_; size_t v___x_1614_; uint8_t v___x_1615_; 
v___x_1613_ = lean_ptr_addr(v_t_1602_);
v___x_1614_ = lean_ptr_addr(v_s_1603_);
v___x_1615_ = lean_usize_dec_eq(v___x_1613_, v___x_1614_);
if (v___x_1615_ == 0)
{
lean_object* v___x_1616_; 
lean_inc_ref(v_s_1603_);
lean_inc_ref(v_t_1602_);
v___x_1616_ = l_Lean_Meta_isExprDefEq(v_t_1602_, v_s_1603_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_);
if (lean_ptr_tag(v___x_1616_) == 0)
{
lean_object* v_a_1617_; lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1634_; 
v_a_1617_ = lean_ctor_get(v___x_1616_, 0);
v_isSharedCheck_1634_ = !lean_is_exclusive(v___x_1616_);
if (v_isSharedCheck_1634_ == 0)
{
v___x_1619_ = v___x_1616_;
v_isShared_1620_ = v_isSharedCheck_1634_;
goto v_resetjp_1618_;
}
else
{
lean_inc(v_a_1617_);
lean_dec(v___x_1616_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1634_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
uint8_t v___x_1621_; 
v___x_1621_ = lean_unbox(v_a_1617_);
lean_dec(v_a_1617_);
if (v___x_1621_ == 0)
{
lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; 
lean_del_object(v___x_1619_);
v___x_1622_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__1);
v___x_1623_ = l_Lean_indentExpr(v_t_1602_);
v___x_1624_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1624_, 0, v___x_1622_);
lean_ctor_set(v___x_1624_, 1, v___x_1623_);
v___x_1625_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___closed__3);
v___x_1626_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1626_, 0, v___x_1624_);
lean_ctor_set(v___x_1626_, 1, v___x_1625_);
v___x_1627_ = l_Lean_indentExpr(v_s_1603_);
v___x_1628_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1628_, 0, v___x_1626_);
lean_ctor_set(v___x_1628_, 1, v___x_1627_);
v___x_1629_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(v___x_1628_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_);
return v___x_1629_;
}
else
{
lean_object* v___x_1630_; lean_object* v___x_1632_; 
lean_dec_ref(v_s_1603_);
lean_dec_ref(v_t_1602_);
v___x_1630_ = lean_box(0);
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___x_1630_);
v___x_1632_ = v___x_1619_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v___x_1630_);
v___x_1632_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
return v___x_1632_;
}
}
}
}
else
{
lean_object* v_a_1635_; lean_object* v___x_1637_; uint8_t v_isShared_1638_; uint8_t v_isSharedCheck_1642_; 
lean_dec_ref(v_s_1603_);
lean_dec_ref(v_t_1602_);
v_a_1635_ = lean_ctor_get(v___x_1616_, 0);
v_isSharedCheck_1642_ = !lean_is_exclusive(v___x_1616_);
if (v_isSharedCheck_1642_ == 0)
{
v___x_1637_ = v___x_1616_;
v_isShared_1638_ = v_isSharedCheck_1642_;
goto v_resetjp_1636_;
}
else
{
lean_inc(v_a_1635_);
lean_dec(v___x_1616_);
v___x_1637_ = lean_box(0);
v_isShared_1638_ = v_isSharedCheck_1642_;
goto v_resetjp_1636_;
}
v_resetjp_1636_:
{
lean_object* v___x_1640_; 
if (v_isShared_1638_ == 0)
{
v___x_1640_ = v___x_1637_;
goto v_reusejp_1639_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v_a_1635_);
v___x_1640_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1639_;
}
v_reusejp_1639_:
{
return v___x_1640_;
}
}
}
}
else
{
lean_object* v___x_1643_; lean_object* v___x_1644_; 
lean_dec_ref(v_s_1603_);
lean_dec_ref(v_t_1602_);
v___x_1643_ = lean_box(0);
v___x_1644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1644_, 0, v___x_1643_);
return v___x_1644_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq___boxed(lean_object* v_t_1645_, lean_object* v_s_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_, lean_object* v_a_1655_){
_start:
{
lean_object* v_res_1656_; 
v_res_1656_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(v_t_1645_, v_s_1646_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_);
lean_dec(v_a_1654_);
lean_dec_ref(v_a_1653_);
lean_dec(v_a_1652_);
lean_dec_ref(v_a_1651_);
lean_dec(v_a_1650_);
lean_dec_ref(v_a_1649_);
lean_dec(v_a_1648_);
lean_dec_ref(v_a_1647_);
return v_res_1656_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0(lean_object* v_00_u03b1_1657_, lean_object* v_msg_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
lean_object* v___x_1668_; 
v___x_1668_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(v_msg_1658_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_);
return v___x_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___boxed(lean_object* v_00_u03b1_1669_, lean_object* v_msg_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_){
_start:
{
lean_object* v_res_1680_; 
v_res_1680_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0(v_00_u03b1_1669_, v_msg_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_);
lean_dec(v___y_1678_);
lean_dec_ref(v___y_1677_);
lean_dec(v___y_1676_);
lean_dec_ref(v___y_1675_);
lean_dec(v___y_1674_);
lean_dec_ref(v___y_1673_);
lean_dec(v___y_1672_);
lean_dec_ref(v___y_1671_);
return v_res_1680_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1(void){
_start:
{
lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1682_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__0));
v___x_1683_ = l_Lean_stringToMessageData(v___x_1682_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(lean_object* v_type_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_){
_start:
{
uint8_t v___x_1692_; 
v___x_1692_ = l_Lean_Expr_isForall(v_type_1684_);
if (v___x_1692_ == 0)
{
lean_object* v___x_1693_; 
v___x_1693_ = lean_whnf(v_type_1684_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_);
if (lean_ptr_tag(v___x_1693_) == 0)
{
lean_object* v_a_1694_; uint8_t v___x_1695_; 
v_a_1694_ = lean_ctor_get(v___x_1693_, 0);
lean_inc(v_a_1694_);
lean_dec_ref_known(v___x_1693_, 1);
v___x_1695_ = l_Lean_Expr_isForall(v_a_1694_);
if (v___x_1695_ == 0)
{
lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v_a_1700_; lean_object* v___x_1702_; uint8_t v_isShared_1703_; uint8_t v_isSharedCheck_1707_; 
v___x_1696_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___closed__1);
v___x_1697_ = l_Lean_indentExpr(v_a_1694_);
v___x_1698_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1698_, 0, v___x_1696_);
lean_ctor_set(v___x_1698_, 1, v___x_1697_);
v___x_1699_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0___redArg(v___x_1698_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_);
v_a_1700_ = lean_ctor_get(v___x_1699_, 0);
v_isSharedCheck_1707_ = !lean_is_exclusive(v___x_1699_);
if (v_isSharedCheck_1707_ == 0)
{
v___x_1702_ = v___x_1699_;
v_isShared_1703_ = v_isSharedCheck_1707_;
goto v_resetjp_1701_;
}
else
{
lean_inc(v_a_1700_);
lean_dec(v___x_1699_);
v___x_1702_ = lean_box(0);
v_isShared_1703_ = v_isSharedCheck_1707_;
goto v_resetjp_1701_;
}
v_resetjp_1701_:
{
lean_object* v___x_1705_; 
if (v_isShared_1703_ == 0)
{
v___x_1705_ = v___x_1702_;
goto v_reusejp_1704_;
}
else
{
lean_object* v_reuseFailAlloc_1706_; 
v_reuseFailAlloc_1706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1706_, 0, v_a_1700_);
v___x_1705_ = v_reuseFailAlloc_1706_;
goto v_reusejp_1704_;
}
v_reusejp_1704_:
{
return v___x_1705_;
}
}
}
else
{
lean_object* v___x_1708_; 
v___x_1708_ = l_Lean_Meta_Sym_shareCommon(v_a_1694_, v_a_1685_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_);
return v___x_1708_;
}
}
else
{
return v___x_1693_;
}
}
else
{
lean_object* v___x_1709_; 
v___x_1709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1709_, 0, v_type_1684_);
return v___x_1709_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg___boxed(lean_object* v_type_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_){
_start:
{
lean_object* v_res_1718_; 
v_res_1718_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(v_type_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_);
lean_dec(v_a_1716_);
lean_dec_ref(v_a_1715_);
lean_dec(v_a_1714_);
lean_dec_ref(v_a_1713_);
lean_dec(v_a_1712_);
lean_dec_ref(v_a_1711_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall(lean_object* v_type_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_){
_start:
{
lean_object* v___x_1729_; 
v___x_1729_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(v_type_1719_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___boxed(lean_object* v_type_1730_, lean_object* v_a_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_){
_start:
{
lean_object* v_res_1740_; 
v_res_1740_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall(v_type_1730_, v_a_1731_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_, v_a_1737_, v_a_1738_);
lean_dec(v_a_1738_);
lean_dec_ref(v_a_1737_);
lean_dec(v_a_1736_);
lean_dec_ref(v_a_1735_);
lean_dec(v_a_1734_);
lean_dec_ref(v_a_1733_);
lean_dec(v_a_1732_);
lean_dec_ref(v_a_1731_);
return v_res_1740_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_isClean(lean_object* v_e_1741_, lean_object* v_ctx_1742_){
_start:
{
lean_object* v_cleanSuffix_1743_; lean_object* v___x_1744_; uint8_t v___x_1745_; 
v_cleanSuffix_1743_ = lean_ctor_get(v_ctx_1742_, 2);
v___x_1744_ = l_Lean_Expr_looseBVarRange(v_e_1741_);
v___x_1745_ = lean_nat_dec_le(v___x_1744_, v_cleanSuffix_1743_);
lean_dec(v___x_1744_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_isClean___boxed(lean_object* v_e_1746_, lean_object* v_ctx_1747_){
_start:
{
uint8_t v_res_1748_; lean_object* v_r_1749_; 
v_res_1748_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_isClean(v_e_1746_, v_ctx_1747_);
lean_dec_ref(v_ctx_1747_);
lean_dec_ref(v_e_1746_);
v_r_1749_ = lean_box(v_res_1748_);
return v_r_1749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback(lean_object* v_e_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_){
_start:
{
lean_object* v___x_1760_; 
v___x_1760_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_e_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_, v_a_1758_);
if (lean_ptr_tag(v___x_1760_) == 0)
{
lean_object* v_a_1761_; lean_object* v_keyedConfig_1762_; uint8_t v_trackZetaDelta_1763_; lean_object* v_zetaDeltaSet_1764_; lean_object* v_lctx_1765_; lean_object* v_localInstances_1766_; lean_object* v_defEqCtx_x3f_1767_; lean_object* v_synthPendingDepth_1768_; lean_object* v_customCanUnfoldPredicate_x3f_1769_; uint8_t v_univApprox_1770_; uint8_t v_inTypeClassResolution_1771_; uint8_t v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; 
v_a_1761_ = lean_ctor_get(v___x_1760_, 0);
lean_inc(v_a_1761_);
lean_dec_ref_known(v___x_1760_, 1);
v_keyedConfig_1762_ = lean_ctor_get(v_a_1755_, 0);
v_trackZetaDelta_1763_ = lean_ctor_get_uint8(v_a_1755_, sizeof(void*)*7);
v_zetaDeltaSet_1764_ = lean_ctor_get(v_a_1755_, 1);
v_lctx_1765_ = lean_ctor_get(v_a_1755_, 2);
v_localInstances_1766_ = lean_ctor_get(v_a_1755_, 3);
v_defEqCtx_x3f_1767_ = lean_ctor_get(v_a_1755_, 4);
v_synthPendingDepth_1768_ = lean_ctor_get(v_a_1755_, 5);
v_customCanUnfoldPredicate_x3f_1769_ = lean_ctor_get(v_a_1755_, 6);
v_univApprox_1770_ = lean_ctor_get_uint8(v_a_1755_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1771_ = lean_ctor_get_uint8(v_a_1755_, sizeof(void*)*7 + 2);
v___x_1772_ = 0;
lean_inc(v_customCanUnfoldPredicate_x3f_1769_);
lean_inc(v_synthPendingDepth_1768_);
lean_inc(v_defEqCtx_x3f_1767_);
lean_inc_ref(v_localInstances_1766_);
lean_inc_ref(v_lctx_1765_);
lean_inc(v_zetaDeltaSet_1764_);
lean_inc_ref(v_keyedConfig_1762_);
v___x_1773_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1773_, 0, v_keyedConfig_1762_);
lean_ctor_set(v___x_1773_, 1, v_zetaDeltaSet_1764_);
lean_ctor_set(v___x_1773_, 2, v_lctx_1765_);
lean_ctor_set(v___x_1773_, 3, v_localInstances_1766_);
lean_ctor_set(v___x_1773_, 4, v_defEqCtx_x3f_1767_);
lean_ctor_set(v___x_1773_, 5, v_synthPendingDepth_1768_);
lean_ctor_set(v___x_1773_, 6, v_customCanUnfoldPredicate_x3f_1769_);
lean_ctor_set_uint8(v___x_1773_, sizeof(void*)*7, v_trackZetaDelta_1763_);
lean_ctor_set_uint8(v___x_1773_, sizeof(void*)*7 + 1, v_univApprox_1770_);
lean_ctor_set_uint8(v___x_1773_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1771_);
lean_ctor_set_uint8(v___x_1773_, sizeof(void*)*7 + 3, v___x_1772_);
v___x_1774_ = lean_infer_type(v_a_1761_, v___x_1773_, v_a_1756_, v_a_1757_, v_a_1758_);
lean_dec_ref_known(v___x_1773_, 7);
if (lean_ptr_tag(v___x_1774_) == 0)
{
lean_object* v_a_1775_; lean_object* v___x_1776_; 
v_a_1775_ = lean_ctor_get(v___x_1774_, 0);
lean_inc(v_a_1775_);
lean_dec_ref_known(v___x_1774_, 1);
v___x_1776_ = l_Lean_Meta_Sym_shareCommon(v_a_1775_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_, v_a_1758_);
return v___x_1776_;
}
else
{
return v___x_1774_;
}
}
else
{
return v___x_1760_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback___boxed(lean_object* v_e_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_){
_start:
{
lean_object* v_res_1787_; 
v_res_1787_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback(v_e_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_1784_, v_a_1785_);
lean_dec(v_a_1785_);
lean_dec_ref(v_a_1784_);
lean_dec(v_a_1783_);
lean_dec_ref(v_a_1782_);
lean_dec(v_a_1781_);
lean_dec_ref(v_a_1780_);
lean_dec(v_a_1779_);
lean_dec_ref(v_a_1778_);
return v_res_1787_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1788_; 
v___x_1788_ = l_instMonadEIO___redArg();
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0(lean_object* v_msg_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_){
_start:
{
lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v_toApplicative_1805_; lean_object* v___x_1807_; uint8_t v_isShared_1808_; uint8_t v_isSharedCheck_1870_; 
v___x_1803_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0);
v___x_1804_ = l_StateRefT_x27_instMonad___redArg(v___x_1803_);
v_toApplicative_1805_ = lean_ctor_get(v___x_1804_, 0);
v_isSharedCheck_1870_ = !lean_is_exclusive(v___x_1804_);
if (v_isSharedCheck_1870_ == 0)
{
lean_object* v_unused_1871_; 
v_unused_1871_ = lean_ctor_get(v___x_1804_, 1);
lean_dec(v_unused_1871_);
v___x_1807_ = v___x_1804_;
v_isShared_1808_ = v_isSharedCheck_1870_;
goto v_resetjp_1806_;
}
else
{
lean_inc(v_toApplicative_1805_);
lean_dec(v___x_1804_);
v___x_1807_ = lean_box(0);
v_isShared_1808_ = v_isSharedCheck_1870_;
goto v_resetjp_1806_;
}
v_resetjp_1806_:
{
lean_object* v_toFunctor_1809_; lean_object* v_toSeq_1810_; lean_object* v_toSeqLeft_1811_; lean_object* v_toSeqRight_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1868_; 
v_toFunctor_1809_ = lean_ctor_get(v_toApplicative_1805_, 0);
v_toSeq_1810_ = lean_ctor_get(v_toApplicative_1805_, 2);
v_toSeqLeft_1811_ = lean_ctor_get(v_toApplicative_1805_, 3);
v_toSeqRight_1812_ = lean_ctor_get(v_toApplicative_1805_, 4);
v_isSharedCheck_1868_ = !lean_is_exclusive(v_toApplicative_1805_);
if (v_isSharedCheck_1868_ == 0)
{
lean_object* v_unused_1869_; 
v_unused_1869_ = lean_ctor_get(v_toApplicative_1805_, 1);
lean_dec(v_unused_1869_);
v___x_1814_ = v_toApplicative_1805_;
v_isShared_1815_ = v_isSharedCheck_1868_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_toSeqRight_1812_);
lean_inc(v_toSeqLeft_1811_);
lean_inc(v_toSeq_1810_);
lean_inc(v_toFunctor_1809_);
lean_dec(v_toApplicative_1805_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1868_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___f_1816_; lean_object* v___f_1817_; lean_object* v___f_1818_; lean_object* v___f_1819_; lean_object* v___x_1820_; lean_object* v___f_1821_; lean_object* v___f_1822_; lean_object* v___f_1823_; lean_object* v___x_1825_; 
v___f_1816_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__1));
v___f_1817_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1809_);
v___f_1818_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1818_, 0, v_toFunctor_1809_);
v___f_1819_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1819_, 0, v_toFunctor_1809_);
v___x_1820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1820_, 0, v___f_1818_);
lean_ctor_set(v___x_1820_, 1, v___f_1819_);
v___f_1821_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1821_, 0, v_toSeqRight_1812_);
v___f_1822_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1822_, 0, v_toSeqLeft_1811_);
v___f_1823_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1823_, 0, v_toSeq_1810_);
if (v_isShared_1815_ == 0)
{
lean_ctor_set(v___x_1814_, 4, v___f_1821_);
lean_ctor_set(v___x_1814_, 3, v___f_1822_);
lean_ctor_set(v___x_1814_, 2, v___f_1823_);
lean_ctor_set(v___x_1814_, 1, v___f_1816_);
lean_ctor_set(v___x_1814_, 0, v___x_1820_);
v___x_1825_ = v___x_1814_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v___x_1820_);
lean_ctor_set(v_reuseFailAlloc_1867_, 1, v___f_1816_);
lean_ctor_set(v_reuseFailAlloc_1867_, 2, v___f_1823_);
lean_ctor_set(v_reuseFailAlloc_1867_, 3, v___f_1822_);
lean_ctor_set(v_reuseFailAlloc_1867_, 4, v___f_1821_);
v___x_1825_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
lean_object* v___x_1827_; 
if (v_isShared_1808_ == 0)
{
lean_ctor_set(v___x_1807_, 1, v___f_1817_);
lean_ctor_set(v___x_1807_, 0, v___x_1825_);
v___x_1827_ = v___x_1807_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v___x_1825_);
lean_ctor_set(v_reuseFailAlloc_1866_, 1, v___f_1817_);
v___x_1827_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
lean_object* v___x_1828_; lean_object* v_toApplicative_1829_; lean_object* v___x_1831_; uint8_t v_isShared_1832_; uint8_t v_isSharedCheck_1864_; 
v___x_1828_ = l_StateRefT_x27_instMonad___redArg(v___x_1827_);
v_toApplicative_1829_ = lean_ctor_get(v___x_1828_, 0);
v_isSharedCheck_1864_ = !lean_is_exclusive(v___x_1828_);
if (v_isSharedCheck_1864_ == 0)
{
lean_object* v_unused_1865_; 
v_unused_1865_ = lean_ctor_get(v___x_1828_, 1);
lean_dec(v_unused_1865_);
v___x_1831_ = v___x_1828_;
v_isShared_1832_ = v_isSharedCheck_1864_;
goto v_resetjp_1830_;
}
else
{
lean_inc(v_toApplicative_1829_);
lean_dec(v___x_1828_);
v___x_1831_ = lean_box(0);
v_isShared_1832_ = v_isSharedCheck_1864_;
goto v_resetjp_1830_;
}
v_resetjp_1830_:
{
lean_object* v_toFunctor_1833_; lean_object* v_toSeq_1834_; lean_object* v_toSeqLeft_1835_; lean_object* v_toSeqRight_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1862_; 
v_toFunctor_1833_ = lean_ctor_get(v_toApplicative_1829_, 0);
v_toSeq_1834_ = lean_ctor_get(v_toApplicative_1829_, 2);
v_toSeqLeft_1835_ = lean_ctor_get(v_toApplicative_1829_, 3);
v_toSeqRight_1836_ = lean_ctor_get(v_toApplicative_1829_, 4);
v_isSharedCheck_1862_ = !lean_is_exclusive(v_toApplicative_1829_);
if (v_isSharedCheck_1862_ == 0)
{
lean_object* v_unused_1863_; 
v_unused_1863_ = lean_ctor_get(v_toApplicative_1829_, 1);
lean_dec(v_unused_1863_);
v___x_1838_ = v_toApplicative_1829_;
v_isShared_1839_ = v_isSharedCheck_1862_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_toSeqRight_1836_);
lean_inc(v_toSeqLeft_1835_);
lean_inc(v_toSeq_1834_);
lean_inc(v_toFunctor_1833_);
lean_dec(v_toApplicative_1829_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1862_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___f_1840_; lean_object* v___f_1841_; lean_object* v___f_1842_; lean_object* v___f_1843_; lean_object* v___x_1844_; lean_object* v___f_1845_; lean_object* v___f_1846_; lean_object* v___f_1847_; lean_object* v___x_1849_; 
v___f_1840_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__3));
v___f_1841_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__4));
lean_inc_ref(v_toFunctor_1833_);
v___f_1842_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1842_, 0, v_toFunctor_1833_);
v___f_1843_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1843_, 0, v_toFunctor_1833_);
v___x_1844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1844_, 0, v___f_1842_);
lean_ctor_set(v___x_1844_, 1, v___f_1843_);
v___f_1845_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1845_, 0, v_toSeqRight_1836_);
v___f_1846_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1846_, 0, v_toSeqLeft_1835_);
v___f_1847_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1847_, 0, v_toSeq_1834_);
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 4, v___f_1845_);
lean_ctor_set(v___x_1838_, 3, v___f_1846_);
lean_ctor_set(v___x_1838_, 2, v___f_1847_);
lean_ctor_set(v___x_1838_, 1, v___f_1840_);
lean_ctor_set(v___x_1838_, 0, v___x_1844_);
v___x_1849_ = v___x_1838_;
goto v_reusejp_1848_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v___x_1844_);
lean_ctor_set(v_reuseFailAlloc_1861_, 1, v___f_1840_);
lean_ctor_set(v_reuseFailAlloc_1861_, 2, v___f_1847_);
lean_ctor_set(v_reuseFailAlloc_1861_, 3, v___f_1846_);
lean_ctor_set(v_reuseFailAlloc_1861_, 4, v___f_1845_);
v___x_1849_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1848_;
}
v_reusejp_1848_:
{
lean_object* v___x_1851_; 
if (v_isShared_1832_ == 0)
{
lean_ctor_set(v___x_1831_, 1, v___f_1841_);
lean_ctor_set(v___x_1831_, 0, v___x_1849_);
v___x_1851_ = v___x_1831_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v___x_1849_);
lean_ctor_set(v_reuseFailAlloc_1860_, 1, v___f_1841_);
v___x_1851_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___f_1857_; lean_object* v___x_10377__overap_1858_; lean_object* v___x_1859_; 
v___x_1852_ = l_StateRefT_x27_instMonad___redArg(v___x_1851_);
v___x_1853_ = l_ReaderT_instMonad___redArg(v___x_1852_);
v___x_1854_ = l_StateRefT_x27_instMonad___redArg(v___x_1853_);
v___x_1855_ = l_Lean_instInhabitedExpr;
v___x_1856_ = l_instInhabitedOfMonad___redArg(v___x_1854_, v___x_1855_);
v___f_1857_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1857_, 0, v___x_1856_);
v___x_10377__overap_1858_ = lean_panic_fn_borrowed(v___f_1857_, v_msg_1793_);
lean_dec_ref(v___f_1857_);
lean_inc(v___y_1801_);
lean_inc_ref(v___y_1800_);
lean_inc(v___y_1799_);
lean_inc_ref(v___y_1798_);
lean_inc(v___y_1797_);
lean_inc_ref(v___y_1796_);
lean_inc(v___y_1795_);
lean_inc_ref(v___y_1794_);
v___x_1859_ = lean_apply_9(v___x_10377__overap_1858_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_, lean_box(0));
return v___x_1859_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___boxed(lean_object* v_msg_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_){
_start:
{
lean_object* v_res_1882_; 
v_res_1882_ = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0(v_msg_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
lean_dec(v___y_1880_);
lean_dec_ref(v___y_1879_);
lean_dec(v___y_1878_);
lean_dec_ref(v___y_1877_);
lean_dec(v___y_1876_);
lean_dec_ref(v___y_1875_);
lean_dec(v___y_1874_);
lean_dec_ref(v___y_1873_);
return v_res_1882_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2(void){
_start:
{
lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1885_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_1886_ = lean_unsigned_to_nat(44u);
v___x_1887_ = lean_unsigned_to_nat(367u);
v___x_1888_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__1));
v___x_1889_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0));
v___x_1890_ = l_mkPanicMessageWithDecl(v___x_1889_, v___x_1888_, v___x_1887_, v___x_1886_, v___x_1885_);
return v___x_1890_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(lean_object* v_e_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_){
_start:
{
lean_object* v_type_1902_; lean_object* v___y_1903_; uint8_t v___x_1921_; 
v___x_1921_ = l_Lean_Expr_hasLooseBVars(v_e_1891_);
if (v___x_1921_ == 0)
{
lean_object* v___x_1922_; 
v___x_1922_ = l_Lean_Meta_Sym_inferType(v_e_1891_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
return v___x_1922_;
}
else
{
lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___y_1926_; lean_object* v_types_1930_; lean_object* v___x_1931_; 
v___x_1923_ = l_Lean_instInhabitedExpr;
v___x_1924_ = lean_st_ref_get(v_a_1893_);
v_types_1930_ = lean_ctor_get(v___x_1924_, 1);
lean_inc_ref(v_types_1930_);
lean_dec(v___x_1924_);
v___x_1931_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_types_1930_, v_e_1891_);
lean_dec_ref(v_types_1930_);
if (lean_obj_tag(v___x_1931_) == 1)
{
lean_object* v_val_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1939_; 
lean_dec_ref(v_e_1891_);
v_val_1932_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1939_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1934_ = v___x_1931_;
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_val_1932_);
lean_dec(v___x_1931_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1937_; 
if (v_isShared_1935_ == 0)
{
lean_ctor_set_tag(v___x_1934_, 0);
v___x_1937_ = v___x_1934_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v_val_1932_);
v___x_1937_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
return v___x_1937_;
}
}
}
else
{
lean_dec(v___x_1931_);
switch(lean_ptr_tag(v_e_1891_))
{
case 0:
{
lean_object* v_xs_1940_; lean_object* v_deBruijnIndex_1941_; lean_object* v_size_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; uint8_t v___x_1946_; 
v_xs_1940_ = lean_ctor_get(v_a_1892_, 0);
v_deBruijnIndex_1941_ = lean_ctor_get(v_e_1891_, 0);
v_size_1942_ = lean_ctor_get(v_xs_1940_, 2);
v___x_1943_ = lean_nat_sub(v_size_1942_, v_deBruijnIndex_1941_);
v___x_1944_ = lean_unsigned_to_nat(1u);
v___x_1945_ = lean_nat_sub(v___x_1943_, v___x_1944_);
lean_dec(v___x_1943_);
v___x_1946_ = lean_nat_dec_lt(v___x_1945_, v_size_1942_);
if (v___x_1946_ == 0)
{
lean_object* v___x_1947_; 
lean_dec(v___x_1945_);
v___x_1947_ = l_outOfBounds___redArg(v___x_1923_);
v___y_1926_ = v___x_1947_;
goto v___jp_1925_;
}
else
{
lean_object* v___x_1948_; 
v___x_1948_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1923_, v_xs_1940_, v___x_1945_);
lean_dec(v___x_1945_);
v___y_1926_ = v___x_1948_;
goto v___jp_1925_;
}
}
case 10:
{
lean_object* v_expr_1949_; lean_object* v___x_1950_; 
v_expr_1949_ = lean_ctor_get(v_e_1891_, 1);
lean_inc_ref(v_expr_1949_);
v___x_1950_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_expr_1949_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
if (lean_ptr_tag(v___x_1950_) == 0)
{
lean_object* v_a_1951_; 
v_a_1951_ = lean_ctor_get(v___x_1950_, 0);
lean_inc(v_a_1951_);
lean_dec_ref_known(v___x_1950_, 1);
v_type_1902_ = v_a_1951_;
v___y_1903_ = v_a_1893_;
goto v___jp_1901_;
}
else
{
lean_dec_ref_known(v_e_1891_, 2);
return v___x_1950_;
}
}
case 5:
{
lean_object* v_fn_1952_; lean_object* v_arg_1953_; lean_object* v___x_1954_; 
v_fn_1952_ = lean_ctor_get(v_e_1891_, 0);
v_arg_1953_ = lean_ctor_get(v_e_1891_, 1);
lean_inc_ref(v_fn_1952_);
v___x_1954_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_fn_1952_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
if (lean_ptr_tag(v___x_1954_) == 0)
{
lean_object* v_a_1955_; lean_object* v___x_1956_; 
v_a_1955_ = lean_ctor_get(v___x_1954_, 0);
lean_inc(v_a_1955_);
lean_dec_ref_known(v___x_1954_, 1);
v___x_1956_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(v_a_1955_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
if (lean_ptr_tag(v___x_1956_) == 0)
{
lean_object* v_a_1957_; 
v_a_1957_ = lean_ctor_get(v___x_1956_, 0);
lean_inc(v_a_1957_);
lean_dec_ref_known(v___x_1956_, 1);
if (lean_obj_tag(v_a_1957_) == 7)
{
lean_object* v_body_1958_; uint8_t v___x_1959_; 
v_body_1958_ = lean_ctor_get(v_a_1957_, 2);
lean_inc_ref(v_body_1958_);
lean_dec_ref_known(v_a_1957_, 3);
v___x_1959_ = l_Lean_Expr_hasLooseBVars(v_body_1958_);
if (v___x_1959_ == 0)
{
v_type_1902_ = v_body_1958_;
v___y_1903_ = v_a_1893_;
goto v___jp_1901_;
}
else
{
lean_object* v___x_1960_; 
lean_inc_ref(v_arg_1953_);
v___x_1960_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_arg_1953_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
if (lean_ptr_tag(v___x_1960_) == 0)
{
lean_object* v_a_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; 
v_a_1961_ = lean_ctor_get(v___x_1960_, 0);
lean_inc(v_a_1961_);
lean_dec_ref_known(v___x_1960_, 1);
v___x_1962_ = lean_expr_instantiate1(v_body_1958_, v_a_1961_);
lean_dec(v_a_1961_);
lean_dec_ref(v_body_1958_);
v___x_1963_ = l_Lean_Meta_Sym_shareCommonInc(v___x_1962_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
if (lean_ptr_tag(v___x_1963_) == 0)
{
lean_object* v_a_1964_; 
v_a_1964_ = lean_ctor_get(v___x_1963_, 0);
lean_inc(v_a_1964_);
lean_dec_ref_known(v___x_1963_, 1);
v_type_1902_ = v_a_1964_;
v___y_1903_ = v_a_1893_;
goto v___jp_1901_;
}
else
{
lean_dec_ref_known(v_e_1891_, 2);
return v___x_1963_;
}
}
else
{
lean_dec_ref(v_body_1958_);
lean_dec_ref_known(v_e_1891_, 2);
return v___x_1960_;
}
}
}
else
{
lean_object* v___x_1965_; lean_object* v___x_1966_; 
lean_dec(v_a_1957_);
v___x_1965_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__2);
v___x_1966_ = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0(v___x_1965_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
if (lean_ptr_tag(v___x_1966_) == 0)
{
lean_object* v_a_1967_; 
v_a_1967_ = lean_ctor_get(v___x_1966_, 0);
lean_inc(v_a_1967_);
lean_dec_ref_known(v___x_1966_, 1);
v_type_1902_ = v_a_1967_;
v___y_1903_ = v_a_1893_;
goto v___jp_1901_;
}
else
{
lean_dec_ref_known(v_e_1891_, 2);
return v___x_1966_;
}
}
}
else
{
lean_dec_ref_known(v_e_1891_, 2);
return v___x_1956_;
}
}
else
{
lean_dec_ref_known(v_e_1891_, 2);
return v___x_1954_;
}
}
default: 
{
lean_object* v___x_1968_; 
lean_inc_ref(v_e_1891_);
v___x_1968_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback(v_e_1891_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
if (lean_ptr_tag(v___x_1968_) == 0)
{
lean_object* v_a_1969_; 
v_a_1969_ = lean_ctor_get(v___x_1968_, 0);
lean_inc(v_a_1969_);
lean_dec_ref_known(v___x_1968_, 1);
v_type_1902_ = v_a_1969_;
v___y_1903_ = v_a_1893_;
goto v___jp_1901_;
}
else
{
lean_dec_ref(v_e_1891_);
return v___x_1968_;
}
}
}
}
v___jp_1925_:
{
lean_object* v_lctx_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; 
v_lctx_1927_ = lean_ctor_get(v_a_1896_, 2);
v___x_1928_ = l_Lean_LocalContext_getFVar_x21(v_lctx_1927_, v___y_1926_);
lean_dec_ref(v___y_1926_);
v___x_1929_ = l_Lean_LocalDecl_type(v___x_1928_);
lean_dec_ref(v___x_1928_);
v_type_1902_ = v___x_1929_;
v___y_1903_ = v_a_1893_;
goto v___jp_1901_;
}
}
v___jp_1901_:
{
lean_object* v___x_1904_; lean_object* v_visited_1905_; lean_object* v_types_1906_; lean_object* v_subst_1907_; lean_object* v_visitedClosed_1908_; lean_object* v_hasDepLetCache_1909_; lean_object* v_numConverted_1910_; lean_object* v___x_1912_; uint8_t v_isShared_1913_; uint8_t v_isSharedCheck_1920_; 
v___x_1904_ = lean_st_ref_take(v___y_1903_);
v_visited_1905_ = lean_ctor_get(v___x_1904_, 0);
v_types_1906_ = lean_ctor_get(v___x_1904_, 1);
v_subst_1907_ = lean_ctor_get(v___x_1904_, 2);
v_visitedClosed_1908_ = lean_ctor_get(v___x_1904_, 3);
v_hasDepLetCache_1909_ = lean_ctor_get(v___x_1904_, 4);
v_numConverted_1910_ = lean_ctor_get(v___x_1904_, 5);
v_isSharedCheck_1920_ = !lean_is_exclusive(v___x_1904_);
if (v_isSharedCheck_1920_ == 0)
{
v___x_1912_ = v___x_1904_;
v_isShared_1913_ = v_isSharedCheck_1920_;
goto v_resetjp_1911_;
}
else
{
lean_inc(v_numConverted_1910_);
lean_inc(v_hasDepLetCache_1909_);
lean_inc(v_visitedClosed_1908_);
lean_inc(v_subst_1907_);
lean_inc(v_types_1906_);
lean_inc(v_visited_1905_);
lean_dec(v___x_1904_);
v___x_1912_ = lean_box(0);
v_isShared_1913_ = v_isSharedCheck_1920_;
goto v_resetjp_1911_;
}
v_resetjp_1911_:
{
lean_object* v___x_1914_; lean_object* v___x_1916_; 
lean_inc_ref(v_type_1902_);
v___x_1914_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_types_1906_, v_e_1891_, v_type_1902_);
if (v_isShared_1913_ == 0)
{
lean_ctor_set(v___x_1912_, 1, v___x_1914_);
v___x_1916_ = v___x_1912_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v_visited_1905_);
lean_ctor_set(v_reuseFailAlloc_1919_, 1, v___x_1914_);
lean_ctor_set(v_reuseFailAlloc_1919_, 2, v_subst_1907_);
lean_ctor_set(v_reuseFailAlloc_1919_, 3, v_visitedClosed_1908_);
lean_ctor_set(v_reuseFailAlloc_1919_, 4, v_hasDepLetCache_1909_);
lean_ctor_set(v_reuseFailAlloc_1919_, 5, v_numConverted_1910_);
v___x_1916_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
lean_object* v___x_1917_; lean_object* v___x_1918_; 
v___x_1917_ = lean_st_ref_put(v___y_1903_, v___x_1916_);
v___x_1918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1918_, 0, v_type_1902_);
return v___x_1918_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___boxed(lean_object* v_e_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_){
_start:
{
lean_object* v_res_1980_; 
v_res_1980_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_e_1970_, v_a_1971_, v_a_1972_, v_a_1973_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_);
lean_dec(v_a_1978_);
lean_dec_ref(v_a_1977_);
lean_dec(v_a_1976_);
lean_dec_ref(v_a_1975_);
lean_dec(v_a_1974_);
lean_dec_ref(v_a_1973_);
lean_dec(v_a_1972_);
lean_dec_ref(v_a_1971_);
return v_res_1980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg(lean_object* v_fvarId_1981_, lean_object* v___y_1982_){
_start:
{
lean_object* v___x_1984_; lean_object* v___x_1985_; 
v___x_1984_ = l_Lean_Expr_fvar___override(v_fvarId_1981_);
v___x_1985_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1984_, v___y_1982_);
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg___boxed(lean_object* v_fvarId_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
lean_object* v_res_1989_; 
v_res_1989_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg(v_fvarId_1986_, v___y_1987_);
lean_dec(v___y_1987_);
return v_res_1989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1(lean_object* v_fvarId_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_){
_start:
{
lean_object* v___x_2000_; 
v___x_2000_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg(v_fvarId_1990_, v___y_1994_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___boxed(lean_object* v_fvarId_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_){
_start:
{
lean_object* v_res_2011_; 
v_res_2011_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1(v_fvarId_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_, v___y_2009_);
lean_dec(v___y_2009_);
lean_dec_ref(v___y_2008_);
lean_dec(v___y_2007_);
lean_dec_ref(v___y_2006_);
lean_dec(v___y_2005_);
lean_dec_ref(v___y_2004_);
lean_dec(v___y_2003_);
lean_dec_ref(v___y_2002_);
return v_res_2011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0(lean_object* v_x_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_){
_start:
{
lean_object* v___x_2022_; 
lean_inc(v___y_2016_);
lean_inc_ref(v___y_2015_);
lean_inc(v___y_2014_);
lean_inc_ref(v___y_2013_);
v___x_2022_ = lean_apply_9(v_x_2012_, v___y_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, lean_box(0));
return v___x_2022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0___boxed(lean_object* v_x_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_){
_start:
{
lean_object* v_res_2033_; 
v_res_2033_ = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0(v_x_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_);
lean_dec(v___y_2027_);
lean_dec_ref(v___y_2026_);
lean_dec(v___y_2025_);
lean_dec_ref(v___y_2024_);
return v_res_2033_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg(lean_object* v_lctx_2034_, lean_object* v_localInsts_2035_, lean_object* v_x_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_){
_start:
{
lean_object* v___f_2046_; lean_object* v___x_2047_; 
lean_inc(v___y_2040_);
lean_inc_ref(v___y_2039_);
lean_inc(v___y_2038_);
lean_inc_ref(v___y_2037_);
v___f_2046_ = lean_alloc_closure((void*)(l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_2046_, 0, v_x_2036_);
lean_closure_set(v___f_2046_, 1, v___y_2037_);
lean_closure_set(v___f_2046_, 2, v___y_2038_);
lean_closure_set(v___f_2046_, 3, v___y_2039_);
lean_closure_set(v___f_2046_, 4, v___y_2040_);
v___x_2047_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_2034_, v_localInsts_2035_, v___f_2046_, v___y_2041_, v___y_2042_, v___y_2043_, v___y_2044_);
if (lean_ptr_tag(v___x_2047_) == 0)
{
return v___x_2047_;
}
else
{
lean_object* v_a_2048_; lean_object* v___x_2050_; uint8_t v_isShared_2051_; uint8_t v_isSharedCheck_2055_; 
v_a_2048_ = lean_ctor_get(v___x_2047_, 0);
v_isSharedCheck_2055_ = !lean_is_exclusive(v___x_2047_);
if (v_isSharedCheck_2055_ == 0)
{
v___x_2050_ = v___x_2047_;
v_isShared_2051_ = v_isSharedCheck_2055_;
goto v_resetjp_2049_;
}
else
{
lean_inc(v_a_2048_);
lean_dec(v___x_2047_);
v___x_2050_ = lean_box(0);
v_isShared_2051_ = v_isSharedCheck_2055_;
goto v_resetjp_2049_;
}
v_resetjp_2049_:
{
lean_object* v___x_2053_; 
if (v_isShared_2051_ == 0)
{
v___x_2053_ = v___x_2050_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2054_; 
v_reuseFailAlloc_2054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2054_, 0, v_a_2048_);
v___x_2053_ = v_reuseFailAlloc_2054_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
return v___x_2053_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg___boxed(lean_object* v_lctx_2056_, lean_object* v_localInsts_2057_, lean_object* v_x_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_){
_start:
{
lean_object* v_res_2068_; 
v_res_2068_ = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg(v_lctx_2056_, v_localInsts_2057_, v_x_2058_, v___y_2059_, v___y_2060_, v___y_2061_, v___y_2062_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_);
lean_dec(v___y_2066_);
lean_dec_ref(v___y_2065_);
lean_dec(v___y_2064_);
lean_dec_ref(v___y_2063_);
lean_dec(v___y_2062_);
lean_dec_ref(v___y_2061_);
lean_dec(v___y_2060_);
lean_dec_ref(v___y_2059_);
return v_res_2068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2(lean_object* v_00_u03b1_2069_, lean_object* v_lctx_2070_, lean_object* v_localInsts_2071_, lean_object* v_x_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_){
_start:
{
lean_object* v___x_2082_; 
v___x_2082_ = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg(v_lctx_2070_, v_localInsts_2071_, v_x_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
return v___x_2082_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___boxed(lean_object* v_00_u03b1_2083_, lean_object* v_lctx_2084_, lean_object* v_localInsts_2085_, lean_object* v_x_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_){
_start:
{
lean_object* v_res_2096_; 
v_res_2096_ = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2(v_00_u03b1_2083_, v_lctx_2084_, v_localInsts_2085_, v_x_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_, v___y_2093_, v___y_2094_);
lean_dec(v___y_2094_);
lean_dec_ref(v___y_2093_);
lean_dec(v___y_2092_);
lean_dec_ref(v___y_2091_);
lean_dec(v___y_2090_);
lean_dec_ref(v___y_2089_);
lean_dec(v___y_2088_);
lean_dec_ref(v___y_2087_);
return v_res_2096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0(lean_object* v___y_2097_, lean_object* v_visited_2098_, lean_object* v_types_2099_, lean_object* v_subst_2100_, lean_object* v_a_x3f_2101_){
_start:
{
lean_object* v___x_2103_; lean_object* v_visitedClosed_2104_; lean_object* v_hasDepLetCache_2105_; lean_object* v_numConverted_2106_; lean_object* v___x_2108_; uint8_t v_isShared_2109_; uint8_t v_isSharedCheck_2116_; 
v___x_2103_ = lean_st_ref_take(v___y_2097_);
v_visitedClosed_2104_ = lean_ctor_get(v___x_2103_, 3);
v_hasDepLetCache_2105_ = lean_ctor_get(v___x_2103_, 4);
v_numConverted_2106_ = lean_ctor_get(v___x_2103_, 5);
v_isSharedCheck_2116_ = !lean_is_exclusive(v___x_2103_);
if (v_isSharedCheck_2116_ == 0)
{
lean_object* v_unused_2117_; lean_object* v_unused_2118_; lean_object* v_unused_2119_; 
v_unused_2117_ = lean_ctor_get(v___x_2103_, 2);
lean_dec(v_unused_2117_);
v_unused_2118_ = lean_ctor_get(v___x_2103_, 1);
lean_dec(v_unused_2118_);
v_unused_2119_ = lean_ctor_get(v___x_2103_, 0);
lean_dec(v_unused_2119_);
v___x_2108_ = v___x_2103_;
v_isShared_2109_ = v_isSharedCheck_2116_;
goto v_resetjp_2107_;
}
else
{
lean_inc(v_numConverted_2106_);
lean_inc(v_hasDepLetCache_2105_);
lean_inc(v_visitedClosed_2104_);
lean_dec(v___x_2103_);
v___x_2108_ = lean_box(0);
v_isShared_2109_ = v_isSharedCheck_2116_;
goto v_resetjp_2107_;
}
v_resetjp_2107_:
{
lean_object* v___x_2110_; lean_object* v___x_2112_; 
v___x_2110_ = lean_box(0);
if (v_isShared_2109_ == 0)
{
lean_ctor_set(v___x_2108_, 2, v_subst_2100_);
lean_ctor_set(v___x_2108_, 1, v_types_2099_);
lean_ctor_set(v___x_2108_, 0, v_visited_2098_);
v___x_2112_ = v___x_2108_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v_visited_2098_);
lean_ctor_set(v_reuseFailAlloc_2115_, 1, v_types_2099_);
lean_ctor_set(v_reuseFailAlloc_2115_, 2, v_subst_2100_);
lean_ctor_set(v_reuseFailAlloc_2115_, 3, v_visitedClosed_2104_);
lean_ctor_set(v_reuseFailAlloc_2115_, 4, v_hasDepLetCache_2105_);
lean_ctor_set(v_reuseFailAlloc_2115_, 5, v_numConverted_2106_);
v___x_2112_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
lean_object* v___x_2113_; lean_object* v___x_2114_; 
v___x_2113_ = lean_st_ref_put(v___y_2097_, v___x_2112_);
v___x_2114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2114_, 0, v___x_2110_);
return v___x_2114_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0___boxed(lean_object* v___y_2120_, lean_object* v_visited_2121_, lean_object* v_types_2122_, lean_object* v_subst_2123_, lean_object* v_a_x3f_2124_, lean_object* v___y_2125_){
_start:
{
lean_object* v_res_2126_; 
v_res_2126_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0(v___y_2120_, v_visited_2121_, v_types_2122_, v_subst_2123_, v_a_x3f_2124_);
lean_dec(v_a_x3f_2124_);
lean_dec(v___y_2120_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1(lean_object* v_k_2127_, lean_object* v_a_2128_, uint8_t v_tainted_2129_, uint8_t v_isCandidate_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_){
_start:
{
lean_object* v___y_2141_; lean_object* v_xs_2187_; lean_object* v_numCandidates_2188_; lean_object* v_cleanSuffix_2189_; lean_object* v___x_2191_; uint8_t v_isShared_2192_; uint8_t v_isSharedCheck_2208_; 
v_xs_2187_ = lean_ctor_get(v___y_2131_, 0);
v_numCandidates_2188_ = lean_ctor_get(v___y_2131_, 1);
v_cleanSuffix_2189_ = lean_ctor_get(v___y_2131_, 2);
v_isSharedCheck_2208_ = !lean_is_exclusive(v___y_2131_);
if (v_isSharedCheck_2208_ == 0)
{
v___x_2191_ = v___y_2131_;
v_isShared_2192_ = v_isSharedCheck_2208_;
goto v_resetjp_2190_;
}
else
{
lean_inc(v_cleanSuffix_2189_);
lean_inc(v_numCandidates_2188_);
lean_inc(v_xs_2187_);
lean_dec(v___y_2131_);
v___x_2191_ = lean_box(0);
v_isShared_2192_ = v_isSharedCheck_2208_;
goto v_resetjp_2190_;
}
v___jp_2140_:
{
lean_object* v___x_2142_; lean_object* v_visited_2143_; lean_object* v_types_2144_; lean_object* v_subst_2145_; lean_object* v_visitedClosed_2146_; lean_object* v_hasDepLetCache_2147_; lean_object* v_numConverted_2148_; lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2186_; 
v___x_2142_ = lean_st_ref_take(v___y_2132_);
v_visited_2143_ = lean_ctor_get(v___x_2142_, 0);
v_types_2144_ = lean_ctor_get(v___x_2142_, 1);
v_subst_2145_ = lean_ctor_get(v___x_2142_, 2);
v_visitedClosed_2146_ = lean_ctor_get(v___x_2142_, 3);
v_hasDepLetCache_2147_ = lean_ctor_get(v___x_2142_, 4);
v_numConverted_2148_ = lean_ctor_get(v___x_2142_, 5);
v_isSharedCheck_2186_ = !lean_is_exclusive(v___x_2142_);
if (v_isSharedCheck_2186_ == 0)
{
v___x_2150_ = v___x_2142_;
v_isShared_2151_ = v_isSharedCheck_2186_;
goto v_resetjp_2149_;
}
else
{
lean_inc(v_numConverted_2148_);
lean_inc(v_hasDepLetCache_2147_);
lean_inc(v_visitedClosed_2146_);
lean_inc(v_subst_2145_);
lean_inc(v_types_2144_);
lean_inc(v_visited_2143_);
lean_dec(v___x_2142_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2186_;
goto v_resetjp_2149_;
}
v_resetjp_2149_:
{
lean_object* v___x_2152_; lean_object* v___x_2154_; 
v___x_2152_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1);
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 2, v___x_2152_);
lean_ctor_set(v___x_2150_, 1, v___x_2152_);
lean_ctor_set(v___x_2150_, 0, v___x_2152_);
v___x_2154_ = v___x_2150_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v___x_2152_);
lean_ctor_set(v_reuseFailAlloc_2185_, 1, v___x_2152_);
lean_ctor_set(v_reuseFailAlloc_2185_, 2, v___x_2152_);
lean_ctor_set(v_reuseFailAlloc_2185_, 3, v_visitedClosed_2146_);
lean_ctor_set(v_reuseFailAlloc_2185_, 4, v_hasDepLetCache_2147_);
lean_ctor_set(v_reuseFailAlloc_2185_, 5, v_numConverted_2148_);
v___x_2154_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
lean_object* v___x_2155_; lean_object* v_r_2156_; 
v___x_2155_ = lean_st_ref_put(v___y_2132_, v___x_2154_);
lean_inc(v___y_2138_);
lean_inc_ref(v___y_2137_);
lean_inc(v___y_2136_);
lean_inc_ref(v___y_2135_);
lean_inc(v___y_2134_);
lean_inc_ref(v___y_2133_);
lean_inc(v___y_2132_);
v_r_2156_ = lean_apply_10(v_k_2127_, v_a_2128_, v___y_2141_, v___y_2132_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_, v___y_2137_, v___y_2138_, lean_box(0));
if (lean_ptr_tag(v_r_2156_) == 0)
{
lean_object* v_a_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2173_; 
v_a_2157_ = lean_ctor_get(v_r_2156_, 0);
v_isSharedCheck_2173_ = !lean_is_exclusive(v_r_2156_);
if (v_isSharedCheck_2173_ == 0)
{
v___x_2159_ = v_r_2156_;
v_isShared_2160_ = v_isSharedCheck_2173_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_a_2157_);
lean_dec(v_r_2156_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2173_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
lean_object* v___x_2162_; 
lean_inc(v_a_2157_);
if (v_isShared_2160_ == 0)
{
lean_ctor_set_tag(v___x_2159_, 1);
v___x_2162_ = v___x_2159_;
goto v_reusejp_2161_;
}
else
{
lean_object* v_reuseFailAlloc_2172_; 
v_reuseFailAlloc_2172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2172_, 0, v_a_2157_);
v___x_2162_ = v_reuseFailAlloc_2172_;
goto v_reusejp_2161_;
}
v_reusejp_2161_:
{
lean_object* v___x_2163_; lean_object* v___x_2165_; uint8_t v_isShared_2166_; uint8_t v_isSharedCheck_2170_; 
v___x_2163_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0(v___y_2132_, v_visited_2143_, v_types_2144_, v_subst_2145_, v___x_2162_);
lean_dec_ref(v___x_2162_);
v_isSharedCheck_2170_ = !lean_is_exclusive(v___x_2163_);
if (v_isSharedCheck_2170_ == 0)
{
lean_object* v_unused_2171_; 
v_unused_2171_ = lean_ctor_get(v___x_2163_, 0);
lean_dec(v_unused_2171_);
v___x_2165_ = v___x_2163_;
v_isShared_2166_ = v_isSharedCheck_2170_;
goto v_resetjp_2164_;
}
else
{
lean_dec(v___x_2163_);
v___x_2165_ = lean_box(0);
v_isShared_2166_ = v_isSharedCheck_2170_;
goto v_resetjp_2164_;
}
v_resetjp_2164_:
{
lean_object* v___x_2168_; 
if (v_isShared_2166_ == 0)
{
lean_ctor_set(v___x_2165_, 0, v_a_2157_);
v___x_2168_ = v___x_2165_;
goto v_reusejp_2167_;
}
else
{
lean_object* v_reuseFailAlloc_2169_; 
v_reuseFailAlloc_2169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2169_, 0, v_a_2157_);
v___x_2168_ = v_reuseFailAlloc_2169_;
goto v_reusejp_2167_;
}
v_reusejp_2167_:
{
return v___x_2168_;
}
}
}
}
}
else
{
lean_object* v_a_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2178_; uint8_t v_isShared_2179_; uint8_t v_isSharedCheck_2183_; 
v_a_2174_ = lean_ctor_get(v_r_2156_, 0);
lean_inc(v_a_2174_);
lean_dec_ref_known(v_r_2156_, 1);
v___x_2175_ = lean_box(0);
v___x_2176_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__0(v___y_2132_, v_visited_2143_, v_types_2144_, v_subst_2145_, v___x_2175_);
v_isSharedCheck_2183_ = !lean_is_exclusive(v___x_2176_);
if (v_isSharedCheck_2183_ == 0)
{
lean_object* v_unused_2184_; 
v_unused_2184_ = lean_ctor_get(v___x_2176_, 0);
lean_dec(v_unused_2184_);
v___x_2178_ = v___x_2176_;
v_isShared_2179_ = v_isSharedCheck_2183_;
goto v_resetjp_2177_;
}
else
{
lean_dec(v___x_2176_);
v___x_2178_ = lean_box(0);
v_isShared_2179_ = v_isSharedCheck_2183_;
goto v_resetjp_2177_;
}
v_resetjp_2177_:
{
lean_object* v___x_2181_; 
if (v_isShared_2179_ == 0)
{
lean_ctor_set_tag(v___x_2178_, 1);
lean_ctor_set(v___x_2178_, 0, v_a_2174_);
v___x_2181_ = v___x_2178_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2182_; 
v_reuseFailAlloc_2182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2182_, 0, v_a_2174_);
v___x_2181_ = v_reuseFailAlloc_2182_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
return v___x_2181_;
}
}
}
}
}
}
v_resetjp_2190_:
{
lean_object* v___x_2193_; lean_object* v___y_2195_; 
lean_inc_ref(v_a_2128_);
v___x_2193_ = l_Lean_PersistentArray_push___redArg(v_xs_2187_, v_a_2128_);
if (v_isCandidate_2130_ == 0)
{
lean_object* v___x_2206_; 
v___x_2206_ = lean_unsigned_to_nat(0u);
v___y_2195_ = v___x_2206_;
goto v___jp_2194_;
}
else
{
lean_object* v___x_2207_; 
v___x_2207_ = lean_unsigned_to_nat(1u);
v___y_2195_ = v___x_2207_;
goto v___jp_2194_;
}
v___jp_2194_:
{
lean_object* v___x_2196_; 
v___x_2196_ = lean_nat_add(v_numCandidates_2188_, v___y_2195_);
lean_dec(v_numCandidates_2188_);
if (v_tainted_2129_ == 0)
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2200_; 
v___x_2197_ = lean_unsigned_to_nat(1u);
v___x_2198_ = lean_nat_add(v_cleanSuffix_2189_, v___x_2197_);
lean_dec(v_cleanSuffix_2189_);
if (v_isShared_2192_ == 0)
{
lean_ctor_set(v___x_2191_, 2, v___x_2198_);
lean_ctor_set(v___x_2191_, 1, v___x_2196_);
lean_ctor_set(v___x_2191_, 0, v___x_2193_);
v___x_2200_ = v___x_2191_;
goto v_reusejp_2199_;
}
else
{
lean_object* v_reuseFailAlloc_2201_; 
v_reuseFailAlloc_2201_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2201_, 0, v___x_2193_);
lean_ctor_set(v_reuseFailAlloc_2201_, 1, v___x_2196_);
lean_ctor_set(v_reuseFailAlloc_2201_, 2, v___x_2198_);
v___x_2200_ = v_reuseFailAlloc_2201_;
goto v_reusejp_2199_;
}
v_reusejp_2199_:
{
v___y_2141_ = v___x_2200_;
goto v___jp_2140_;
}
}
else
{
lean_object* v___x_2202_; lean_object* v___x_2204_; 
lean_dec(v_cleanSuffix_2189_);
v___x_2202_ = lean_unsigned_to_nat(0u);
if (v_isShared_2192_ == 0)
{
lean_ctor_set(v___x_2191_, 2, v___x_2202_);
lean_ctor_set(v___x_2191_, 1, v___x_2196_);
lean_ctor_set(v___x_2191_, 0, v___x_2193_);
v___x_2204_ = v___x_2191_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2205_; 
v_reuseFailAlloc_2205_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2205_, 0, v___x_2193_);
lean_ctor_set(v_reuseFailAlloc_2205_, 1, v___x_2196_);
lean_ctor_set(v_reuseFailAlloc_2205_, 2, v___x_2202_);
v___x_2204_ = v_reuseFailAlloc_2205_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
v___y_2141_ = v___x_2204_;
goto v___jp_2140_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1___boxed(lean_object* v_k_2209_, lean_object* v_a_2210_, lean_object* v_tainted_2211_, lean_object* v_isCandidate_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_){
_start:
{
uint8_t v_tainted_boxed_2222_; uint8_t v_isCandidate_boxed_2223_; lean_object* v_res_2224_; 
v_tainted_boxed_2222_ = lean_unbox(v_tainted_2211_);
v_isCandidate_boxed_2223_ = lean_unbox(v_isCandidate_2212_);
v_res_2224_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1(v_k_2209_, v_a_2210_, v_tainted_boxed_2222_, v_isCandidate_boxed_2223_, v___y_2213_, v___y_2214_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_);
lean_dec(v___y_2220_);
lean_dec_ref(v___y_2219_);
lean_dec(v___y_2218_);
lean_dec_ref(v___y_2217_);
lean_dec(v___y_2216_);
lean_dec_ref(v___y_2215_);
lean_dec(v___y_2214_);
return v_res_2224_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg(lean_object* v___y_2225_){
_start:
{
lean_object* v___x_2227_; lean_object* v_ngen_2228_; lean_object* v_namePrefix_2229_; lean_object* v_idx_2230_; lean_object* v___x_2232_; uint8_t v_isShared_2233_; uint8_t v_isSharedCheck_2260_; 
v___x_2227_ = lean_st_ref_get(v___y_2225_);
v_ngen_2228_ = lean_ctor_get(v___x_2227_, 2);
lean_inc_ref(v_ngen_2228_);
lean_dec(v___x_2227_);
v_namePrefix_2229_ = lean_ctor_get(v_ngen_2228_, 0);
v_idx_2230_ = lean_ctor_get(v_ngen_2228_, 1);
v_isSharedCheck_2260_ = !lean_is_exclusive(v_ngen_2228_);
if (v_isSharedCheck_2260_ == 0)
{
v___x_2232_ = v_ngen_2228_;
v_isShared_2233_ = v_isSharedCheck_2260_;
goto v_resetjp_2231_;
}
else
{
lean_inc(v_idx_2230_);
lean_inc(v_namePrefix_2229_);
lean_dec(v_ngen_2228_);
v___x_2232_ = lean_box(0);
v_isShared_2233_ = v_isSharedCheck_2260_;
goto v_resetjp_2231_;
}
v_resetjp_2231_:
{
lean_object* v_r_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2238_; 
lean_inc(v_idx_2230_);
lean_inc(v_namePrefix_2229_);
v_r_2234_ = l_Lean_Name_num___override(v_namePrefix_2229_, v_idx_2230_);
v___x_2235_ = lean_unsigned_to_nat(1u);
v___x_2236_ = lean_nat_add(v_idx_2230_, v___x_2235_);
lean_dec(v_idx_2230_);
if (v_isShared_2233_ == 0)
{
lean_ctor_set(v___x_2232_, 1, v___x_2236_);
v___x_2238_ = v___x_2232_;
goto v_reusejp_2237_;
}
else
{
lean_object* v_reuseFailAlloc_2259_; 
v_reuseFailAlloc_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2259_, 0, v_namePrefix_2229_);
lean_ctor_set(v_reuseFailAlloc_2259_, 1, v___x_2236_);
v___x_2238_ = v_reuseFailAlloc_2259_;
goto v_reusejp_2237_;
}
v_reusejp_2237_:
{
lean_object* v___x_2239_; lean_object* v_env_2240_; lean_object* v_nextMacroScope_2241_; lean_object* v_auxDeclNGen_2242_; lean_object* v_traceState_2243_; lean_object* v_cache_2244_; lean_object* v_recordedDeps_2245_; lean_object* v_messages_2246_; lean_object* v_infoState_2247_; lean_object* v_snapshotTasks_2248_; lean_object* v___x_2250_; uint8_t v_isShared_2251_; uint8_t v_isSharedCheck_2257_; 
v___x_2239_ = lean_st_ref_take(v___y_2225_);
v_env_2240_ = lean_ctor_get(v___x_2239_, 0);
v_nextMacroScope_2241_ = lean_ctor_get(v___x_2239_, 1);
v_auxDeclNGen_2242_ = lean_ctor_get(v___x_2239_, 3);
v_traceState_2243_ = lean_ctor_get(v___x_2239_, 4);
v_cache_2244_ = lean_ctor_get(v___x_2239_, 5);
v_recordedDeps_2245_ = lean_ctor_get(v___x_2239_, 6);
v_messages_2246_ = lean_ctor_get(v___x_2239_, 7);
v_infoState_2247_ = lean_ctor_get(v___x_2239_, 8);
v_snapshotTasks_2248_ = lean_ctor_get(v___x_2239_, 9);
v_isSharedCheck_2257_ = !lean_is_exclusive(v___x_2239_);
if (v_isSharedCheck_2257_ == 0)
{
lean_object* v_unused_2258_; 
v_unused_2258_ = lean_ctor_get(v___x_2239_, 2);
lean_dec(v_unused_2258_);
v___x_2250_ = v___x_2239_;
v_isShared_2251_ = v_isSharedCheck_2257_;
goto v_resetjp_2249_;
}
else
{
lean_inc(v_snapshotTasks_2248_);
lean_inc(v_infoState_2247_);
lean_inc(v_messages_2246_);
lean_inc(v_recordedDeps_2245_);
lean_inc(v_cache_2244_);
lean_inc(v_traceState_2243_);
lean_inc(v_auxDeclNGen_2242_);
lean_inc(v_nextMacroScope_2241_);
lean_inc(v_env_2240_);
lean_dec(v___x_2239_);
v___x_2250_ = lean_box(0);
v_isShared_2251_ = v_isSharedCheck_2257_;
goto v_resetjp_2249_;
}
v_resetjp_2249_:
{
lean_object* v___x_2253_; 
if (v_isShared_2251_ == 0)
{
lean_ctor_set(v___x_2250_, 2, v___x_2238_);
v___x_2253_ = v___x_2250_;
goto v_reusejp_2252_;
}
else
{
lean_object* v_reuseFailAlloc_2256_; 
v_reuseFailAlloc_2256_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2256_, 0, v_env_2240_);
lean_ctor_set(v_reuseFailAlloc_2256_, 1, v_nextMacroScope_2241_);
lean_ctor_set(v_reuseFailAlloc_2256_, 2, v___x_2238_);
lean_ctor_set(v_reuseFailAlloc_2256_, 3, v_auxDeclNGen_2242_);
lean_ctor_set(v_reuseFailAlloc_2256_, 4, v_traceState_2243_);
lean_ctor_set(v_reuseFailAlloc_2256_, 5, v_cache_2244_);
lean_ctor_set(v_reuseFailAlloc_2256_, 6, v_recordedDeps_2245_);
lean_ctor_set(v_reuseFailAlloc_2256_, 7, v_messages_2246_);
lean_ctor_set(v_reuseFailAlloc_2256_, 8, v_infoState_2247_);
lean_ctor_set(v_reuseFailAlloc_2256_, 9, v_snapshotTasks_2248_);
v___x_2253_ = v_reuseFailAlloc_2256_;
goto v_reusejp_2252_;
}
v_reusejp_2252_:
{
lean_object* v___x_2254_; lean_object* v___x_2255_; 
v___x_2254_ = lean_st_ref_put(v___y_2225_, v___x_2253_);
v___x_2255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2255_, 0, v_r_2234_);
return v___x_2255_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg___boxed(lean_object* v___y_2261_, lean_object* v___y_2262_){
_start:
{
lean_object* v_res_2263_; 
v_res_2263_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg(v___y_2261_);
lean_dec(v___y_2261_);
return v_res_2263_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0(lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_){
_start:
{
lean_object* v___x_2273_; lean_object* v_a_2274_; lean_object* v___x_2276_; uint8_t v_isShared_2277_; uint8_t v_isSharedCheck_2281_; 
v___x_2273_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg(v___y_2271_);
v_a_2274_ = lean_ctor_get(v___x_2273_, 0);
v_isSharedCheck_2281_ = !lean_is_exclusive(v___x_2273_);
if (v_isSharedCheck_2281_ == 0)
{
v___x_2276_ = v___x_2273_;
v_isShared_2277_ = v_isSharedCheck_2281_;
goto v_resetjp_2275_;
}
else
{
lean_inc(v_a_2274_);
lean_dec(v___x_2273_);
v___x_2276_ = lean_box(0);
v_isShared_2277_ = v_isSharedCheck_2281_;
goto v_resetjp_2275_;
}
v_resetjp_2275_:
{
lean_object* v___x_2279_; 
if (v_isShared_2277_ == 0)
{
v___x_2279_ = v___x_2276_;
goto v_reusejp_2278_;
}
else
{
lean_object* v_reuseFailAlloc_2280_; 
v_reuseFailAlloc_2280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2280_, 0, v_a_2274_);
v___x_2279_ = v_reuseFailAlloc_2280_;
goto v_reusejp_2278_;
}
v_reusejp_2278_:
{
return v___x_2279_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0___boxed(lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_){
_start:
{
lean_object* v_res_2291_; 
v_res_2291_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0(v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_);
lean_dec(v___y_2289_);
lean_dec_ref(v___y_2288_);
lean_dec(v___y_2287_);
lean_dec_ref(v___y_2286_);
lean_dec(v___y_2285_);
lean_dec_ref(v___y_2284_);
lean_dec(v___y_2283_);
lean_dec_ref(v___y_2282_);
return v_res_2291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(lean_object* v_n_2294_, lean_object* v_type_2295_, lean_object* v_value_x3f_2296_, uint8_t v_tainted_2297_, uint8_t v_isCandidate_2298_, lean_object* v_k_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_){
_start:
{
lean_object* v___x_2309_; 
v___x_2309_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0(v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_);
if (lean_ptr_tag(v___x_2309_) == 0)
{
lean_object* v_a_2310_; lean_object* v___x_2311_; 
v_a_2310_ = lean_ctor_get(v___x_2309_, 0);
lean_inc_n(v_a_2310_, 2);
lean_dec_ref_known(v___x_2309_, 1);
v___x_2311_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__1___redArg(v_a_2310_, v_a_2303_);
if (lean_ptr_tag(v___x_2311_) == 0)
{
lean_object* v_a_2312_; lean_object* v_lctx_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___f_2316_; lean_object* v___y_2318_; 
v_a_2312_ = lean_ctor_get(v___x_2311_, 0);
lean_inc(v_a_2312_);
lean_dec_ref_known(v___x_2311_, 1);
v_lctx_2313_ = lean_ctor_get(v_a_2304_, 2);
v___x_2314_ = lean_box(v_tainted_2297_);
v___x_2315_ = lean_box(v_isCandidate_2298_);
v___f_2316_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___lam__1___boxed), 13, 4);
lean_closure_set(v___f_2316_, 0, v_k_2299_);
lean_closure_set(v___f_2316_, 1, v_a_2312_);
lean_closure_set(v___f_2316_, 2, v___x_2314_);
lean_closure_set(v___f_2316_, 3, v___x_2315_);
if (!lean_is_scalar(v_value_x3f_2296_))
{
lean_object* v_val_2324_; lean_object* v_fst_2325_; lean_object* v_snd_2326_; uint8_t v___x_2327_; uint8_t v___x_2328_; lean_object* v___x_2329_; 
v_val_2324_ = lean_ctor_get(v_value_x3f_2296_, 0);
lean_inc(v_val_2324_);
lean_dec_ref_known(v_value_x3f_2296_, 1);
v_fst_2325_ = lean_ctor_get(v_val_2324_, 0);
lean_inc(v_fst_2325_);
v_snd_2326_ = lean_ctor_get(v_val_2324_, 1);
lean_inc(v_snd_2326_);
lean_dec(v_val_2324_);
v___x_2327_ = 0;
v___x_2328_ = lean_unbox(v_snd_2326_);
lean_dec(v_snd_2326_);
lean_inc_ref(v_lctx_2313_);
v___x_2329_ = l_Lean_LocalContext_mkLetDecl(v_lctx_2313_, v_a_2310_, v_n_2294_, v_type_2295_, v_fst_2325_, v___x_2328_, v___x_2327_);
v___y_2318_ = v___x_2329_;
goto v___jp_2317_;
}
else
{
uint8_t v___x_2321_; uint8_t v___x_2322_; lean_object* v___x_2323_; 
v___x_2321_ = 0;
v___x_2322_ = 0;
lean_inc_ref(v_lctx_2313_);
v___x_2323_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_2313_, v_a_2310_, v_n_2294_, v_type_2295_, v___x_2321_, v___x_2322_);
v___y_2318_ = v___x_2323_;
goto v___jp_2317_;
}
v___jp_2317_:
{
lean_object* v___x_2319_; lean_object* v___x_2320_; 
v___x_2319_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___closed__0));
v___x_2320_ = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__2___redArg(v___y_2318_, v___x_2319_, v___f_2316_, v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_);
return v___x_2320_;
}
}
else
{
lean_object* v_a_2330_; lean_object* v___x_2332_; uint8_t v_isShared_2333_; uint8_t v_isSharedCheck_2337_; 
lean_dec(v_a_2310_);
lean_dec_ref(v_k_2299_);
lean_dec(v_value_x3f_2296_);
lean_dec_ref(v_type_2295_);
lean_dec(v_n_2294_);
v_a_2330_ = lean_ctor_get(v___x_2311_, 0);
v_isSharedCheck_2337_ = !lean_is_exclusive(v___x_2311_);
if (v_isSharedCheck_2337_ == 0)
{
v___x_2332_ = v___x_2311_;
v_isShared_2333_ = v_isSharedCheck_2337_;
goto v_resetjp_2331_;
}
else
{
lean_inc(v_a_2330_);
lean_dec(v___x_2311_);
v___x_2332_ = lean_box(0);
v_isShared_2333_ = v_isSharedCheck_2337_;
goto v_resetjp_2331_;
}
v_resetjp_2331_:
{
lean_object* v___x_2335_; 
if (v_isShared_2333_ == 0)
{
v___x_2335_ = v___x_2332_;
goto v_reusejp_2334_;
}
else
{
lean_object* v_reuseFailAlloc_2336_; 
v_reuseFailAlloc_2336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2336_, 0, v_a_2330_);
v___x_2335_ = v_reuseFailAlloc_2336_;
goto v_reusejp_2334_;
}
v_reusejp_2334_:
{
return v___x_2335_;
}
}
}
}
else
{
lean_object* v_a_2338_; lean_object* v___x_2340_; uint8_t v_isShared_2341_; uint8_t v_isSharedCheck_2345_; 
lean_dec_ref(v_k_2299_);
lean_dec(v_value_x3f_2296_);
lean_dec_ref(v_type_2295_);
lean_dec(v_n_2294_);
v_a_2338_ = lean_ctor_get(v___x_2309_, 0);
v_isSharedCheck_2345_ = !lean_is_exclusive(v___x_2309_);
if (v_isSharedCheck_2345_ == 0)
{
v___x_2340_ = v___x_2309_;
v_isShared_2341_ = v_isSharedCheck_2345_;
goto v_resetjp_2339_;
}
else
{
lean_inc(v_a_2338_);
lean_dec(v___x_2309_);
v___x_2340_ = lean_box(0);
v_isShared_2341_ = v_isSharedCheck_2345_;
goto v_resetjp_2339_;
}
v_resetjp_2339_:
{
lean_object* v___x_2343_; 
if (v_isShared_2341_ == 0)
{
v___x_2343_ = v___x_2340_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v_a_2338_);
v___x_2343_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
return v___x_2343_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___boxed(lean_object* v_n_2346_, lean_object* v_type_2347_, lean_object* v_value_x3f_2348_, lean_object* v_tainted_2349_, lean_object* v_isCandidate_2350_, lean_object* v_k_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_){
_start:
{
uint8_t v_tainted_boxed_2361_; uint8_t v_isCandidate_boxed_2362_; lean_object* v_res_2363_; 
v_tainted_boxed_2361_ = lean_unbox(v_tainted_2349_);
v_isCandidate_boxed_2362_ = lean_unbox(v_isCandidate_2350_);
v_res_2363_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_n_2346_, v_type_2347_, v_value_x3f_2348_, v_tainted_boxed_2361_, v_isCandidate_boxed_2362_, v_k_2351_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_, v_a_2358_, v_a_2359_);
lean_dec(v_a_2359_);
lean_dec_ref(v_a_2358_);
lean_dec(v_a_2357_);
lean_dec_ref(v_a_2356_);
lean_dec(v_a_2355_);
lean_dec_ref(v_a_2354_);
lean_dec(v_a_2353_);
lean_dec_ref(v_a_2352_);
return v_res_2363_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder(lean_object* v_00_u03b1_2364_, lean_object* v_n_2365_, lean_object* v_type_2366_, lean_object* v_value_x3f_2367_, uint8_t v_tainted_2368_, uint8_t v_isCandidate_2369_, lean_object* v_k_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_, lean_object* v_a_2378_){
_start:
{
lean_object* v___x_2380_; 
v___x_2380_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_n_2365_, v_type_2366_, v_value_x3f_2367_, v_tainted_2368_, v_isCandidate_2369_, v_k_2370_, v_a_2371_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_);
return v___x_2380_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___boxed(lean_object* v_00_u03b1_2381_, lean_object* v_n_2382_, lean_object* v_type_2383_, lean_object* v_value_x3f_2384_, lean_object* v_tainted_2385_, lean_object* v_isCandidate_2386_, lean_object* v_k_2387_, lean_object* v_a_2388_, lean_object* v_a_2389_, lean_object* v_a_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_, lean_object* v_a_2393_, lean_object* v_a_2394_, lean_object* v_a_2395_, lean_object* v_a_2396_){
_start:
{
uint8_t v_tainted_boxed_2397_; uint8_t v_isCandidate_boxed_2398_; lean_object* v_res_2399_; 
v_tainted_boxed_2397_ = lean_unbox(v_tainted_2385_);
v_isCandidate_boxed_2398_ = lean_unbox(v_isCandidate_2386_);
v_res_2399_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder(v_00_u03b1_2381_, v_n_2382_, v_type_2383_, v_value_x3f_2384_, v_tainted_boxed_2397_, v_isCandidate_boxed_2398_, v_k_2387_, v_a_2388_, v_a_2389_, v_a_2390_, v_a_2391_, v_a_2392_, v_a_2393_, v_a_2394_, v_a_2395_);
lean_dec(v_a_2395_);
lean_dec_ref(v_a_2394_);
lean_dec(v_a_2393_);
lean_dec_ref(v_a_2392_);
lean_dec(v_a_2391_);
lean_dec_ref(v_a_2390_);
lean_dec(v_a_2389_);
lean_dec_ref(v_a_2388_);
return v_res_2399_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0(lean_object* v___y_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_){
_start:
{
lean_object* v___x_2409_; 
v___x_2409_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___redArg(v___y_2407_);
return v___x_2409_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0___boxed(lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_){
_start:
{
lean_object* v_res_2419_; 
v_res_2419_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder_spec__0_spec__0(v___y_2410_, v___y_2411_, v___y_2412_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_, v___y_2417_);
lean_dec(v___y_2417_);
lean_dec_ref(v___y_2416_);
lean_dec(v___y_2415_);
lean_dec_ref(v___y_2414_);
lean_dec(v___y_2413_);
lean_dec_ref(v___y_2412_);
lean_dec(v___y_2411_);
lean_dec_ref(v___y_2410_);
return v_res_2419_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0(lean_object* v_msg_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_){
_start:
{
lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v_toApplicative_2432_; lean_object* v___x_2434_; uint8_t v_isShared_2435_; uint8_t v_isSharedCheck_2497_; 
v___x_2430_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__0);
v___x_2431_ = l_StateRefT_x27_instMonad___redArg(v___x_2430_);
v_toApplicative_2432_ = lean_ctor_get(v___x_2431_, 0);
v_isSharedCheck_2497_ = !lean_is_exclusive(v___x_2431_);
if (v_isSharedCheck_2497_ == 0)
{
lean_object* v_unused_2498_; 
v_unused_2498_ = lean_ctor_get(v___x_2431_, 1);
lean_dec(v_unused_2498_);
v___x_2434_ = v___x_2431_;
v_isShared_2435_ = v_isSharedCheck_2497_;
goto v_resetjp_2433_;
}
else
{
lean_inc(v_toApplicative_2432_);
lean_dec(v___x_2431_);
v___x_2434_ = lean_box(0);
v_isShared_2435_ = v_isSharedCheck_2497_;
goto v_resetjp_2433_;
}
v_resetjp_2433_:
{
lean_object* v_toFunctor_2436_; lean_object* v_toSeq_2437_; lean_object* v_toSeqLeft_2438_; lean_object* v_toSeqRight_2439_; lean_object* v___x_2441_; uint8_t v_isShared_2442_; uint8_t v_isSharedCheck_2495_; 
v_toFunctor_2436_ = lean_ctor_get(v_toApplicative_2432_, 0);
v_toSeq_2437_ = lean_ctor_get(v_toApplicative_2432_, 2);
v_toSeqLeft_2438_ = lean_ctor_get(v_toApplicative_2432_, 3);
v_toSeqRight_2439_ = lean_ctor_get(v_toApplicative_2432_, 4);
v_isSharedCheck_2495_ = !lean_is_exclusive(v_toApplicative_2432_);
if (v_isSharedCheck_2495_ == 0)
{
lean_object* v_unused_2496_; 
v_unused_2496_ = lean_ctor_get(v_toApplicative_2432_, 1);
lean_dec(v_unused_2496_);
v___x_2441_ = v_toApplicative_2432_;
v_isShared_2442_ = v_isSharedCheck_2495_;
goto v_resetjp_2440_;
}
else
{
lean_inc(v_toSeqRight_2439_);
lean_inc(v_toSeqLeft_2438_);
lean_inc(v_toSeq_2437_);
lean_inc(v_toFunctor_2436_);
lean_dec(v_toApplicative_2432_);
v___x_2441_ = lean_box(0);
v_isShared_2442_ = v_isSharedCheck_2495_;
goto v_resetjp_2440_;
}
v_resetjp_2440_:
{
lean_object* v___f_2443_; lean_object* v___f_2444_; lean_object* v___f_2445_; lean_object* v___f_2446_; lean_object* v___x_2447_; lean_object* v___f_2448_; lean_object* v___f_2449_; lean_object* v___f_2450_; lean_object* v___x_2452_; 
v___f_2443_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__1));
v___f_2444_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__2));
lean_inc_ref(v_toFunctor_2436_);
v___f_2445_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2445_, 0, v_toFunctor_2436_);
v___f_2446_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2446_, 0, v_toFunctor_2436_);
v___x_2447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2447_, 0, v___f_2445_);
lean_ctor_set(v___x_2447_, 1, v___f_2446_);
v___f_2448_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2448_, 0, v_toSeqRight_2439_);
v___f_2449_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2449_, 0, v_toSeqLeft_2438_);
v___f_2450_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2450_, 0, v_toSeq_2437_);
if (v_isShared_2442_ == 0)
{
lean_ctor_set(v___x_2441_, 4, v___f_2448_);
lean_ctor_set(v___x_2441_, 3, v___f_2449_);
lean_ctor_set(v___x_2441_, 2, v___f_2450_);
lean_ctor_set(v___x_2441_, 1, v___f_2443_);
lean_ctor_set(v___x_2441_, 0, v___x_2447_);
v___x_2452_ = v___x_2441_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2494_; 
v_reuseFailAlloc_2494_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2494_, 0, v___x_2447_);
lean_ctor_set(v_reuseFailAlloc_2494_, 1, v___f_2443_);
lean_ctor_set(v_reuseFailAlloc_2494_, 2, v___f_2450_);
lean_ctor_set(v_reuseFailAlloc_2494_, 3, v___f_2449_);
lean_ctor_set(v_reuseFailAlloc_2494_, 4, v___f_2448_);
v___x_2452_ = v_reuseFailAlloc_2494_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
lean_object* v___x_2454_; 
if (v_isShared_2435_ == 0)
{
lean_ctor_set(v___x_2434_, 1, v___f_2444_);
lean_ctor_set(v___x_2434_, 0, v___x_2452_);
v___x_2454_ = v___x_2434_;
goto v_reusejp_2453_;
}
else
{
lean_object* v_reuseFailAlloc_2493_; 
v_reuseFailAlloc_2493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2493_, 0, v___x_2452_);
lean_ctor_set(v_reuseFailAlloc_2493_, 1, v___f_2444_);
v___x_2454_ = v_reuseFailAlloc_2493_;
goto v_reusejp_2453_;
}
v_reusejp_2453_:
{
lean_object* v___x_2455_; lean_object* v_toApplicative_2456_; lean_object* v___x_2458_; uint8_t v_isShared_2459_; uint8_t v_isSharedCheck_2491_; 
v___x_2455_ = l_StateRefT_x27_instMonad___redArg(v___x_2454_);
v_toApplicative_2456_ = lean_ctor_get(v___x_2455_, 0);
v_isSharedCheck_2491_ = !lean_is_exclusive(v___x_2455_);
if (v_isSharedCheck_2491_ == 0)
{
lean_object* v_unused_2492_; 
v_unused_2492_ = lean_ctor_get(v___x_2455_, 1);
lean_dec(v_unused_2492_);
v___x_2458_ = v___x_2455_;
v_isShared_2459_ = v_isSharedCheck_2491_;
goto v_resetjp_2457_;
}
else
{
lean_inc(v_toApplicative_2456_);
lean_dec(v___x_2455_);
v___x_2458_ = lean_box(0);
v_isShared_2459_ = v_isSharedCheck_2491_;
goto v_resetjp_2457_;
}
v_resetjp_2457_:
{
lean_object* v_toFunctor_2460_; lean_object* v_toSeq_2461_; lean_object* v_toSeqLeft_2462_; lean_object* v_toSeqRight_2463_; lean_object* v___x_2465_; uint8_t v_isShared_2466_; uint8_t v_isSharedCheck_2489_; 
v_toFunctor_2460_ = lean_ctor_get(v_toApplicative_2456_, 0);
v_toSeq_2461_ = lean_ctor_get(v_toApplicative_2456_, 2);
v_toSeqLeft_2462_ = lean_ctor_get(v_toApplicative_2456_, 3);
v_toSeqRight_2463_ = lean_ctor_get(v_toApplicative_2456_, 4);
v_isSharedCheck_2489_ = !lean_is_exclusive(v_toApplicative_2456_);
if (v_isSharedCheck_2489_ == 0)
{
lean_object* v_unused_2490_; 
v_unused_2490_ = lean_ctor_get(v_toApplicative_2456_, 1);
lean_dec(v_unused_2490_);
v___x_2465_ = v_toApplicative_2456_;
v_isShared_2466_ = v_isSharedCheck_2489_;
goto v_resetjp_2464_;
}
else
{
lean_inc(v_toSeqRight_2463_);
lean_inc(v_toSeqLeft_2462_);
lean_inc(v_toSeq_2461_);
lean_inc(v_toFunctor_2460_);
lean_dec(v_toApplicative_2456_);
v___x_2465_ = lean_box(0);
v_isShared_2466_ = v_isSharedCheck_2489_;
goto v_resetjp_2464_;
}
v_resetjp_2464_:
{
lean_object* v___f_2467_; lean_object* v___f_2468_; lean_object* v___f_2469_; lean_object* v___f_2470_; lean_object* v___x_2471_; lean_object* v___f_2472_; lean_object* v___f_2473_; lean_object* v___f_2474_; lean_object* v___x_2476_; 
v___f_2467_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__3));
v___f_2468_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0___closed__4));
lean_inc_ref(v_toFunctor_2460_);
v___f_2469_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2469_, 0, v_toFunctor_2460_);
v___f_2470_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2470_, 0, v_toFunctor_2460_);
v___x_2471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___f_2469_);
lean_ctor_set(v___x_2471_, 1, v___f_2470_);
v___f_2472_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2472_, 0, v_toSeqRight_2463_);
v___f_2473_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2473_, 0, v_toSeqLeft_2462_);
v___f_2474_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2474_, 0, v_toSeq_2461_);
if (v_isShared_2466_ == 0)
{
lean_ctor_set(v___x_2465_, 4, v___f_2472_);
lean_ctor_set(v___x_2465_, 3, v___f_2473_);
lean_ctor_set(v___x_2465_, 2, v___f_2474_);
lean_ctor_set(v___x_2465_, 1, v___f_2467_);
lean_ctor_set(v___x_2465_, 0, v___x_2471_);
v___x_2476_ = v___x_2465_;
goto v_reusejp_2475_;
}
else
{
lean_object* v_reuseFailAlloc_2488_; 
v_reuseFailAlloc_2488_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2488_, 0, v___x_2471_);
lean_ctor_set(v_reuseFailAlloc_2488_, 1, v___f_2467_);
lean_ctor_set(v_reuseFailAlloc_2488_, 2, v___f_2474_);
lean_ctor_set(v_reuseFailAlloc_2488_, 3, v___f_2473_);
lean_ctor_set(v_reuseFailAlloc_2488_, 4, v___f_2472_);
v___x_2476_ = v_reuseFailAlloc_2488_;
goto v_reusejp_2475_;
}
v_reusejp_2475_:
{
lean_object* v___x_2478_; 
if (v_isShared_2459_ == 0)
{
lean_ctor_set(v___x_2458_, 1, v___f_2468_);
lean_ctor_set(v___x_2458_, 0, v___x_2476_);
v___x_2478_ = v___x_2458_;
goto v_reusejp_2477_;
}
else
{
lean_object* v_reuseFailAlloc_2487_; 
v_reuseFailAlloc_2487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2487_, 0, v___x_2476_);
lean_ctor_set(v_reuseFailAlloc_2487_, 1, v___f_2468_);
v___x_2478_ = v_reuseFailAlloc_2487_;
goto v_reusejp_2477_;
}
v_reusejp_2477_:
{
lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___f_2484_; lean_object* v___x_4902__overap_2485_; lean_object* v___x_2486_; 
v___x_2479_ = l_StateRefT_x27_instMonad___redArg(v___x_2478_);
v___x_2480_ = l_ReaderT_instMonad___redArg(v___x_2479_);
v___x_2481_ = l_StateRefT_x27_instMonad___redArg(v___x_2480_);
v___x_2482_ = lean_box(0);
v___x_2483_ = l_instInhabitedOfMonad___redArg(v___x_2481_, v___x_2482_);
v___f_2484_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2484_, 0, v___x_2483_);
v___x_4902__overap_2485_ = lean_panic_fn_borrowed(v___f_2484_, v_msg_2420_);
lean_dec_ref(v___f_2484_);
lean_inc(v___y_2428_);
lean_inc_ref(v___y_2427_);
lean_inc(v___y_2426_);
lean_inc_ref(v___y_2425_);
lean_inc(v___y_2424_);
lean_inc_ref(v___y_2423_);
lean_inc(v___y_2422_);
lean_inc_ref(v___y_2421_);
v___x_2486_ = lean_apply_9(v___x_4902__overap_2485_, v___y_2421_, v___y_2422_, v___y_2423_, v___y_2424_, v___y_2425_, v___y_2426_, v___y_2427_, v___y_2428_, lean_box(0));
return v___x_2486_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0___boxed(lean_object* v_msg_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_){
_start:
{
lean_object* v_res_2509_; 
v_res_2509_ = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0(v_msg_2499_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_);
lean_dec(v___y_2507_);
lean_dec_ref(v___y_2506_);
lean_dec(v___y_2505_);
lean_dec_ref(v___y_2504_);
lean_dec(v___y_2503_);
lean_dec_ref(v___y_2502_);
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
return v_res_2509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0___boxed(lean_object* v_body_2510_, lean_object* v_body_2511_, lean_object* v_x_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_){
_start:
{
lean_object* v_res_2522_; 
v_res_2522_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0(v_body_2510_, v_body_2511_, v_x_2512_, v___y_2513_, v___y_2514_, v___y_2515_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_, v___y_2520_);
lean_dec(v___y_2520_);
lean_dec_ref(v___y_2519_);
lean_dec(v___y_2518_);
lean_dec_ref(v___y_2517_);
lean_dec(v___y_2516_);
lean_dec_ref(v___y_2515_);
lean_dec(v___y_2514_);
lean_dec_ref(v___y_2513_);
lean_dec_ref(v_x_2512_);
return v_res_2522_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1(void){
_start:
{
lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; 
v___x_2524_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_2525_ = lean_unsigned_to_nat(42u);
v___x_2526_ = lean_unsigned_to_nat(340u);
v___x_2527_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__0));
v___x_2528_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0));
v___x_2529_ = l_mkPanicMessageWithDecl(v___x_2528_, v___x_2527_, v___x_2526_, v___x_2525_, v___x_2524_);
return v___x_2529_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(lean_object* v_e_2530_, lean_object* v_expected_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_){
_start:
{
if (lean_ptr_tag(v_e_2530_) == 6)
{
lean_object* v_binderName_2541_; lean_object* v_binderType_2542_; lean_object* v_body_2543_; lean_object* v___x_2544_; 
v_binderName_2541_ = lean_ctor_get(v_e_2530_, 0);
lean_inc(v_binderName_2541_);
v_binderType_2542_ = lean_ctor_get(v_e_2530_, 1);
lean_inc_ref(v_binderType_2542_);
v_body_2543_ = lean_ctor_get(v_e_2530_, 2);
lean_inc_ref(v_body_2543_);
lean_dec_ref_known(v_e_2530_, 3);
v___x_2544_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(v_expected_2531_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_);
if (lean_ptr_tag(v___x_2544_) == 0)
{
lean_object* v_a_2545_; 
v_a_2545_ = lean_ctor_get(v___x_2544_, 0);
lean_inc(v_a_2545_);
lean_dec_ref_known(v___x_2544_, 1);
if (lean_obj_tag(v_a_2545_) == 7)
{
lean_object* v_binderType_2546_; lean_object* v_body_2547_; lean_object* v___f_2548_; lean_object* v___x_2549_; 
v_binderType_2546_ = lean_ctor_get(v_a_2545_, 1);
lean_inc_ref(v_binderType_2546_);
v_body_2547_ = lean_ctor_get(v_a_2545_, 2);
lean_inc_ref(v_body_2547_);
lean_dec_ref_known(v_a_2545_, 3);
v___f_2548_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0___boxed), 12, 2);
lean_closure_set(v___f_2548_, 0, v_body_2547_);
lean_closure_set(v___f_2548_, 1, v_body_2543_);
lean_inc_ref(v_binderType_2542_);
v___x_2549_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_binderType_2542_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_);
if (lean_ptr_tag(v___x_2549_) == 0)
{
lean_object* v_a_2550_; lean_object* v___x_2551_; 
v_a_2550_ = lean_ctor_get(v___x_2549_, 0);
lean_inc_n(v_a_2550_, 2);
lean_dec_ref_known(v___x_2549_, 1);
v___x_2551_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(v_a_2550_, v_binderType_2546_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_);
if (lean_ptr_tag(v___x_2551_) == 0)
{
lean_object* v_cleanSuffix_2552_; lean_object* v___x_2553_; uint8_t v___y_2555_; lean_object* v___x_2558_; uint8_t v___x_2559_; 
lean_dec_ref_known(v___x_2551_, 1);
v_cleanSuffix_2552_ = lean_ctor_get(v_a_2532_, 2);
v___x_2553_ = lean_box(0);
v___x_2558_ = l_Lean_Expr_looseBVarRange(v_binderType_2542_);
lean_dec_ref(v_binderType_2542_);
v___x_2559_ = lean_nat_dec_le(v___x_2558_, v_cleanSuffix_2552_);
lean_dec(v___x_2558_);
if (v___x_2559_ == 0)
{
uint8_t v___x_2560_; 
v___x_2560_ = 1;
v___y_2555_ = v___x_2560_;
goto v___jp_2554_;
}
else
{
uint8_t v___x_2561_; 
v___x_2561_ = 0;
v___y_2555_ = v___x_2561_;
goto v___jp_2554_;
}
v___jp_2554_:
{
uint8_t v___x_2556_; lean_object* v___x_2557_; 
v___x_2556_ = 0;
v___x_2557_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_binderName_2541_, v_a_2550_, v___x_2553_, v___y_2555_, v___x_2556_, v___f_2548_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_);
return v___x_2557_;
}
}
else
{
lean_dec(v_a_2550_);
lean_dec_ref(v___f_2548_);
lean_dec_ref(v_binderType_2542_);
lean_dec(v_binderName_2541_);
return v___x_2551_;
}
}
else
{
lean_object* v_a_2562_; lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2569_; 
lean_dec_ref(v___f_2548_);
lean_dec_ref(v_binderType_2546_);
lean_dec_ref(v_binderType_2542_);
lean_dec(v_binderName_2541_);
v_a_2562_ = lean_ctor_get(v___x_2549_, 0);
v_isSharedCheck_2569_ = !lean_is_exclusive(v___x_2549_);
if (v_isSharedCheck_2569_ == 0)
{
v___x_2564_ = v___x_2549_;
v_isShared_2565_ = v_isSharedCheck_2569_;
goto v_resetjp_2563_;
}
else
{
lean_inc(v_a_2562_);
lean_dec(v___x_2549_);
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
else
{
lean_object* v___x_2570_; lean_object* v___x_2571_; 
lean_dec(v_a_2545_);
lean_dec_ref(v_body_2543_);
lean_dec_ref(v_binderType_2542_);
lean_dec(v_binderName_2541_);
v___x_2570_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___closed__1);
v___x_2571_ = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0(v___x_2570_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_);
return v___x_2571_;
}
}
else
{
lean_object* v_a_2572_; lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2579_; 
lean_dec_ref(v_body_2543_);
lean_dec_ref(v_binderType_2542_);
lean_dec(v_binderName_2541_);
v_a_2572_ = lean_ctor_get(v___x_2544_, 0);
v_isSharedCheck_2579_ = !lean_is_exclusive(v___x_2544_);
if (v_isSharedCheck_2579_ == 0)
{
v___x_2574_ = v___x_2544_;
v_isShared_2575_ = v_isSharedCheck_2579_;
goto v_resetjp_2573_;
}
else
{
lean_inc(v_a_2572_);
lean_dec(v___x_2544_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2579_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v___x_2577_; 
if (v_isShared_2575_ == 0)
{
v___x_2577_ = v___x_2574_;
goto v_reusejp_2576_;
}
else
{
lean_object* v_reuseFailAlloc_2578_; 
v_reuseFailAlloc_2578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2578_, 0, v_a_2572_);
v___x_2577_ = v_reuseFailAlloc_2578_;
goto v_reusejp_2576_;
}
v_reusejp_2576_:
{
return v___x_2577_;
}
}
}
}
else
{
lean_object* v___x_2580_; 
v___x_2580_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_e_2530_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_);
if (lean_ptr_tag(v___x_2580_) == 0)
{
lean_object* v_a_2581_; lean_object* v___x_2582_; 
v_a_2581_ = lean_ctor_get(v___x_2580_, 0);
lean_inc(v_a_2581_);
lean_dec_ref_known(v___x_2580_, 1);
v___x_2582_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(v_a_2581_, v_expected_2531_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_);
return v___x_2582_;
}
else
{
lean_object* v_a_2583_; lean_object* v___x_2585_; uint8_t v_isShared_2586_; uint8_t v_isSharedCheck_2590_; 
lean_dec_ref(v_expected_2531_);
v_a_2583_ = lean_ctor_get(v___x_2580_, 0);
v_isSharedCheck_2590_ = !lean_is_exclusive(v___x_2580_);
if (v_isSharedCheck_2590_ == 0)
{
v___x_2585_ = v___x_2580_;
v_isShared_2586_ = v_isSharedCheck_2590_;
goto v_resetjp_2584_;
}
else
{
lean_inc(v_a_2583_);
lean_dec(v___x_2580_);
v___x_2585_ = lean_box(0);
v_isShared_2586_ = v_isSharedCheck_2590_;
goto v_resetjp_2584_;
}
v_resetjp_2584_:
{
lean_object* v___x_2588_; 
if (v_isShared_2586_ == 0)
{
v___x_2588_ = v___x_2585_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2589_; 
v_reuseFailAlloc_2589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2589_, 0, v_a_2583_);
v___x_2588_ = v_reuseFailAlloc_2589_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
return v___x_2588_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___lam__0(lean_object* v_body_2591_, lean_object* v_body_2592_, lean_object* v_x_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_){
_start:
{
uint8_t v___x_2603_; 
v___x_2603_ = l_Lean_Expr_hasLooseBVars(v_body_2591_);
if (v___x_2603_ == 0)
{
lean_object* v___x_2604_; 
v___x_2604_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(v_body_2592_, v_body_2591_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_);
return v___x_2604_;
}
else
{
lean_object* v___x_2605_; lean_object* v___x_2606_; 
v___x_2605_ = lean_expr_instantiate1(v_body_2591_, v_x_2593_);
lean_dec_ref(v_body_2591_);
v___x_2606_ = l_Lean_Meta_Sym_shareCommonInc(v___x_2605_, v___y_2596_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_);
if (lean_ptr_tag(v___x_2606_) == 0)
{
lean_object* v_a_2607_; lean_object* v___x_2608_; 
v_a_2607_ = lean_ctor_get(v___x_2606_, 0);
lean_inc(v_a_2607_);
lean_dec_ref_known(v___x_2606_, 1);
v___x_2608_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(v_body_2592_, v_a_2607_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_);
return v___x_2608_;
}
else
{
lean_object* v_a_2609_; lean_object* v___x_2611_; uint8_t v_isShared_2612_; uint8_t v_isSharedCheck_2616_; 
lean_dec_ref(v_body_2592_);
v_a_2609_ = lean_ctor_get(v___x_2606_, 0);
v_isSharedCheck_2616_ = !lean_is_exclusive(v___x_2606_);
if (v_isSharedCheck_2616_ == 0)
{
v___x_2611_ = v___x_2606_;
v_isShared_2612_ = v_isSharedCheck_2616_;
goto v_resetjp_2610_;
}
else
{
lean_inc(v_a_2609_);
lean_dec(v___x_2606_);
v___x_2611_ = lean_box(0);
v_isShared_2612_ = v_isSharedCheck_2616_;
goto v_resetjp_2610_;
}
v_resetjp_2610_:
{
lean_object* v___x_2614_; 
if (v_isShared_2612_ == 0)
{
v___x_2614_ = v___x_2611_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v_a_2609_);
v___x_2614_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
return v___x_2614_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun___boxed(lean_object* v_e_2617_, lean_object* v_expected_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_){
_start:
{
lean_object* v_res_2628_; 
v_res_2628_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(v_e_2617_, v_expected_2618_, v_a_2619_, v_a_2620_, v_a_2621_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_, v_a_2626_);
lean_dec(v_a_2626_);
lean_dec_ref(v_a_2625_);
lean_dec(v_a_2624_);
lean_dec_ref(v_a_2623_);
lean_dec(v_a_2622_);
lean_dec_ref(v_a_2621_);
lean_dec(v_a_2620_);
lean_dec_ref(v_a_2619_);
return v_res_2628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(lean_object* v_t_2629_, lean_object* v_tf_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_){
_start:
{
lean_object* v_numCandidates_2640_; lean_object* v_cleanSuffix_2641_; lean_object* v___x_2642_; uint8_t v___x_2643_; 
v_numCandidates_2640_ = lean_ctor_get(v_a_2631_, 1);
v_cleanSuffix_2641_ = lean_ctor_get(v_a_2631_, 2);
v___x_2642_ = lean_unsigned_to_nat(0u);
v___x_2643_ = lean_nat_dec_lt(v___x_2642_, v_numCandidates_2640_);
if (v___x_2643_ == 0)
{
lean_dec_ref(v_tf_2630_);
goto v___jp_2637_;
}
else
{
lean_object* v___x_2644_; uint8_t v___x_2645_; 
v___x_2644_ = l_Lean_Expr_looseBVarRange(v_t_2629_);
v___x_2645_ = lean_nat_dec_le(v___x_2644_, v_cleanSuffix_2641_);
lean_dec(v___x_2644_);
if (v___x_2645_ == 0)
{
lean_object* v___x_2646_; lean_object* v___x_2647_; 
v___x_2646_ = lean_box(0);
v___x_2647_ = l_Lean_Meta_getLevel(v_tf_2630_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_);
if (lean_ptr_tag(v___x_2647_) == 0)
{
lean_object* v___x_2649_; uint8_t v_isShared_2650_; uint8_t v_isSharedCheck_2654_; 
v_isSharedCheck_2654_ = !lean_is_exclusive(v___x_2647_);
if (v_isSharedCheck_2654_ == 0)
{
lean_object* v_unused_2655_; 
v_unused_2655_ = lean_ctor_get(v___x_2647_, 0);
lean_dec(v_unused_2655_);
v___x_2649_ = v___x_2647_;
v_isShared_2650_ = v_isSharedCheck_2654_;
goto v_resetjp_2648_;
}
else
{
lean_dec(v___x_2647_);
v___x_2649_ = lean_box(0);
v_isShared_2650_ = v_isSharedCheck_2654_;
goto v_resetjp_2648_;
}
v_resetjp_2648_:
{
lean_object* v___x_2652_; 
if (v_isShared_2650_ == 0)
{
lean_ctor_set(v___x_2649_, 0, v___x_2646_);
v___x_2652_ = v___x_2649_;
goto v_reusejp_2651_;
}
else
{
lean_object* v_reuseFailAlloc_2653_; 
v_reuseFailAlloc_2653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2653_, 0, v___x_2646_);
v___x_2652_ = v_reuseFailAlloc_2653_;
goto v_reusejp_2651_;
}
v_reusejp_2651_:
{
return v___x_2652_;
}
}
}
else
{
lean_object* v_a_2656_; lean_object* v___x_2658_; uint8_t v_isShared_2659_; uint8_t v_isSharedCheck_2663_; 
v_a_2656_ = lean_ctor_get(v___x_2647_, 0);
v_isSharedCheck_2663_ = !lean_is_exclusive(v___x_2647_);
if (v_isSharedCheck_2663_ == 0)
{
v___x_2658_ = v___x_2647_;
v_isShared_2659_ = v_isSharedCheck_2663_;
goto v_resetjp_2657_;
}
else
{
lean_inc(v_a_2656_);
lean_dec(v___x_2647_);
v___x_2658_ = lean_box(0);
v_isShared_2659_ = v_isSharedCheck_2663_;
goto v_resetjp_2657_;
}
v_resetjp_2657_:
{
lean_object* v___x_2661_; 
if (v_isShared_2659_ == 0)
{
v___x_2661_ = v___x_2658_;
goto v_reusejp_2660_;
}
else
{
lean_object* v_reuseFailAlloc_2662_; 
v_reuseFailAlloc_2662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2662_, 0, v_a_2656_);
v___x_2661_ = v_reuseFailAlloc_2662_;
goto v_reusejp_2660_;
}
v_reusejp_2660_:
{
return v___x_2661_;
}
}
}
}
else
{
lean_dec_ref(v_tf_2630_);
goto v___jp_2637_;
}
}
v___jp_2637_:
{
lean_object* v___x_2638_; lean_object* v___x_2639_; 
v___x_2638_ = lean_box(0);
v___x_2639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2638_);
return v___x_2639_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg___boxed(lean_object* v_t_2664_, lean_object* v_tf_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_){
_start:
{
lean_object* v_res_2672_; 
v_res_2672_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(v_t_2664_, v_tf_2665_, v_a_2666_, v_a_2667_, v_a_2668_, v_a_2669_, v_a_2670_);
lean_dec(v_a_2670_);
lean_dec_ref(v_a_2669_);
lean_dec(v_a_2668_);
lean_dec_ref(v_a_2667_);
lean_dec_ref(v_a_2666_);
lean_dec_ref(v_t_2664_);
return v_res_2672_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain(lean_object* v_t_2673_, lean_object* v_tf_2674_, lean_object* v_a_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_, lean_object* v_a_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_, lean_object* v_a_2681_, lean_object* v_a_2682_){
_start:
{
lean_object* v___x_2684_; 
v___x_2684_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(v_t_2673_, v_tf_2674_, v_a_2675_, v_a_2679_, v_a_2680_, v_a_2681_, v_a_2682_);
return v___x_2684_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___boxed(lean_object* v_t_2685_, lean_object* v_tf_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_, lean_object* v_a_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_, lean_object* v_a_2695_){
_start:
{
lean_object* v_res_2696_; 
v_res_2696_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain(v_t_2685_, v_tf_2686_, v_a_2687_, v_a_2688_, v_a_2689_, v_a_2690_, v_a_2691_, v_a_2692_, v_a_2693_, v_a_2694_);
lean_dec(v_a_2694_);
lean_dec_ref(v_a_2693_);
lean_dec(v_a_2692_);
lean_dec_ref(v_a_2691_);
lean_dec(v_a_2690_);
lean_dec_ref(v_a_2689_);
lean_dec(v_a_2688_);
lean_dec_ref(v_a_2687_);
lean_dec_ref(v_t_2685_);
return v_res_2696_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1(void){
_start:
{
lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; 
v___x_2698_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_2699_ = lean_unsigned_to_nat(35u);
v___x_2700_ = lean_unsigned_to_nat(322u);
v___x_2701_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__0));
v___x_2702_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0));
v___x_2703_ = l_mkPanicMessageWithDecl(v___x_2702_, v___x_2701_, v___x_2700_, v___x_2699_, v___x_2698_);
return v___x_2703_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp(lean_object* v_f_2704_, lean_object* v_a_2705_, lean_object* v_a_2706_, lean_object* v_a_2707_, lean_object* v_a_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_){
_start:
{
lean_object* v___x_2715_; 
v___x_2715_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_f_2704_, v_a_2706_, v_a_2707_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_);
if (lean_ptr_tag(v___x_2715_) == 0)
{
lean_object* v_a_2716_; lean_object* v___x_2717_; 
v_a_2716_ = lean_ctor_get(v___x_2715_, 0);
lean_inc(v_a_2716_);
lean_dec_ref_known(v___x_2715_, 1);
v___x_2717_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_ensureForall___redArg(v_a_2716_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_);
if (lean_ptr_tag(v___x_2717_) == 0)
{
lean_object* v_a_2718_; lean_object* v___x_2720_; uint8_t v_isShared_2721_; uint8_t v_isSharedCheck_2745_; 
v_a_2718_ = lean_ctor_get(v___x_2717_, 0);
v_isSharedCheck_2745_ = !lean_is_exclusive(v___x_2717_);
if (v_isSharedCheck_2745_ == 0)
{
v___x_2720_ = v___x_2717_;
v_isShared_2721_ = v_isSharedCheck_2745_;
goto v_resetjp_2719_;
}
else
{
lean_inc(v_a_2718_);
lean_dec(v___x_2717_);
v___x_2720_ = lean_box(0);
v_isShared_2721_ = v_isSharedCheck_2745_;
goto v_resetjp_2719_;
}
v_resetjp_2719_:
{
if (lean_obj_tag(v_a_2718_) == 7)
{
lean_object* v_binderType_2722_; uint8_t v___x_2737_; 
v_binderType_2722_ = lean_ctor_get(v_a_2718_, 1);
lean_inc_ref(v_binderType_2722_);
lean_dec_ref_known(v_a_2718_, 3);
v___x_2737_ = l_Lean_Expr_hasLooseBVars(v_a_2705_);
if (v___x_2737_ == 0)
{
uint8_t v___x_2738_; 
v___x_2738_ = l_Lean_Expr_hasFVar(v_binderType_2722_);
if (v___x_2738_ == 0)
{
lean_object* v___x_2739_; lean_object* v___x_2741_; 
lean_dec_ref(v_binderType_2722_);
lean_dec_ref(v_a_2705_);
v___x_2739_ = lean_box(0);
if (v_isShared_2721_ == 0)
{
lean_ctor_set(v___x_2720_, 0, v___x_2739_);
v___x_2741_ = v___x_2720_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2742_; 
v_reuseFailAlloc_2742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2742_, 0, v___x_2739_);
v___x_2741_ = v_reuseFailAlloc_2742_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
return v___x_2741_;
}
}
else
{
lean_del_object(v___x_2720_);
goto v___jp_2723_;
}
}
else
{
lean_del_object(v___x_2720_);
goto v___jp_2723_;
}
v___jp_2723_:
{
uint8_t v___x_2724_; 
v___x_2724_ = l_Lean_Expr_isLambda(v_a_2705_);
if (v___x_2724_ == 0)
{
lean_object* v___x_2725_; 
v___x_2725_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_a_2705_, v_a_2706_, v_a_2707_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_);
if (lean_ptr_tag(v___x_2725_) == 0)
{
lean_object* v_a_2726_; lean_object* v___x_2727_; 
v_a_2726_ = lean_ctor_get(v___x_2725_, 0);
lean_inc(v_a_2726_);
lean_dec_ref_known(v___x_2725_, 1);
v___x_2727_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(v_a_2726_, v_binderType_2722_, v_a_2706_, v_a_2707_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_);
return v___x_2727_;
}
else
{
lean_object* v_a_2728_; lean_object* v___x_2730_; uint8_t v_isShared_2731_; uint8_t v_isSharedCheck_2735_; 
lean_dec_ref(v_binderType_2722_);
v_a_2728_ = lean_ctor_get(v___x_2725_, 0);
v_isSharedCheck_2735_ = !lean_is_exclusive(v___x_2725_);
if (v_isSharedCheck_2735_ == 0)
{
v___x_2730_ = v___x_2725_;
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
else
{
lean_inc(v_a_2728_);
lean_dec(v___x_2725_);
v___x_2730_ = lean_box(0);
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
v_resetjp_2729_:
{
lean_object* v___x_2733_; 
if (v_isShared_2731_ == 0)
{
v___x_2733_ = v___x_2730_;
goto v_reusejp_2732_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v_a_2728_);
v___x_2733_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2732_;
}
v_reusejp_2732_:
{
return v___x_2733_;
}
}
}
}
else
{
lean_object* v___x_2736_; 
v___x_2736_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(v_a_2705_, v_binderType_2722_, v_a_2706_, v_a_2707_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_);
return v___x_2736_;
}
}
}
else
{
lean_object* v___x_2743_; lean_object* v___x_2744_; 
lean_del_object(v___x_2720_);
lean_dec(v_a_2718_);
lean_dec_ref(v_a_2705_);
v___x_2743_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___closed__1);
v___x_2744_ = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun_spec__0(v___x_2743_, v_a_2706_, v_a_2707_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_);
return v___x_2744_;
}
}
}
else
{
lean_object* v_a_2746_; lean_object* v___x_2748_; uint8_t v_isShared_2749_; uint8_t v_isSharedCheck_2753_; 
lean_dec_ref(v_a_2705_);
v_a_2746_ = lean_ctor_get(v___x_2717_, 0);
v_isSharedCheck_2753_ = !lean_is_exclusive(v___x_2717_);
if (v_isSharedCheck_2753_ == 0)
{
v___x_2748_ = v___x_2717_;
v_isShared_2749_ = v_isSharedCheck_2753_;
goto v_resetjp_2747_;
}
else
{
lean_inc(v_a_2746_);
lean_dec(v___x_2717_);
v___x_2748_ = lean_box(0);
v_isShared_2749_ = v_isSharedCheck_2753_;
goto v_resetjp_2747_;
}
v_resetjp_2747_:
{
lean_object* v___x_2751_; 
if (v_isShared_2749_ == 0)
{
v___x_2751_ = v___x_2748_;
goto v_reusejp_2750_;
}
else
{
lean_object* v_reuseFailAlloc_2752_; 
v_reuseFailAlloc_2752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2752_, 0, v_a_2746_);
v___x_2751_ = v_reuseFailAlloc_2752_;
goto v_reusejp_2750_;
}
v_reusejp_2750_:
{
return v___x_2751_;
}
}
}
}
else
{
lean_object* v_a_2754_; lean_object* v___x_2756_; uint8_t v_isShared_2757_; uint8_t v_isSharedCheck_2761_; 
lean_dec_ref(v_a_2705_);
v_a_2754_ = lean_ctor_get(v___x_2715_, 0);
v_isSharedCheck_2761_ = !lean_is_exclusive(v___x_2715_);
if (v_isSharedCheck_2761_ == 0)
{
v___x_2756_ = v___x_2715_;
v_isShared_2757_ = v_isSharedCheck_2761_;
goto v_resetjp_2755_;
}
else
{
lean_inc(v_a_2754_);
lean_dec(v___x_2715_);
v___x_2756_ = lean_box(0);
v_isShared_2757_ = v_isSharedCheck_2761_;
goto v_resetjp_2755_;
}
v_resetjp_2755_:
{
lean_object* v___x_2759_; 
if (v_isShared_2757_ == 0)
{
v___x_2759_ = v___x_2756_;
goto v_reusejp_2758_;
}
else
{
lean_object* v_reuseFailAlloc_2760_; 
v_reuseFailAlloc_2760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2760_, 0, v_a_2754_);
v___x_2759_ = v_reuseFailAlloc_2760_;
goto v_reusejp_2758_;
}
v_reusejp_2758_:
{
return v___x_2759_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp___boxed(lean_object* v_f_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_){
_start:
{
lean_object* v_res_2773_; 
v_res_2773_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp(v_f_2762_, v_a_2763_, v_a_2764_, v_a_2765_, v_a_2766_, v_a_2767_, v_a_2768_, v_a_2769_, v_a_2770_, v_a_2771_);
lean_dec(v_a_2771_);
lean_dec_ref(v_a_2770_);
lean_dec(v_a_2769_);
lean_dec_ref(v_a_2768_);
lean_dec(v_a_2767_);
lean_dec_ref(v_a_2766_);
lean_dec(v_a_2765_);
lean_dec_ref(v_a_2764_);
return v_res_2773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(lean_object* v_x_2774_, uint8_t v_bi_2775_, lean_object* v_t_2776_, lean_object* v_b_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_){
_start:
{
lean_object* v___y_2786_; lean_object* v___x_2789_; uint8_t v_debug_2790_; 
v___x_2789_ = lean_st_ref_get(v___y_2779_);
v_debug_2790_ = lean_ctor_get_uint8(v___x_2789_, sizeof(void*)*13);
lean_dec(v___x_2789_);
if (v_debug_2790_ == 0)
{
v___y_2786_ = v___y_2779_;
goto v___jp_2785_;
}
else
{
lean_object* v___x_2791_; 
v___x_2791_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_2776_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_);
if (lean_ptr_tag(v___x_2791_) == 0)
{
lean_object* v___x_2792_; 
lean_dec_ref_known(v___x_2791_, 1);
v___x_2792_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_2777_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_);
if (lean_ptr_tag(v___x_2792_) == 0)
{
lean_dec_ref_known(v___x_2792_, 1);
v___y_2786_ = v___y_2779_;
goto v___jp_2785_;
}
else
{
lean_object* v_a_2793_; lean_object* v___x_2795_; uint8_t v_isShared_2796_; uint8_t v_isSharedCheck_2800_; 
lean_dec_ref(v_b_2777_);
lean_dec_ref(v_t_2776_);
lean_dec(v_x_2774_);
v_a_2793_ = lean_ctor_get(v___x_2792_, 0);
v_isSharedCheck_2800_ = !lean_is_exclusive(v___x_2792_);
if (v_isSharedCheck_2800_ == 0)
{
v___x_2795_ = v___x_2792_;
v_isShared_2796_ = v_isSharedCheck_2800_;
goto v_resetjp_2794_;
}
else
{
lean_inc(v_a_2793_);
lean_dec(v___x_2792_);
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
lean_dec_ref(v_b_2777_);
lean_dec_ref(v_t_2776_);
lean_dec(v_x_2774_);
v_a_2801_ = lean_ctor_get(v___x_2791_, 0);
v_isSharedCheck_2808_ = !lean_is_exclusive(v___x_2791_);
if (v_isSharedCheck_2808_ == 0)
{
v___x_2803_ = v___x_2791_;
v_isShared_2804_ = v_isSharedCheck_2808_;
goto v_resetjp_2802_;
}
else
{
lean_inc(v_a_2801_);
lean_dec(v___x_2791_);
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
v___jp_2785_:
{
lean_object* v___x_2787_; lean_object* v___x_2788_; 
v___x_2787_ = l_Lean_Expr_lam___override(v_x_2774_, v_t_2776_, v_b_2777_, v_bi_2775_);
v___x_2788_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2787_, v___y_2786_);
return v___x_2788_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg___boxed(lean_object* v_x_2809_, lean_object* v_bi_2810_, lean_object* v_t_2811_, lean_object* v_b_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_){
_start:
{
uint8_t v_bi_boxed_2820_; lean_object* v_res_2821_; 
v_bi_boxed_2820_ = lean_unbox(v_bi_2810_);
v_res_2821_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(v_x_2809_, v_bi_boxed_2820_, v_t_2811_, v_b_2812_, v___y_2813_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, v___y_2818_);
lean_dec(v___y_2818_);
lean_dec_ref(v___y_2817_);
lean_dec(v___y_2816_);
lean_dec_ref(v___y_2815_);
lean_dec(v___y_2814_);
lean_dec_ref(v___y_2813_);
return v_res_2821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(lean_object* v_x_2822_, lean_object* v_t_2823_, lean_object* v_v_2824_, lean_object* v_b_2825_, uint8_t v_nondep_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_){
_start:
{
lean_object* v___y_2835_; lean_object* v___x_2838_; uint8_t v_debug_2839_; 
v___x_2838_ = lean_st_ref_get(v___y_2828_);
v_debug_2839_ = lean_ctor_get_uint8(v___x_2838_, sizeof(void*)*13);
lean_dec(v___x_2838_);
if (v_debug_2839_ == 0)
{
v___y_2835_ = v___y_2828_;
goto v___jp_2834_;
}
else
{
lean_object* v___x_2840_; 
v___x_2840_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_2823_, v___y_2827_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_, v___y_2832_);
if (lean_ptr_tag(v___x_2840_) == 0)
{
lean_object* v___x_2841_; 
lean_dec_ref_known(v___x_2840_, 1);
v___x_2841_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_v_2824_, v___y_2827_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_, v___y_2832_);
if (lean_ptr_tag(v___x_2841_) == 0)
{
lean_object* v___x_2842_; 
lean_dec_ref_known(v___x_2841_, 1);
v___x_2842_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_2825_, v___y_2827_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_, v___y_2832_);
if (lean_ptr_tag(v___x_2842_) == 0)
{
lean_dec_ref_known(v___x_2842_, 1);
v___y_2835_ = v___y_2828_;
goto v___jp_2834_;
}
else
{
lean_object* v_a_2843_; lean_object* v___x_2845_; uint8_t v_isShared_2846_; uint8_t v_isSharedCheck_2850_; 
lean_dec_ref(v_b_2825_);
lean_dec_ref(v_v_2824_);
lean_dec_ref(v_t_2823_);
lean_dec(v_x_2822_);
v_a_2843_ = lean_ctor_get(v___x_2842_, 0);
v_isSharedCheck_2850_ = !lean_is_exclusive(v___x_2842_);
if (v_isSharedCheck_2850_ == 0)
{
v___x_2845_ = v___x_2842_;
v_isShared_2846_ = v_isSharedCheck_2850_;
goto v_resetjp_2844_;
}
else
{
lean_inc(v_a_2843_);
lean_dec(v___x_2842_);
v___x_2845_ = lean_box(0);
v_isShared_2846_ = v_isSharedCheck_2850_;
goto v_resetjp_2844_;
}
v_resetjp_2844_:
{
lean_object* v___x_2848_; 
if (v_isShared_2846_ == 0)
{
v___x_2848_ = v___x_2845_;
goto v_reusejp_2847_;
}
else
{
lean_object* v_reuseFailAlloc_2849_; 
v_reuseFailAlloc_2849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2849_, 0, v_a_2843_);
v___x_2848_ = v_reuseFailAlloc_2849_;
goto v_reusejp_2847_;
}
v_reusejp_2847_:
{
return v___x_2848_;
}
}
}
}
else
{
lean_object* v_a_2851_; lean_object* v___x_2853_; uint8_t v_isShared_2854_; uint8_t v_isSharedCheck_2858_; 
lean_dec_ref(v_b_2825_);
lean_dec_ref(v_v_2824_);
lean_dec_ref(v_t_2823_);
lean_dec(v_x_2822_);
v_a_2851_ = lean_ctor_get(v___x_2841_, 0);
v_isSharedCheck_2858_ = !lean_is_exclusive(v___x_2841_);
if (v_isSharedCheck_2858_ == 0)
{
v___x_2853_ = v___x_2841_;
v_isShared_2854_ = v_isSharedCheck_2858_;
goto v_resetjp_2852_;
}
else
{
lean_inc(v_a_2851_);
lean_dec(v___x_2841_);
v___x_2853_ = lean_box(0);
v_isShared_2854_ = v_isSharedCheck_2858_;
goto v_resetjp_2852_;
}
v_resetjp_2852_:
{
lean_object* v___x_2856_; 
if (v_isShared_2854_ == 0)
{
v___x_2856_ = v___x_2853_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2857_; 
v_reuseFailAlloc_2857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2857_, 0, v_a_2851_);
v___x_2856_ = v_reuseFailAlloc_2857_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
return v___x_2856_;
}
}
}
}
else
{
lean_object* v_a_2859_; lean_object* v___x_2861_; uint8_t v_isShared_2862_; uint8_t v_isSharedCheck_2866_; 
lean_dec_ref(v_b_2825_);
lean_dec_ref(v_v_2824_);
lean_dec_ref(v_t_2823_);
lean_dec(v_x_2822_);
v_a_2859_ = lean_ctor_get(v___x_2840_, 0);
v_isSharedCheck_2866_ = !lean_is_exclusive(v___x_2840_);
if (v_isSharedCheck_2866_ == 0)
{
v___x_2861_ = v___x_2840_;
v_isShared_2862_ = v_isSharedCheck_2866_;
goto v_resetjp_2860_;
}
else
{
lean_inc(v_a_2859_);
lean_dec(v___x_2840_);
v___x_2861_ = lean_box(0);
v_isShared_2862_ = v_isSharedCheck_2866_;
goto v_resetjp_2860_;
}
v_resetjp_2860_:
{
lean_object* v___x_2864_; 
if (v_isShared_2862_ == 0)
{
v___x_2864_ = v___x_2861_;
goto v_reusejp_2863_;
}
else
{
lean_object* v_reuseFailAlloc_2865_; 
v_reuseFailAlloc_2865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2865_, 0, v_a_2859_);
v___x_2864_ = v_reuseFailAlloc_2865_;
goto v_reusejp_2863_;
}
v_reusejp_2863_:
{
return v___x_2864_;
}
}
}
}
v___jp_2834_:
{
lean_object* v___x_2836_; lean_object* v___x_2837_; 
v___x_2836_ = l_Lean_Expr_letE___override(v_x_2822_, v_t_2823_, v_v_2824_, v_b_2825_, v_nondep_2826_);
v___x_2837_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2836_, v___y_2835_);
return v___x_2837_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg___boxed(lean_object* v_x_2867_, lean_object* v_t_2868_, lean_object* v_v_2869_, lean_object* v_b_2870_, lean_object* v_nondep_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_){
_start:
{
uint8_t v_nondep_boxed_2879_; lean_object* v_res_2880_; 
v_nondep_boxed_2879_ = lean_unbox(v_nondep_2871_);
v_res_2880_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_x_2867_, v_t_2868_, v_v_2869_, v_b_2870_, v_nondep_boxed_2879_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_);
lean_dec(v___y_2877_);
lean_dec_ref(v___y_2876_);
lean_dec(v___y_2875_);
lean_dec_ref(v___y_2874_);
lean_dec(v___y_2873_);
lean_dec_ref(v___y_2872_);
return v_res_2880_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg(lean_object* v_k_2881_, lean_object* v_t_2882_){
_start:
{
if (!lean_is_scalar(v_t_2882_))
{
lean_object* v_k_2883_; lean_object* v_l_2884_; lean_object* v_r_2885_; uint8_t v___x_2886_; 
v_k_2883_ = lean_ctor_get(v_t_2882_, 1);
v_l_2884_ = lean_ctor_get(v_t_2882_, 3);
v_r_2885_ = lean_ctor_get(v_t_2882_, 4);
v___x_2886_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2881_, v_k_2883_);
switch(v___x_2886_)
{
case 0:
{
v_t_2882_ = v_l_2884_;
goto _start;
}
case 1:
{
uint8_t v___x_2888_; 
v___x_2888_ = 1;
return v___x_2888_;
}
case 2:
{
v_t_2882_ = v_r_2885_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_2890_; 
v___x_2890_ = 0;
return v___x_2890_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg___boxed(lean_object* v_k_2891_, lean_object* v_t_2892_){
_start:
{
uint8_t v_res_2893_; lean_object* v_r_2894_; 
v_res_2893_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg(v_k_2891_, v_t_2892_);
lean_dec(v_t_2892_);
lean_dec(v_k_2891_);
v_r_2894_ = lean_box(v_res_2893_);
return v_r_2894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(lean_object* v_x_2895_, uint8_t v_bi_2896_, lean_object* v_t_2897_, lean_object* v_b_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_){
_start:
{
lean_object* v___y_2907_; lean_object* v___x_2910_; uint8_t v_debug_2911_; 
v___x_2910_ = lean_st_ref_get(v___y_2900_);
v_debug_2911_ = lean_ctor_get_uint8(v___x_2910_, sizeof(void*)*13);
lean_dec(v___x_2910_);
if (v_debug_2911_ == 0)
{
v___y_2907_ = v___y_2900_;
goto v___jp_2906_;
}
else
{
lean_object* v___x_2912_; 
v___x_2912_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_2897_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_);
if (lean_ptr_tag(v___x_2912_) == 0)
{
lean_object* v___x_2913_; 
lean_dec_ref_known(v___x_2912_, 1);
v___x_2913_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_2898_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_);
if (lean_ptr_tag(v___x_2913_) == 0)
{
lean_dec_ref_known(v___x_2913_, 1);
v___y_2907_ = v___y_2900_;
goto v___jp_2906_;
}
else
{
lean_object* v_a_2914_; lean_object* v___x_2916_; uint8_t v_isShared_2917_; uint8_t v_isSharedCheck_2921_; 
lean_dec_ref(v_b_2898_);
lean_dec_ref(v_t_2897_);
lean_dec(v_x_2895_);
v_a_2914_ = lean_ctor_get(v___x_2913_, 0);
v_isSharedCheck_2921_ = !lean_is_exclusive(v___x_2913_);
if (v_isSharedCheck_2921_ == 0)
{
v___x_2916_ = v___x_2913_;
v_isShared_2917_ = v_isSharedCheck_2921_;
goto v_resetjp_2915_;
}
else
{
lean_inc(v_a_2914_);
lean_dec(v___x_2913_);
v___x_2916_ = lean_box(0);
v_isShared_2917_ = v_isSharedCheck_2921_;
goto v_resetjp_2915_;
}
v_resetjp_2915_:
{
lean_object* v___x_2919_; 
if (v_isShared_2917_ == 0)
{
v___x_2919_ = v___x_2916_;
goto v_reusejp_2918_;
}
else
{
lean_object* v_reuseFailAlloc_2920_; 
v_reuseFailAlloc_2920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2920_, 0, v_a_2914_);
v___x_2919_ = v_reuseFailAlloc_2920_;
goto v_reusejp_2918_;
}
v_reusejp_2918_:
{
return v___x_2919_;
}
}
}
}
else
{
lean_object* v_a_2922_; lean_object* v___x_2924_; uint8_t v_isShared_2925_; uint8_t v_isSharedCheck_2929_; 
lean_dec_ref(v_b_2898_);
lean_dec_ref(v_t_2897_);
lean_dec(v_x_2895_);
v_a_2922_ = lean_ctor_get(v___x_2912_, 0);
v_isSharedCheck_2929_ = !lean_is_exclusive(v___x_2912_);
if (v_isSharedCheck_2929_ == 0)
{
v___x_2924_ = v___x_2912_;
v_isShared_2925_ = v_isSharedCheck_2929_;
goto v_resetjp_2923_;
}
else
{
lean_inc(v_a_2922_);
lean_dec(v___x_2912_);
v___x_2924_ = lean_box(0);
v_isShared_2925_ = v_isSharedCheck_2929_;
goto v_resetjp_2923_;
}
v_resetjp_2923_:
{
lean_object* v___x_2927_; 
if (v_isShared_2925_ == 0)
{
v___x_2927_ = v___x_2924_;
goto v_reusejp_2926_;
}
else
{
lean_object* v_reuseFailAlloc_2928_; 
v_reuseFailAlloc_2928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2928_, 0, v_a_2922_);
v___x_2927_ = v_reuseFailAlloc_2928_;
goto v_reusejp_2926_;
}
v_reusejp_2926_:
{
return v___x_2927_;
}
}
}
}
v___jp_2906_:
{
lean_object* v___x_2908_; lean_object* v___x_2909_; 
v___x_2908_ = l_Lean_Expr_forallE___override(v_x_2895_, v_t_2897_, v_b_2898_, v_bi_2896_);
v___x_2909_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2908_, v___y_2907_);
return v___x_2909_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg___boxed(lean_object* v_x_2930_, lean_object* v_bi_2931_, lean_object* v_t_2932_, lean_object* v_b_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_){
_start:
{
uint8_t v_bi_boxed_2941_; lean_object* v_res_2942_; 
v_bi_boxed_2941_ = lean_unbox(v_bi_2931_);
v_res_2942_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(v_x_2930_, v_bi_boxed_2941_, v_t_2932_, v_b_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
lean_dec(v___y_2939_);
lean_dec_ref(v___y_2938_);
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec(v___y_2935_);
lean_dec_ref(v___y_2934_);
return v_res_2942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg(lean_object* v_d_2943_, lean_object* v_e_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_){
_start:
{
lean_object* v___y_2953_; lean_object* v___x_2956_; uint8_t v_debug_2957_; 
v___x_2956_ = lean_st_ref_get(v___y_2946_);
v_debug_2957_ = lean_ctor_get_uint8(v___x_2956_, sizeof(void*)*13);
lean_dec(v___x_2956_);
if (v_debug_2957_ == 0)
{
v___y_2953_ = v___y_2946_;
goto v___jp_2952_;
}
else
{
lean_object* v___x_2958_; 
v___x_2958_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_e_2944_, v___y_2945_, v___y_2946_, v___y_2947_, v___y_2948_, v___y_2949_, v___y_2950_);
if (lean_ptr_tag(v___x_2958_) == 0)
{
lean_dec_ref_known(v___x_2958_, 1);
v___y_2953_ = v___y_2946_;
goto v___jp_2952_;
}
else
{
lean_object* v_a_2959_; lean_object* v___x_2961_; uint8_t v_isShared_2962_; uint8_t v_isSharedCheck_2966_; 
lean_dec_ref(v_e_2944_);
lean_dec(v_d_2943_);
v_a_2959_ = lean_ctor_get(v___x_2958_, 0);
v_isSharedCheck_2966_ = !lean_is_exclusive(v___x_2958_);
if (v_isSharedCheck_2966_ == 0)
{
v___x_2961_ = v___x_2958_;
v_isShared_2962_ = v_isSharedCheck_2966_;
goto v_resetjp_2960_;
}
else
{
lean_inc(v_a_2959_);
lean_dec(v___x_2958_);
v___x_2961_ = lean_box(0);
v_isShared_2962_ = v_isSharedCheck_2966_;
goto v_resetjp_2960_;
}
v_resetjp_2960_:
{
lean_object* v___x_2964_; 
if (v_isShared_2962_ == 0)
{
v___x_2964_ = v___x_2961_;
goto v_reusejp_2963_;
}
else
{
lean_object* v_reuseFailAlloc_2965_; 
v_reuseFailAlloc_2965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2965_, 0, v_a_2959_);
v___x_2964_ = v_reuseFailAlloc_2965_;
goto v_reusejp_2963_;
}
v_reusejp_2963_:
{
return v___x_2964_;
}
}
}
}
v___jp_2952_:
{
lean_object* v___x_2954_; lean_object* v___x_2955_; 
v___x_2954_ = l_Lean_Expr_mdata___override(v_d_2943_, v_e_2944_);
v___x_2955_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2954_, v___y_2953_);
return v___x_2955_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg___boxed(lean_object* v_d_2967_, lean_object* v_e_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_){
_start:
{
lean_object* v_res_2976_; 
v_res_2976_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg(v_d_2967_, v_e_2968_, v___y_2969_, v___y_2970_, v___y_2971_, v___y_2972_, v___y_2973_, v___y_2974_);
lean_dec(v___y_2974_);
lean_dec_ref(v___y_2973_);
lean_dec(v___y_2972_);
lean_dec_ref(v___y_2971_);
lean_dec(v___y_2970_);
lean_dec_ref(v___y_2969_);
return v_res_2976_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg(lean_object* v_structName_2977_, lean_object* v_idx_2978_, lean_object* v_struct_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_){
_start:
{
lean_object* v___y_2988_; lean_object* v___x_2991_; uint8_t v_debug_2992_; 
v___x_2991_ = lean_st_ref_get(v___y_2981_);
v_debug_2992_ = lean_ctor_get_uint8(v___x_2991_, sizeof(void*)*13);
lean_dec(v___x_2991_);
if (v_debug_2992_ == 0)
{
v___y_2988_ = v___y_2981_;
goto v___jp_2987_;
}
else
{
lean_object* v___x_2993_; 
v___x_2993_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_struct_2979_, v___y_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_);
if (lean_ptr_tag(v___x_2993_) == 0)
{
lean_dec_ref_known(v___x_2993_, 1);
v___y_2988_ = v___y_2981_;
goto v___jp_2987_;
}
else
{
lean_object* v_a_2994_; lean_object* v___x_2996_; uint8_t v_isShared_2997_; uint8_t v_isSharedCheck_3001_; 
lean_dec_ref(v_struct_2979_);
lean_dec(v_idx_2978_);
lean_dec(v_structName_2977_);
v_a_2994_ = lean_ctor_get(v___x_2993_, 0);
v_isSharedCheck_3001_ = !lean_is_exclusive(v___x_2993_);
if (v_isSharedCheck_3001_ == 0)
{
v___x_2996_ = v___x_2993_;
v_isShared_2997_ = v_isSharedCheck_3001_;
goto v_resetjp_2995_;
}
else
{
lean_inc(v_a_2994_);
lean_dec(v___x_2993_);
v___x_2996_ = lean_box(0);
v_isShared_2997_ = v_isSharedCheck_3001_;
goto v_resetjp_2995_;
}
v_resetjp_2995_:
{
lean_object* v___x_2999_; 
if (v_isShared_2997_ == 0)
{
v___x_2999_ = v___x_2996_;
goto v_reusejp_2998_;
}
else
{
lean_object* v_reuseFailAlloc_3000_; 
v_reuseFailAlloc_3000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3000_, 0, v_a_2994_);
v___x_2999_ = v_reuseFailAlloc_3000_;
goto v_reusejp_2998_;
}
v_reusejp_2998_:
{
return v___x_2999_;
}
}
}
}
v___jp_2987_:
{
lean_object* v___x_2989_; lean_object* v___x_2990_; 
v___x_2989_ = l_Lean_Expr_proj___override(v_structName_2977_, v_idx_2978_, v_struct_2979_);
v___x_2990_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2989_, v___y_2988_);
return v___x_2990_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg___boxed(lean_object* v_structName_3002_, lean_object* v_idx_3003_, lean_object* v_struct_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_){
_start:
{
lean_object* v_res_3012_; 
v_res_3012_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg(v_structName_3002_, v_idx_3003_, v_struct_3004_, v___y_3005_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_);
lean_dec(v___y_3010_);
lean_dec_ref(v___y_3009_);
lean_dec(v___y_3008_);
lean_dec_ref(v___y_3007_);
lean_dec(v___y_3006_);
lean_dec_ref(v___y_3005_);
return v_res_3012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(lean_object* v_f_3013_, lean_object* v_a_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_){
_start:
{
lean_object* v___y_3023_; lean_object* v___x_3026_; uint8_t v_debug_3027_; 
v___x_3026_ = lean_st_ref_get(v___y_3016_);
v_debug_3027_ = lean_ctor_get_uint8(v___x_3026_, sizeof(void*)*13);
lean_dec(v___x_3026_);
if (v_debug_3027_ == 0)
{
v___y_3023_ = v___y_3016_;
goto v___jp_3022_;
}
else
{
lean_object* v___x_3028_; 
v___x_3028_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_3013_, v___y_3015_, v___y_3016_, v___y_3017_, v___y_3018_, v___y_3019_, v___y_3020_);
if (lean_ptr_tag(v___x_3028_) == 0)
{
lean_object* v___x_3029_; 
lean_dec_ref_known(v___x_3028_, 1);
v___x_3029_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_3014_, v___y_3015_, v___y_3016_, v___y_3017_, v___y_3018_, v___y_3019_, v___y_3020_);
if (lean_ptr_tag(v___x_3029_) == 0)
{
lean_dec_ref_known(v___x_3029_, 1);
v___y_3023_ = v___y_3016_;
goto v___jp_3022_;
}
else
{
lean_object* v_a_3030_; lean_object* v___x_3032_; uint8_t v_isShared_3033_; uint8_t v_isSharedCheck_3037_; 
lean_dec_ref(v_a_3014_);
lean_dec_ref(v_f_3013_);
v_a_3030_ = lean_ctor_get(v___x_3029_, 0);
v_isSharedCheck_3037_ = !lean_is_exclusive(v___x_3029_);
if (v_isSharedCheck_3037_ == 0)
{
v___x_3032_ = v___x_3029_;
v_isShared_3033_ = v_isSharedCheck_3037_;
goto v_resetjp_3031_;
}
else
{
lean_inc(v_a_3030_);
lean_dec(v___x_3029_);
v___x_3032_ = lean_box(0);
v_isShared_3033_ = v_isSharedCheck_3037_;
goto v_resetjp_3031_;
}
v_resetjp_3031_:
{
lean_object* v___x_3035_; 
if (v_isShared_3033_ == 0)
{
v___x_3035_ = v___x_3032_;
goto v_reusejp_3034_;
}
else
{
lean_object* v_reuseFailAlloc_3036_; 
v_reuseFailAlloc_3036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3036_, 0, v_a_3030_);
v___x_3035_ = v_reuseFailAlloc_3036_;
goto v_reusejp_3034_;
}
v_reusejp_3034_:
{
return v___x_3035_;
}
}
}
}
else
{
lean_object* v_a_3038_; lean_object* v___x_3040_; uint8_t v_isShared_3041_; uint8_t v_isSharedCheck_3045_; 
lean_dec_ref(v_a_3014_);
lean_dec_ref(v_f_3013_);
v_a_3038_ = lean_ctor_get(v___x_3028_, 0);
v_isSharedCheck_3045_ = !lean_is_exclusive(v___x_3028_);
if (v_isSharedCheck_3045_ == 0)
{
v___x_3040_ = v___x_3028_;
v_isShared_3041_ = v_isSharedCheck_3045_;
goto v_resetjp_3039_;
}
else
{
lean_inc(v_a_3038_);
lean_dec(v___x_3028_);
v___x_3040_ = lean_box(0);
v_isShared_3041_ = v_isSharedCheck_3045_;
goto v_resetjp_3039_;
}
v_resetjp_3039_:
{
lean_object* v___x_3043_; 
if (v_isShared_3041_ == 0)
{
v___x_3043_ = v___x_3040_;
goto v_reusejp_3042_;
}
else
{
lean_object* v_reuseFailAlloc_3044_; 
v_reuseFailAlloc_3044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3044_, 0, v_a_3038_);
v___x_3043_ = v_reuseFailAlloc_3044_;
goto v_reusejp_3042_;
}
v_reusejp_3042_:
{
return v___x_3043_;
}
}
}
}
v___jp_3022_:
{
lean_object* v___x_3024_; lean_object* v___x_3025_; 
v___x_3024_ = l_Lean_Expr_app___override(v_f_3013_, v_a_3014_);
v___x_3025_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_3024_, v___y_3023_);
return v___x_3025_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg___boxed(lean_object* v_f_3046_, lean_object* v_a_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_){
_start:
{
lean_object* v_res_3055_; 
v_res_3055_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(v_f_3046_, v_a_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_);
lean_dec(v___y_3053_);
lean_dec_ref(v___y_3052_);
lean_dec(v___y_3051_);
lean_dec_ref(v___y_3050_);
lean_dec(v___y_3049_);
lean_dec_ref(v___y_3048_);
return v_res_3055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0(lean_object* v_a_3056_, lean_object* v_visited_3057_, lean_object* v_types_3058_, lean_object* v_subst_3059_, lean_object* v_a_x3f_3060_){
_start:
{
lean_object* v___x_3062_; lean_object* v_visitedClosed_3063_; lean_object* v_hasDepLetCache_3064_; lean_object* v_numConverted_3065_; lean_object* v___x_3067_; uint8_t v_isShared_3068_; uint8_t v_isSharedCheck_3075_; 
v___x_3062_ = lean_st_ref_take(v_a_3056_);
v_visitedClosed_3063_ = lean_ctor_get(v___x_3062_, 3);
v_hasDepLetCache_3064_ = lean_ctor_get(v___x_3062_, 4);
v_numConverted_3065_ = lean_ctor_get(v___x_3062_, 5);
v_isSharedCheck_3075_ = !lean_is_exclusive(v___x_3062_);
if (v_isSharedCheck_3075_ == 0)
{
lean_object* v_unused_3076_; lean_object* v_unused_3077_; lean_object* v_unused_3078_; 
v_unused_3076_ = lean_ctor_get(v___x_3062_, 2);
lean_dec(v_unused_3076_);
v_unused_3077_ = lean_ctor_get(v___x_3062_, 1);
lean_dec(v_unused_3077_);
v_unused_3078_ = lean_ctor_get(v___x_3062_, 0);
lean_dec(v_unused_3078_);
v___x_3067_ = v___x_3062_;
v_isShared_3068_ = v_isSharedCheck_3075_;
goto v_resetjp_3066_;
}
else
{
lean_inc(v_numConverted_3065_);
lean_inc(v_hasDepLetCache_3064_);
lean_inc(v_visitedClosed_3063_);
lean_dec(v___x_3062_);
v___x_3067_ = lean_box(0);
v_isShared_3068_ = v_isSharedCheck_3075_;
goto v_resetjp_3066_;
}
v_resetjp_3066_:
{
lean_object* v___x_3069_; lean_object* v___x_3071_; 
v___x_3069_ = lean_box(0);
if (v_isShared_3068_ == 0)
{
lean_ctor_set(v___x_3067_, 2, v_subst_3059_);
lean_ctor_set(v___x_3067_, 1, v_types_3058_);
lean_ctor_set(v___x_3067_, 0, v_visited_3057_);
v___x_3071_ = v___x_3067_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v_visited_3057_);
lean_ctor_set(v_reuseFailAlloc_3074_, 1, v_types_3058_);
lean_ctor_set(v_reuseFailAlloc_3074_, 2, v_subst_3059_);
lean_ctor_set(v_reuseFailAlloc_3074_, 3, v_visitedClosed_3063_);
lean_ctor_set(v_reuseFailAlloc_3074_, 4, v_hasDepLetCache_3064_);
lean_ctor_set(v_reuseFailAlloc_3074_, 5, v_numConverted_3065_);
v___x_3071_ = v_reuseFailAlloc_3074_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
lean_object* v___x_3072_; lean_object* v___x_3073_; 
v___x_3072_ = lean_st_ref_put(v_a_3056_, v___x_3071_);
v___x_3073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3073_, 0, v___x_3069_);
return v___x_3073_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0___boxed(lean_object* v_a_3079_, lean_object* v_visited_3080_, lean_object* v_types_3081_, lean_object* v_subst_3082_, lean_object* v_a_x3f_3083_, lean_object* v___y_3084_){
_start:
{
lean_object* v_res_3085_; 
v_res_3085_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0(v_a_3079_, v_visited_3080_, v_types_3081_, v_subst_3082_, v_a_x3f_3083_);
lean_dec(v_a_x3f_3083_);
lean_dec(v_a_3079_);
return v_res_3085_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0(void){
_start:
{
lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; 
v___x_3086_ = lean_unsigned_to_nat(32u);
v___x_3087_ = lean_mk_empty_array_with_capacity(v___x_3086_);
v___x_3088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3088_, 0, v___x_3087_);
return v___x_3088_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1(void){
_start:
{
size_t v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3089_ = ((size_t)5ULL);
v___x_3090_ = lean_unsigned_to_nat(0u);
v___x_3091_ = lean_unsigned_to_nat(32u);
v___x_3092_ = lean_mk_empty_array_with_capacity(v___x_3091_);
v___x_3093_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__0);
v___x_3094_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3094_, 0, v___x_3093_);
lean_ctor_set(v___x_3094_, 1, v___x_3092_);
lean_ctor_set(v___x_3094_, 2, v___x_3090_);
lean_ctor_set(v___x_3094_, 3, v___x_3090_);
lean_ctor_set_usize(v___x_3094_, 4, v___x_3089_);
return v___x_3094_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2(void){
_start:
{
lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; 
v___x_3095_ = lean_unsigned_to_nat(0u);
v___x_3096_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__1);
v___x_3097_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3097_, 0, v___x_3096_);
lean_ctor_set(v___x_3097_, 1, v___x_3095_);
lean_ctor_set(v___x_3097_, 2, v___x_3095_);
return v___x_3097_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0___boxed(lean_object* v_body_3098_, lean_object* v_binderType_3099_, lean_object* v_a_3100_, lean_object* v_binderName_3101_, lean_object* v_binderInfo_3102_, lean_object* v_e_3103_, lean_object* v_x_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_){
_start:
{
uint8_t v_binderInfo_67160__boxed_3114_; lean_object* v_res_3115_; 
v_binderInfo_67160__boxed_3114_ = lean_unbox(v_binderInfo_3102_);
v_res_3115_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0(v_body_3098_, v_binderType_3099_, v_a_3100_, v_binderName_3101_, v_binderInfo_67160__boxed_3114_, v_e_3103_, v_x_3104_, v___y_3105_, v___y_3106_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_, v___y_3111_, v___y_3112_);
lean_dec(v___y_3112_);
lean_dec_ref(v___y_3111_);
lean_dec(v___y_3110_);
lean_dec_ref(v___y_3109_);
lean_dec(v___y_3108_);
lean_dec_ref(v___y_3107_);
lean_dec(v___y_3106_);
lean_dec_ref(v___y_3105_);
lean_dec_ref(v_x_3104_);
lean_dec_ref(v_binderType_3099_);
return v_res_3115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0(lean_object* v_body_3116_, lean_object* v_binderType_3117_, lean_object* v_a_3118_, lean_object* v_binderName_3119_, uint8_t v_binderInfo_3120_, lean_object* v_e_3121_, lean_object* v_x_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_){
_start:
{
lean_object* v___x_3132_; 
lean_inc_ref(v_body_3116_);
v___x_3132_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall(v_body_3116_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_);
if (lean_ptr_tag(v___x_3132_) == 0)
{
lean_object* v_a_3133_; lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3148_; 
v_a_3133_ = lean_ctor_get(v___x_3132_, 0);
v_isSharedCheck_3148_ = !lean_is_exclusive(v___x_3132_);
if (v_isSharedCheck_3148_ == 0)
{
v___x_3135_ = v___x_3132_;
v_isShared_3136_ = v_isSharedCheck_3148_;
goto v_resetjp_3134_;
}
else
{
lean_inc(v_a_3133_);
lean_dec(v___x_3132_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3148_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
size_t v___x_3137_; size_t v___x_3138_; uint8_t v___x_3139_; 
v___x_3137_ = lean_ptr_addr(v_binderType_3117_);
v___x_3138_ = lean_ptr_addr(v_a_3118_);
v___x_3139_ = lean_usize_dec_eq(v___x_3137_, v___x_3138_);
if (v___x_3139_ == 0)
{
lean_object* v___x_3140_; 
lean_del_object(v___x_3135_);
lean_dec_ref(v_e_3121_);
lean_dec_ref(v_body_3116_);
v___x_3140_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(v_binderName_3119_, v_binderInfo_3120_, v_a_3118_, v_a_3133_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_);
return v___x_3140_;
}
else
{
size_t v___x_3141_; size_t v___x_3142_; uint8_t v___x_3143_; 
v___x_3141_ = lean_ptr_addr(v_body_3116_);
lean_dec_ref(v_body_3116_);
v___x_3142_ = lean_ptr_addr(v_a_3133_);
v___x_3143_ = lean_usize_dec_eq(v___x_3141_, v___x_3142_);
if (v___x_3143_ == 0)
{
lean_object* v___x_3144_; 
lean_del_object(v___x_3135_);
lean_dec_ref(v_e_3121_);
v___x_3144_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(v_binderName_3119_, v_binderInfo_3120_, v_a_3118_, v_a_3133_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_);
return v___x_3144_;
}
else
{
lean_object* v___x_3146_; 
lean_dec(v_a_3133_);
lean_dec(v_binderName_3119_);
lean_dec_ref(v_a_3118_);
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 0, v_e_3121_);
v___x_3146_ = v___x_3135_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3147_; 
v_reuseFailAlloc_3147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3147_, 0, v_e_3121_);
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
}
else
{
lean_dec_ref(v_e_3121_);
lean_dec(v_binderName_3119_);
lean_dec_ref(v_a_3118_);
lean_dec_ref(v_body_3116_);
return v___x_3132_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0___boxed(lean_object* v_body_3149_, lean_object* v_binderType_3150_, lean_object* v_a_3151_, lean_object* v_binderName_3152_, lean_object* v_binderInfo_3153_, lean_object* v_e_3154_, lean_object* v_x_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_){
_start:
{
uint8_t v_binderInfo_67187__boxed_3165_; lean_object* v_res_3166_; 
v_binderInfo_67187__boxed_3165_ = lean_unbox(v_binderInfo_3153_);
v_res_3166_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0(v_body_3149_, v_binderType_3150_, v_a_3151_, v_binderName_3152_, v_binderInfo_67187__boxed_3165_, v_e_3154_, v_x_3155_, v___y_3156_, v___y_3157_, v___y_3158_, v___y_3159_, v___y_3160_, v___y_3161_, v___y_3162_, v___y_3163_);
lean_dec(v___y_3163_);
lean_dec_ref(v___y_3162_);
lean_dec(v___y_3161_);
lean_dec_ref(v___y_3160_);
lean_dec(v___y_3159_);
lean_dec_ref(v___y_3158_);
lean_dec(v___y_3157_);
lean_dec_ref(v___y_3156_);
lean_dec_ref(v_x_3155_);
lean_dec_ref(v_binderType_3150_);
return v_res_3166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall(lean_object* v_e_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_, lean_object* v_a_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_, lean_object* v_a_3174_, lean_object* v_a_3175_){
_start:
{
if (lean_ptr_tag(v_e_3167_) == 7)
{
lean_object* v_binderName_3177_; lean_object* v_binderType_3178_; lean_object* v_body_3179_; uint8_t v_binderInfo_3180_; lean_object* v___x_3181_; 
v_binderName_3177_ = lean_ctor_get(v_e_3167_, 0);
lean_inc(v_binderName_3177_);
v_binderType_3178_ = lean_ctor_get(v_e_3167_, 1);
lean_inc_ref_n(v_binderType_3178_, 2);
v_body_3179_ = lean_ctor_get(v_e_3167_, 2);
lean_inc_ref(v_body_3179_);
v_binderInfo_3180_ = lean_ctor_get_uint8(v_e_3167_, sizeof(void*)*3 + 8);
v___x_3181_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_binderType_3178_, v_a_3168_, v_a_3169_, v_a_3170_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
if (lean_ptr_tag(v___x_3181_) == 0)
{
lean_object* v_a_3182_; lean_object* v___x_3183_; lean_object* v___f_3184_; lean_object* v___x_3185_; 
v_a_3182_ = lean_ctor_get(v___x_3181_, 0);
lean_inc_n(v_a_3182_, 2);
lean_dec_ref_known(v___x_3181_, 1);
v___x_3183_ = lean_box(v_binderInfo_3180_);
lean_inc(v_binderName_3177_);
lean_inc_ref(v_binderType_3178_);
v___f_3184_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___lam__0___boxed), 16, 6);
lean_closure_set(v___f_3184_, 0, v_body_3179_);
lean_closure_set(v___f_3184_, 1, v_binderType_3178_);
lean_closure_set(v___f_3184_, 2, v_a_3182_);
lean_closure_set(v___f_3184_, 3, v_binderName_3177_);
lean_closure_set(v___f_3184_, 4, v___x_3183_);
lean_closure_set(v___f_3184_, 5, v_e_3167_);
v___x_3185_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_a_3182_, v_a_3168_, v_a_3169_, v_a_3170_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
if (lean_ptr_tag(v___x_3185_) == 0)
{
lean_object* v_a_3186_; lean_object* v___x_3187_; 
v_a_3186_ = lean_ctor_get(v___x_3185_, 0);
lean_inc_n(v_a_3186_, 2);
lean_dec_ref_known(v___x_3185_, 1);
v___x_3187_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(v_binderType_3178_, v_a_3186_, v_a_3168_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
if (lean_ptr_tag(v___x_3187_) == 0)
{
lean_object* v_cleanSuffix_3188_; lean_object* v___x_3189_; uint8_t v___y_3191_; lean_object* v___x_3194_; uint8_t v___x_3195_; 
lean_dec_ref_known(v___x_3187_, 1);
v_cleanSuffix_3188_ = lean_ctor_get(v_a_3168_, 2);
v___x_3189_ = lean_box(0);
v___x_3194_ = l_Lean_Expr_looseBVarRange(v_binderType_3178_);
lean_dec_ref(v_binderType_3178_);
v___x_3195_ = lean_nat_dec_le(v___x_3194_, v_cleanSuffix_3188_);
lean_dec(v___x_3194_);
if (v___x_3195_ == 0)
{
uint8_t v___x_3196_; 
v___x_3196_ = 1;
v___y_3191_ = v___x_3196_;
goto v___jp_3190_;
}
else
{
uint8_t v___x_3197_; 
v___x_3197_ = 0;
v___y_3191_ = v___x_3197_;
goto v___jp_3190_;
}
v___jp_3190_:
{
uint8_t v___x_3192_; lean_object* v___x_3193_; 
v___x_3192_ = 0;
v___x_3193_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_binderName_3177_, v_a_3186_, v___x_3189_, v___y_3191_, v___x_3192_, v___f_3184_, v_a_3168_, v_a_3169_, v_a_3170_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
return v___x_3193_;
}
}
else
{
lean_object* v_a_3198_; lean_object* v___x_3200_; uint8_t v_isShared_3201_; uint8_t v_isSharedCheck_3205_; 
lean_dec(v_a_3186_);
lean_dec_ref(v___f_3184_);
lean_dec_ref(v_binderType_3178_);
lean_dec(v_binderName_3177_);
v_a_3198_ = lean_ctor_get(v___x_3187_, 0);
v_isSharedCheck_3205_ = !lean_is_exclusive(v___x_3187_);
if (v_isSharedCheck_3205_ == 0)
{
v___x_3200_ = v___x_3187_;
v_isShared_3201_ = v_isSharedCheck_3205_;
goto v_resetjp_3199_;
}
else
{
lean_inc(v_a_3198_);
lean_dec(v___x_3187_);
v___x_3200_ = lean_box(0);
v_isShared_3201_ = v_isSharedCheck_3205_;
goto v_resetjp_3199_;
}
v_resetjp_3199_:
{
lean_object* v___x_3203_; 
if (v_isShared_3201_ == 0)
{
v___x_3203_ = v___x_3200_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3204_; 
v_reuseFailAlloc_3204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3204_, 0, v_a_3198_);
v___x_3203_ = v_reuseFailAlloc_3204_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
return v___x_3203_;
}
}
}
}
else
{
lean_dec_ref(v___f_3184_);
lean_dec_ref(v_binderType_3178_);
lean_dec(v_binderName_3177_);
return v___x_3185_;
}
}
else
{
lean_dec_ref(v_body_3179_);
lean_dec_ref(v_binderType_3178_);
lean_dec_ref_known(v_e_3167_, 3);
lean_dec(v_binderName_3177_);
return v___x_3181_;
}
}
else
{
lean_object* v___x_3206_; 
lean_inc_ref(v_e_3167_);
v___x_3206_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_e_3167_, v_a_3168_, v_a_3169_, v_a_3170_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
if (lean_ptr_tag(v___x_3206_) == 0)
{
lean_object* v_a_3207_; lean_object* v_numCandidates_3208_; lean_object* v_cleanSuffix_3209_; lean_object* v___x_3210_; uint8_t v___x_3211_; 
v_a_3207_ = lean_ctor_get(v___x_3206_, 0);
v_numCandidates_3208_ = lean_ctor_get(v_a_3168_, 1);
v_cleanSuffix_3209_ = lean_ctor_get(v_a_3168_, 2);
v___x_3210_ = lean_unsigned_to_nat(0u);
v___x_3211_ = lean_nat_dec_lt(v___x_3210_, v_numCandidates_3208_);
if (v___x_3211_ == 0)
{
lean_dec_ref(v_e_3167_);
return v___x_3206_;
}
else
{
lean_object* v___x_3212_; uint8_t v___x_3213_; 
v___x_3212_ = l_Lean_Expr_looseBVarRange(v_e_3167_);
lean_dec_ref(v_e_3167_);
v___x_3213_ = lean_nat_dec_le(v___x_3212_, v_cleanSuffix_3209_);
lean_dec(v___x_3212_);
if (v___x_3213_ == 0)
{
lean_object* v___x_3214_; 
lean_inc_n(v_a_3207_, 2);
lean_dec_ref_known(v___x_3206_, 1);
v___x_3214_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_a_3207_, v_a_3168_, v_a_3169_, v_a_3170_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
if (lean_ptr_tag(v___x_3214_) == 0)
{
lean_object* v_a_3215_; lean_object* v___x_3216_; 
v_a_3215_ = lean_ctor_get(v___x_3214_, 0);
lean_inc(v_a_3215_);
lean_dec_ref_known(v___x_3214_, 1);
v___x_3216_ = l_Lean_Meta_getLevel(v_a_3215_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
if (lean_ptr_tag(v___x_3216_) == 0)
{
lean_object* v___x_3218_; uint8_t v_isShared_3219_; uint8_t v_isSharedCheck_3223_; 
v_isSharedCheck_3223_ = !lean_is_exclusive(v___x_3216_);
if (v_isSharedCheck_3223_ == 0)
{
lean_object* v_unused_3224_; 
v_unused_3224_ = lean_ctor_get(v___x_3216_, 0);
lean_dec(v_unused_3224_);
v___x_3218_ = v___x_3216_;
v_isShared_3219_ = v_isSharedCheck_3223_;
goto v_resetjp_3217_;
}
else
{
lean_dec(v___x_3216_);
v___x_3218_ = lean_box(0);
v_isShared_3219_ = v_isSharedCheck_3223_;
goto v_resetjp_3217_;
}
v_resetjp_3217_:
{
lean_object* v___x_3221_; 
if (v_isShared_3219_ == 0)
{
lean_ctor_set(v___x_3218_, 0, v_a_3207_);
v___x_3221_ = v___x_3218_;
goto v_reusejp_3220_;
}
else
{
lean_object* v_reuseFailAlloc_3222_; 
v_reuseFailAlloc_3222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3222_, 0, v_a_3207_);
v___x_3221_ = v_reuseFailAlloc_3222_;
goto v_reusejp_3220_;
}
v_reusejp_3220_:
{
return v___x_3221_;
}
}
}
else
{
lean_object* v_a_3225_; lean_object* v___x_3227_; uint8_t v_isShared_3228_; uint8_t v_isSharedCheck_3232_; 
lean_dec(v_a_3207_);
v_a_3225_ = lean_ctor_get(v___x_3216_, 0);
v_isSharedCheck_3232_ = !lean_is_exclusive(v___x_3216_);
if (v_isSharedCheck_3232_ == 0)
{
v___x_3227_ = v___x_3216_;
v_isShared_3228_ = v_isSharedCheck_3232_;
goto v_resetjp_3226_;
}
else
{
lean_inc(v_a_3225_);
lean_dec(v___x_3216_);
v___x_3227_ = lean_box(0);
v_isShared_3228_ = v_isSharedCheck_3232_;
goto v_resetjp_3226_;
}
v_resetjp_3226_:
{
lean_object* v___x_3230_; 
if (v_isShared_3228_ == 0)
{
v___x_3230_ = v___x_3227_;
goto v_reusejp_3229_;
}
else
{
lean_object* v_reuseFailAlloc_3231_; 
v_reuseFailAlloc_3231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3231_, 0, v_a_3225_);
v___x_3230_ = v_reuseFailAlloc_3231_;
goto v_reusejp_3229_;
}
v_reusejp_3229_:
{
return v___x_3230_;
}
}
}
}
else
{
lean_dec(v_a_3207_);
return v___x_3214_;
}
}
else
{
return v___x_3206_;
}
}
}
else
{
lean_dec_ref(v_e_3167_);
return v___x_3206_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1(lean_object* v_body_3233_, lean_object* v_type_3234_, lean_object* v_a_3235_, lean_object* v_declName_3236_, lean_object* v_a_3237_, uint8_t v_nondep_3238_, lean_object* v_value_3239_, lean_object* v_e_3240_, uint8_t v___y_3241_, lean_object* v_x_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_){
_start:
{
lean_object* v___x_3252_; 
lean_inc_ref(v_body_3233_);
v___x_3252_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_body_3233_, v___y_3243_, v___y_3244_, v___y_3245_, v___y_3246_, v___y_3247_, v___y_3248_, v___y_3249_, v___y_3250_);
if (lean_ptr_tag(v___x_3252_) == 0)
{
lean_object* v_a_3253_; lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3319_; 
v_a_3253_ = lean_ctor_get(v___x_3252_, 0);
v_isSharedCheck_3319_ = !lean_is_exclusive(v___x_3252_);
if (v_isSharedCheck_3319_ == 0)
{
v___x_3255_ = v___x_3252_;
v_isShared_3256_ = v_isSharedCheck_3319_;
goto v_resetjp_3254_;
}
else
{
lean_inc(v_a_3253_);
lean_dec(v___x_3252_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3319_;
goto v_resetjp_3254_;
}
v_resetjp_3254_:
{
lean_object* v___y_3258_; lean_object* v___y_3259_; lean_object* v___y_3260_; lean_object* v___y_3261_; lean_object* v___y_3262_; lean_object* v___y_3263_; uint8_t v_nondep_x27_3280_; lean_object* v___y_3281_; lean_object* v___y_3282_; lean_object* v___y_3283_; lean_object* v___y_3284_; lean_object* v___y_3285_; lean_object* v___y_3286_; lean_object* v___x_3289_; 
v___x_3289_ = l_Lean_Meta_getZetaDeltaFVarIds___redArg(v___y_3248_);
if (lean_ptr_tag(v___x_3289_) == 0)
{
lean_object* v_a_3290_; uint8_t v___x_3291_; 
v_a_3290_ = lean_ctor_get(v___x_3289_, 0);
lean_inc(v_a_3290_);
lean_dec_ref_known(v___x_3289_, 1);
v___x_3291_ = 1;
if (v_nondep_3238_ == 0)
{
if (v___y_3241_ == 0)
{
lean_dec(v_a_3290_);
v_nondep_x27_3280_ = v_nondep_3238_;
v___y_3281_ = v___y_3245_;
v___y_3282_ = v___y_3246_;
v___y_3283_ = v___y_3247_;
v___y_3284_ = v___y_3248_;
v___y_3285_ = v___y_3249_;
v___y_3286_ = v___y_3250_;
goto v___jp_3279_;
}
else
{
lean_object* v___x_3292_; uint8_t v___x_3293_; 
v___x_3292_ = l_Lean_Expr_fvarId_x21(v_x_3242_);
v___x_3293_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg(v___x_3292_, v_a_3290_);
lean_dec(v_a_3290_);
lean_dec(v___x_3292_);
if (v___x_3293_ == 0)
{
lean_object* v___x_3294_; lean_object* v_visited_3295_; lean_object* v_types_3296_; lean_object* v_subst_3297_; lean_object* v_visitedClosed_3298_; lean_object* v_hasDepLetCache_3299_; lean_object* v_numConverted_3300_; lean_object* v___x_3302_; uint8_t v_isShared_3303_; uint8_t v_isSharedCheck_3310_; 
v___x_3294_ = lean_st_ref_take(v___y_3244_);
v_visited_3295_ = lean_ctor_get(v___x_3294_, 0);
v_types_3296_ = lean_ctor_get(v___x_3294_, 1);
v_subst_3297_ = lean_ctor_get(v___x_3294_, 2);
v_visitedClosed_3298_ = lean_ctor_get(v___x_3294_, 3);
v_hasDepLetCache_3299_ = lean_ctor_get(v___x_3294_, 4);
v_numConverted_3300_ = lean_ctor_get(v___x_3294_, 5);
v_isSharedCheck_3310_ = !lean_is_exclusive(v___x_3294_);
if (v_isSharedCheck_3310_ == 0)
{
v___x_3302_ = v___x_3294_;
v_isShared_3303_ = v_isSharedCheck_3310_;
goto v_resetjp_3301_;
}
else
{
lean_inc(v_numConverted_3300_);
lean_inc(v_hasDepLetCache_3299_);
lean_inc(v_visitedClosed_3298_);
lean_inc(v_subst_3297_);
lean_inc(v_types_3296_);
lean_inc(v_visited_3295_);
lean_dec(v___x_3294_);
v___x_3302_ = lean_box(0);
v_isShared_3303_ = v_isSharedCheck_3310_;
goto v_resetjp_3301_;
}
v_resetjp_3301_:
{
lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___x_3307_; 
v___x_3304_ = lean_unsigned_to_nat(1u);
v___x_3305_ = lean_nat_add(v_numConverted_3300_, v___x_3304_);
lean_dec(v_numConverted_3300_);
if (v_isShared_3303_ == 0)
{
lean_ctor_set(v___x_3302_, 5, v___x_3305_);
v___x_3307_ = v___x_3302_;
goto v_reusejp_3306_;
}
else
{
lean_object* v_reuseFailAlloc_3309_; 
v_reuseFailAlloc_3309_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3309_, 0, v_visited_3295_);
lean_ctor_set(v_reuseFailAlloc_3309_, 1, v_types_3296_);
lean_ctor_set(v_reuseFailAlloc_3309_, 2, v_subst_3297_);
lean_ctor_set(v_reuseFailAlloc_3309_, 3, v_visitedClosed_3298_);
lean_ctor_set(v_reuseFailAlloc_3309_, 4, v_hasDepLetCache_3299_);
lean_ctor_set(v_reuseFailAlloc_3309_, 5, v___x_3305_);
v___x_3307_ = v_reuseFailAlloc_3309_;
goto v_reusejp_3306_;
}
v_reusejp_3306_:
{
lean_object* v___x_3308_; 
v___x_3308_ = lean_st_ref_put(v___y_3244_, v___x_3307_);
v_nondep_x27_3280_ = v___x_3291_;
v___y_3281_ = v___y_3245_;
v___y_3282_ = v___y_3246_;
v___y_3283_ = v___y_3247_;
v___y_3284_ = v___y_3248_;
v___y_3285_ = v___y_3249_;
v___y_3286_ = v___y_3250_;
goto v___jp_3279_;
}
}
}
else
{
v_nondep_x27_3280_ = v_nondep_3238_;
v___y_3281_ = v___y_3245_;
v___y_3282_ = v___y_3246_;
v___y_3283_ = v___y_3247_;
v___y_3284_ = v___y_3248_;
v___y_3285_ = v___y_3249_;
v___y_3286_ = v___y_3250_;
goto v___jp_3279_;
}
}
}
else
{
lean_dec(v_a_3290_);
v_nondep_x27_3280_ = v___x_3291_;
v___y_3281_ = v___y_3245_;
v___y_3282_ = v___y_3246_;
v___y_3283_ = v___y_3247_;
v___y_3284_ = v___y_3248_;
v___y_3285_ = v___y_3249_;
v___y_3286_ = v___y_3250_;
goto v___jp_3279_;
}
}
else
{
lean_object* v_a_3311_; lean_object* v___x_3313_; uint8_t v_isShared_3314_; uint8_t v_isSharedCheck_3318_; 
lean_del_object(v___x_3255_);
lean_dec(v_a_3253_);
lean_dec_ref(v_e_3240_);
lean_dec_ref(v_a_3237_);
lean_dec(v_declName_3236_);
lean_dec_ref(v_a_3235_);
lean_dec_ref(v_body_3233_);
v_a_3311_ = lean_ctor_get(v___x_3289_, 0);
v_isSharedCheck_3318_ = !lean_is_exclusive(v___x_3289_);
if (v_isSharedCheck_3318_ == 0)
{
v___x_3313_ = v___x_3289_;
v_isShared_3314_ = v_isSharedCheck_3318_;
goto v_resetjp_3312_;
}
else
{
lean_inc(v_a_3311_);
lean_dec(v___x_3289_);
v___x_3313_ = lean_box(0);
v_isShared_3314_ = v_isSharedCheck_3318_;
goto v_resetjp_3312_;
}
v_resetjp_3312_:
{
lean_object* v___x_3316_; 
if (v_isShared_3314_ == 0)
{
v___x_3316_ = v___x_3313_;
goto v_reusejp_3315_;
}
else
{
lean_object* v_reuseFailAlloc_3317_; 
v_reuseFailAlloc_3317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3317_, 0, v_a_3311_);
v___x_3316_ = v_reuseFailAlloc_3317_;
goto v_reusejp_3315_;
}
v_reusejp_3315_:
{
return v___x_3316_;
}
}
}
v___jp_3257_:
{
size_t v___x_3264_; size_t v___x_3265_; uint8_t v___x_3266_; 
v___x_3264_ = lean_ptr_addr(v_type_3234_);
v___x_3265_ = lean_ptr_addr(v_a_3235_);
v___x_3266_ = lean_usize_dec_eq(v___x_3264_, v___x_3265_);
if (v___x_3266_ == 0)
{
lean_object* v___x_3267_; 
lean_del_object(v___x_3255_);
lean_dec_ref(v_e_3240_);
lean_dec_ref(v_body_3233_);
v___x_3267_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_declName_3236_, v_a_3235_, v_a_3237_, v_a_3253_, v_nondep_3238_, v___y_3263_, v___y_3262_, v___y_3258_, v___y_3261_, v___y_3259_, v___y_3260_);
return v___x_3267_;
}
else
{
size_t v___x_3268_; size_t v___x_3269_; uint8_t v___x_3270_; 
v___x_3268_ = lean_ptr_addr(v_value_3239_);
v___x_3269_ = lean_ptr_addr(v_a_3237_);
v___x_3270_ = lean_usize_dec_eq(v___x_3268_, v___x_3269_);
if (v___x_3270_ == 0)
{
lean_object* v___x_3271_; 
lean_del_object(v___x_3255_);
lean_dec_ref(v_e_3240_);
lean_dec_ref(v_body_3233_);
v___x_3271_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_declName_3236_, v_a_3235_, v_a_3237_, v_a_3253_, v_nondep_3238_, v___y_3263_, v___y_3262_, v___y_3258_, v___y_3261_, v___y_3259_, v___y_3260_);
return v___x_3271_;
}
else
{
size_t v___x_3272_; size_t v___x_3273_; uint8_t v___x_3274_; 
v___x_3272_ = lean_ptr_addr(v_body_3233_);
lean_dec_ref(v_body_3233_);
v___x_3273_ = lean_ptr_addr(v_a_3253_);
v___x_3274_ = lean_usize_dec_eq(v___x_3272_, v___x_3273_);
if (v___x_3274_ == 0)
{
lean_object* v___x_3275_; 
lean_del_object(v___x_3255_);
lean_dec_ref(v_e_3240_);
v___x_3275_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_declName_3236_, v_a_3235_, v_a_3237_, v_a_3253_, v_nondep_3238_, v___y_3263_, v___y_3262_, v___y_3258_, v___y_3261_, v___y_3259_, v___y_3260_);
return v___x_3275_;
}
else
{
lean_object* v___x_3277_; 
lean_dec(v_a_3253_);
lean_dec_ref(v_a_3237_);
lean_dec(v_declName_3236_);
lean_dec_ref(v_a_3235_);
if (v_isShared_3256_ == 0)
{
lean_ctor_set(v___x_3255_, 0, v_e_3240_);
v___x_3277_ = v___x_3255_;
goto v_reusejp_3276_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v_e_3240_);
v___x_3277_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3276_;
}
v_reusejp_3276_:
{
return v___x_3277_;
}
}
}
}
}
v___jp_3279_:
{
if (v_nondep_3238_ == 0)
{
if (v_nondep_x27_3280_ == 0)
{
v___y_3258_ = v___y_3283_;
v___y_3259_ = v___y_3285_;
v___y_3260_ = v___y_3286_;
v___y_3261_ = v___y_3284_;
v___y_3262_ = v___y_3282_;
v___y_3263_ = v___y_3281_;
goto v___jp_3257_;
}
else
{
lean_object* v___x_3287_; 
lean_del_object(v___x_3255_);
lean_dec_ref(v_e_3240_);
lean_dec_ref(v_body_3233_);
v___x_3287_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_declName_3236_, v_a_3235_, v_a_3237_, v_a_3253_, v_nondep_x27_3280_, v___y_3281_, v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_);
return v___x_3287_;
}
}
else
{
if (v_nondep_x27_3280_ == 0)
{
lean_object* v___x_3288_; 
lean_del_object(v___x_3255_);
lean_dec_ref(v_e_3240_);
lean_dec_ref(v_body_3233_);
v___x_3288_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_declName_3236_, v_a_3235_, v_a_3237_, v_a_3253_, v_nondep_x27_3280_, v___y_3281_, v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_);
return v___x_3288_;
}
else
{
v___y_3258_ = v___y_3283_;
v___y_3259_ = v___y_3285_;
v___y_3260_ = v___y_3286_;
v___y_3261_ = v___y_3284_;
v___y_3262_ = v___y_3282_;
v___y_3263_ = v___y_3281_;
goto v___jp_3257_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_3240_);
lean_dec_ref(v_a_3237_);
lean_dec(v_declName_3236_);
lean_dec_ref(v_a_3235_);
lean_dec_ref(v_body_3233_);
return v___x_3252_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1___boxed(lean_object** _args){
lean_object* v_body_3320_ = _args[0];
lean_object* v_type_3321_ = _args[1];
lean_object* v_a_3322_ = _args[2];
lean_object* v_declName_3323_ = _args[3];
lean_object* v_a_3324_ = _args[4];
lean_object* v_nondep_3325_ = _args[5];
lean_object* v_value_3326_ = _args[6];
lean_object* v_e_3327_ = _args[7];
lean_object* v___y_3328_ = _args[8];
lean_object* v_x_3329_ = _args[9];
lean_object* v___y_3330_ = _args[10];
lean_object* v___y_3331_ = _args[11];
lean_object* v___y_3332_ = _args[12];
lean_object* v___y_3333_ = _args[13];
lean_object* v___y_3334_ = _args[14];
lean_object* v___y_3335_ = _args[15];
lean_object* v___y_3336_ = _args[16];
lean_object* v___y_3337_ = _args[17];
lean_object* v___y_3338_ = _args[18];
_start:
{
uint8_t v_nondep_67343__boxed_3339_; uint8_t v___y_67345__boxed_3340_; lean_object* v_res_3341_; 
v_nondep_67343__boxed_3339_ = lean_unbox(v_nondep_3325_);
v___y_67345__boxed_3340_ = lean_unbox(v___y_3328_);
v_res_3341_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1(v_body_3320_, v_type_3321_, v_a_3322_, v_declName_3323_, v_a_3324_, v_nondep_67343__boxed_3339_, v_value_3326_, v_e_3327_, v___y_67345__boxed_3340_, v_x_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_, v___y_3334_, v___y_3335_, v___y_3336_, v___y_3337_);
lean_dec(v___y_3337_);
lean_dec_ref(v___y_3336_);
lean_dec(v___y_3335_);
lean_dec_ref(v___y_3334_);
lean_dec(v___y_3333_);
lean_dec_ref(v___y_3332_);
lean_dec(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec_ref(v_x_3329_);
lean_dec_ref(v_value_3326_);
lean_dec_ref(v_type_3321_);
return v_res_3341_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1(void){
_start:
{
lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; 
v___x_3343_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv_spec__0___closed__2));
v___x_3344_ = lean_unsigned_to_nat(9u);
v___x_3345_ = lean_unsigned_to_nat(263u);
v___x_3346_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__0));
v___x_3347_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO___closed__0));
v___x_3348_ = l_mkPanicMessageWithDecl(v___x_3347_, v___x_3346_, v___x_3345_, v___x_3344_, v___x_3343_);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore(lean_object* v_e_3349_, lean_object* v_a_3350_, lean_object* v_a_3351_, lean_object* v_a_3352_, lean_object* v_a_3353_, lean_object* v_a_3354_, lean_object* v_a_3355_, lean_object* v_a_3356_, lean_object* v_a_3357_){
_start:
{
switch(lean_ptr_tag(v_e_3349_))
{
case 5:
{
lean_object* v_fn_3359_; lean_object* v_arg_3360_; lean_object* v___y_3362_; lean_object* v_a_3363_; lean_object* v___y_3385_; lean_object* v___x_3387_; 
v_fn_3359_ = lean_ctor_get(v_e_3349_, 0);
lean_inc_ref_n(v_fn_3359_, 2);
v_arg_3360_ = lean_ctor_get(v_e_3349_, 1);
lean_inc_ref(v_arg_3360_);
v___x_3387_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_fn_3359_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3387_) == 0)
{
lean_object* v_a_3388_; lean_object* v___x_3389_; 
v_a_3388_ = lean_ctor_get(v___x_3387_, 0);
lean_inc(v_a_3388_);
lean_dec_ref_known(v___x_3387_, 1);
lean_inc_ref(v_arg_3360_);
v___x_3389_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_arg_3360_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3389_) == 0)
{
lean_object* v_a_3390_; lean_object* v___x_3392_; uint8_t v_isShared_3393_; uint8_t v_isSharedCheck_3405_; 
v_a_3390_ = lean_ctor_get(v___x_3389_, 0);
v_isSharedCheck_3405_ = !lean_is_exclusive(v___x_3389_);
if (v_isSharedCheck_3405_ == 0)
{
v___x_3392_ = v___x_3389_;
v_isShared_3393_ = v_isSharedCheck_3405_;
goto v_resetjp_3391_;
}
else
{
lean_inc(v_a_3390_);
lean_dec(v___x_3389_);
v___x_3392_ = lean_box(0);
v_isShared_3393_ = v_isSharedCheck_3405_;
goto v_resetjp_3391_;
}
v_resetjp_3391_:
{
size_t v___x_3394_; size_t v___x_3395_; uint8_t v___x_3396_; 
v___x_3394_ = lean_ptr_addr(v_fn_3359_);
v___x_3395_ = lean_ptr_addr(v_a_3388_);
v___x_3396_ = lean_usize_dec_eq(v___x_3394_, v___x_3395_);
if (v___x_3396_ == 0)
{
lean_object* v___x_3397_; 
lean_del_object(v___x_3392_);
lean_dec_ref_known(v_e_3349_, 2);
v___x_3397_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(v_a_3388_, v_a_3390_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
v___y_3385_ = v___x_3397_;
goto v___jp_3384_;
}
else
{
size_t v___x_3398_; size_t v___x_3399_; uint8_t v___x_3400_; 
v___x_3398_ = lean_ptr_addr(v_arg_3360_);
v___x_3399_ = lean_ptr_addr(v_a_3390_);
v___x_3400_ = lean_usize_dec_eq(v___x_3398_, v___x_3399_);
if (v___x_3400_ == 0)
{
lean_object* v___x_3401_; 
lean_del_object(v___x_3392_);
lean_dec_ref_known(v_e_3349_, 2);
v___x_3401_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(v_a_3388_, v_a_3390_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
v___y_3385_ = v___x_3401_;
goto v___jp_3384_;
}
else
{
lean_object* v___x_3403_; 
lean_dec(v_a_3390_);
lean_dec(v_a_3388_);
lean_inc_ref(v_e_3349_);
if (v_isShared_3393_ == 0)
{
lean_ctor_set(v___x_3392_, 0, v_e_3349_);
v___x_3403_ = v___x_3392_;
goto v_reusejp_3402_;
}
else
{
lean_object* v_reuseFailAlloc_3404_; 
v_reuseFailAlloc_3404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3404_, 0, v_e_3349_);
v___x_3403_ = v_reuseFailAlloc_3404_;
goto v_reusejp_3402_;
}
v_reusejp_3402_:
{
v___y_3362_ = v___x_3403_;
v_a_3363_ = v_e_3349_;
goto v___jp_3361_;
}
}
}
}
}
else
{
lean_dec(v_a_3388_);
lean_dec_ref(v_arg_3360_);
lean_dec_ref_known(v_e_3349_, 2);
lean_dec_ref(v_fn_3359_);
return v___x_3389_;
}
}
else
{
lean_dec_ref(v_arg_3360_);
lean_dec_ref_known(v_e_3349_, 2);
lean_dec_ref(v_fn_3359_);
return v___x_3387_;
}
v___jp_3361_:
{
lean_object* v_numCandidates_3364_; lean_object* v___x_3365_; uint8_t v___x_3366_; 
v_numCandidates_3364_ = lean_ctor_get(v_a_3350_, 1);
v___x_3365_ = lean_unsigned_to_nat(0u);
v___x_3366_ = lean_nat_dec_lt(v___x_3365_, v_numCandidates_3364_);
if (v___x_3366_ == 0)
{
lean_dec_ref(v_a_3363_);
lean_dec_ref(v_arg_3360_);
lean_dec_ref(v_fn_3359_);
return v___y_3362_;
}
else
{
lean_object* v___x_3367_; 
lean_dec_ref(v___y_3362_);
v___x_3367_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkApp(v_fn_3359_, v_arg_3360_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3367_) == 0)
{
lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3374_; 
v_isSharedCheck_3374_ = !lean_is_exclusive(v___x_3367_);
if (v_isSharedCheck_3374_ == 0)
{
lean_object* v_unused_3375_; 
v_unused_3375_ = lean_ctor_get(v___x_3367_, 0);
lean_dec(v_unused_3375_);
v___x_3369_ = v___x_3367_;
v_isShared_3370_ = v_isSharedCheck_3374_;
goto v_resetjp_3368_;
}
else
{
lean_dec(v___x_3367_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3374_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
lean_object* v___x_3372_; 
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 0, v_a_3363_);
v___x_3372_ = v___x_3369_;
goto v_reusejp_3371_;
}
else
{
lean_object* v_reuseFailAlloc_3373_; 
v_reuseFailAlloc_3373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3373_, 0, v_a_3363_);
v___x_3372_ = v_reuseFailAlloc_3373_;
goto v_reusejp_3371_;
}
v_reusejp_3371_:
{
return v___x_3372_;
}
}
}
else
{
lean_object* v_a_3376_; lean_object* v___x_3378_; uint8_t v_isShared_3379_; uint8_t v_isSharedCheck_3383_; 
lean_dec_ref(v_a_3363_);
v_a_3376_ = lean_ctor_get(v___x_3367_, 0);
v_isSharedCheck_3383_ = !lean_is_exclusive(v___x_3367_);
if (v_isSharedCheck_3383_ == 0)
{
v___x_3378_ = v___x_3367_;
v_isShared_3379_ = v_isSharedCheck_3383_;
goto v_resetjp_3377_;
}
else
{
lean_inc(v_a_3376_);
lean_dec(v___x_3367_);
v___x_3378_ = lean_box(0);
v_isShared_3379_ = v_isSharedCheck_3383_;
goto v_resetjp_3377_;
}
v_resetjp_3377_:
{
lean_object* v___x_3381_; 
if (v_isShared_3379_ == 0)
{
v___x_3381_ = v___x_3378_;
goto v_reusejp_3380_;
}
else
{
lean_object* v_reuseFailAlloc_3382_; 
v_reuseFailAlloc_3382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3382_, 0, v_a_3376_);
v___x_3381_ = v_reuseFailAlloc_3382_;
goto v_reusejp_3380_;
}
v_reusejp_3380_:
{
return v___x_3381_;
}
}
}
}
}
v___jp_3384_:
{
if (lean_ptr_tag(v___y_3385_) == 0)
{
lean_object* v_a_3386_; 
v_a_3386_ = lean_ctor_get(v___y_3385_, 0);
lean_inc(v_a_3386_);
v___y_3362_ = v___y_3385_;
v_a_3363_ = v_a_3386_;
goto v___jp_3361_;
}
else
{
lean_dec_ref(v_arg_3360_);
lean_dec_ref(v_fn_3359_);
return v___y_3385_;
}
}
}
case 10:
{
lean_object* v_data_3406_; lean_object* v_expr_3407_; lean_object* v___x_3408_; 
v_data_3406_ = lean_ctor_get(v_e_3349_, 0);
v_expr_3407_ = lean_ctor_get(v_e_3349_, 1);
lean_inc_ref(v_expr_3407_);
v___x_3408_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_expr_3407_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3408_) == 0)
{
lean_object* v_a_3409_; lean_object* v___x_3411_; uint8_t v_isShared_3412_; uint8_t v_isSharedCheck_3420_; 
v_a_3409_ = lean_ctor_get(v___x_3408_, 0);
v_isSharedCheck_3420_ = !lean_is_exclusive(v___x_3408_);
if (v_isSharedCheck_3420_ == 0)
{
v___x_3411_ = v___x_3408_;
v_isShared_3412_ = v_isSharedCheck_3420_;
goto v_resetjp_3410_;
}
else
{
lean_inc(v_a_3409_);
lean_dec(v___x_3408_);
v___x_3411_ = lean_box(0);
v_isShared_3412_ = v_isSharedCheck_3420_;
goto v_resetjp_3410_;
}
v_resetjp_3410_:
{
size_t v___x_3413_; size_t v___x_3414_; uint8_t v___x_3415_; 
v___x_3413_ = lean_ptr_addr(v_expr_3407_);
v___x_3414_ = lean_ptr_addr(v_a_3409_);
v___x_3415_ = lean_usize_dec_eq(v___x_3413_, v___x_3414_);
if (v___x_3415_ == 0)
{
lean_object* v___x_3416_; 
lean_inc(v_data_3406_);
lean_del_object(v___x_3411_);
lean_dec_ref_known(v_e_3349_, 2);
v___x_3416_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg(v_data_3406_, v_a_3409_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
return v___x_3416_;
}
else
{
lean_object* v___x_3418_; 
lean_dec(v_a_3409_);
if (v_isShared_3412_ == 0)
{
lean_ctor_set(v___x_3411_, 0, v_e_3349_);
v___x_3418_ = v___x_3411_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v_e_3349_);
v___x_3418_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
return v___x_3418_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3349_, 2);
return v___x_3408_;
}
}
case 11:
{
lean_object* v_typeName_3421_; lean_object* v_idx_3422_; lean_object* v_struct_3423_; lean_object* v___y_3425_; lean_object* v_a_3426_; lean_object* v___x_3442_; 
v_typeName_3421_ = lean_ctor_get(v_e_3349_, 0);
v_idx_3422_ = lean_ctor_get(v_e_3349_, 1);
v_struct_3423_ = lean_ctor_get(v_e_3349_, 2);
lean_inc_ref(v_struct_3423_);
v___x_3442_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_struct_3423_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3442_) == 0)
{
lean_object* v_a_3443_; lean_object* v___x_3445_; uint8_t v_isShared_3446_; uint8_t v_isSharedCheck_3455_; 
v_a_3443_ = lean_ctor_get(v___x_3442_, 0);
v_isSharedCheck_3455_ = !lean_is_exclusive(v___x_3442_);
if (v_isSharedCheck_3455_ == 0)
{
v___x_3445_ = v___x_3442_;
v_isShared_3446_ = v_isSharedCheck_3455_;
goto v_resetjp_3444_;
}
else
{
lean_inc(v_a_3443_);
lean_dec(v___x_3442_);
v___x_3445_ = lean_box(0);
v_isShared_3446_ = v_isSharedCheck_3455_;
goto v_resetjp_3444_;
}
v_resetjp_3444_:
{
size_t v___x_3447_; size_t v___x_3448_; uint8_t v___x_3449_; 
v___x_3447_ = lean_ptr_addr(v_struct_3423_);
v___x_3448_ = lean_ptr_addr(v_a_3443_);
v___x_3449_ = lean_usize_dec_eq(v___x_3447_, v___x_3448_);
if (v___x_3449_ == 0)
{
lean_object* v___x_3450_; 
lean_del_object(v___x_3445_);
lean_inc(v_idx_3422_);
lean_inc(v_typeName_3421_);
v___x_3450_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg(v_typeName_3421_, v_idx_3422_, v_a_3443_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3450_) == 0)
{
lean_object* v_a_3451_; 
v_a_3451_ = lean_ctor_get(v___x_3450_, 0);
lean_inc(v_a_3451_);
v___y_3425_ = v___x_3450_;
v_a_3426_ = v_a_3451_;
goto v___jp_3424_;
}
else
{
lean_dec_ref_known(v_e_3349_, 3);
return v___x_3450_;
}
}
else
{
lean_object* v___x_3453_; 
lean_dec(v_a_3443_);
lean_inc_ref(v_e_3349_);
if (v_isShared_3446_ == 0)
{
lean_ctor_set(v___x_3445_, 0, v_e_3349_);
v___x_3453_ = v___x_3445_;
goto v_reusejp_3452_;
}
else
{
lean_object* v_reuseFailAlloc_3454_; 
v_reuseFailAlloc_3454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3454_, 0, v_e_3349_);
v___x_3453_ = v_reuseFailAlloc_3454_;
goto v_reusejp_3452_;
}
v_reusejp_3452_:
{
lean_inc_ref(v_e_3349_);
v___y_3425_ = v___x_3453_;
v_a_3426_ = v_e_3349_;
goto v___jp_3424_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3349_, 3);
return v___x_3442_;
}
v___jp_3424_:
{
lean_object* v_numCandidates_3427_; lean_object* v_cleanSuffix_3428_; lean_object* v___x_3429_; uint8_t v___x_3430_; 
v_numCandidates_3427_ = lean_ctor_get(v_a_3350_, 1);
v_cleanSuffix_3428_ = lean_ctor_get(v_a_3350_, 2);
v___x_3429_ = lean_unsigned_to_nat(0u);
v___x_3430_ = lean_nat_dec_lt(v___x_3429_, v_numCandidates_3427_);
if (v___x_3430_ == 0)
{
lean_dec_ref(v_a_3426_);
lean_dec_ref_known(v_e_3349_, 3);
return v___y_3425_;
}
else
{
lean_object* v___x_3431_; uint8_t v___x_3432_; 
v___x_3431_ = l_Lean_Expr_looseBVarRange(v_struct_3423_);
v___x_3432_ = lean_nat_dec_le(v___x_3431_, v_cleanSuffix_3428_);
lean_dec(v___x_3431_);
if (v___x_3432_ == 0)
{
lean_object* v___x_3433_; 
lean_dec_ref(v___y_3425_);
v___x_3433_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeFallback(v_e_3349_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3433_) == 0)
{
lean_object* v___x_3435_; uint8_t v_isShared_3436_; uint8_t v_isSharedCheck_3440_; 
v_isSharedCheck_3440_ = !lean_is_exclusive(v___x_3433_);
if (v_isSharedCheck_3440_ == 0)
{
lean_object* v_unused_3441_; 
v_unused_3441_ = lean_ctor_get(v___x_3433_, 0);
lean_dec(v_unused_3441_);
v___x_3435_ = v___x_3433_;
v_isShared_3436_ = v_isSharedCheck_3440_;
goto v_resetjp_3434_;
}
else
{
lean_dec(v___x_3433_);
v___x_3435_ = lean_box(0);
v_isShared_3436_ = v_isSharedCheck_3440_;
goto v_resetjp_3434_;
}
v_resetjp_3434_:
{
lean_object* v___x_3438_; 
if (v_isShared_3436_ == 0)
{
lean_ctor_set(v___x_3435_, 0, v_a_3426_);
v___x_3438_ = v___x_3435_;
goto v_reusejp_3437_;
}
else
{
lean_object* v_reuseFailAlloc_3439_; 
v_reuseFailAlloc_3439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3439_, 0, v_a_3426_);
v___x_3438_ = v_reuseFailAlloc_3439_;
goto v_reusejp_3437_;
}
v_reusejp_3437_:
{
return v___x_3438_;
}
}
}
else
{
lean_dec_ref(v_a_3426_);
return v___x_3433_;
}
}
else
{
lean_dec_ref(v_a_3426_);
lean_dec_ref_known(v_e_3349_, 3);
return v___y_3425_;
}
}
}
}
case 6:
{
lean_object* v_binderName_3456_; lean_object* v_binderType_3457_; lean_object* v_body_3458_; uint8_t v_binderInfo_3459_; lean_object* v___x_3460_; 
v_binderName_3456_ = lean_ctor_get(v_e_3349_, 0);
lean_inc(v_binderName_3456_);
v_binderType_3457_ = lean_ctor_get(v_e_3349_, 1);
lean_inc_ref_n(v_binderType_3457_, 2);
v_body_3458_ = lean_ctor_get(v_e_3349_, 2);
lean_inc_ref(v_body_3458_);
v_binderInfo_3459_ = lean_ctor_get_uint8(v_e_3349_, sizeof(void*)*3 + 8);
v___x_3460_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_binderType_3457_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3460_) == 0)
{
lean_object* v_a_3461_; lean_object* v___x_3462_; lean_object* v___f_3463_; lean_object* v___x_3464_; 
v_a_3461_ = lean_ctor_get(v___x_3460_, 0);
lean_inc_n(v_a_3461_, 2);
lean_dec_ref_known(v___x_3460_, 1);
v___x_3462_ = lean_box(v_binderInfo_3459_);
lean_inc(v_binderName_3456_);
lean_inc_ref(v_binderType_3457_);
v___f_3463_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0___boxed), 16, 6);
lean_closure_set(v___f_3463_, 0, v_body_3458_);
lean_closure_set(v___f_3463_, 1, v_binderType_3457_);
lean_closure_set(v___f_3463_, 2, v_a_3461_);
lean_closure_set(v___f_3463_, 3, v_binderName_3456_);
lean_closure_set(v___f_3463_, 4, v___x_3462_);
lean_closure_set(v___f_3463_, 5, v_e_3349_);
v___x_3464_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_a_3461_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3464_) == 0)
{
lean_object* v_a_3465_; lean_object* v___x_3466_; 
v_a_3465_ = lean_ctor_get(v___x_3464_, 0);
lean_inc_n(v_a_3465_, 2);
lean_dec_ref_known(v___x_3464_, 1);
v___x_3466_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(v_binderType_3457_, v_a_3465_, v_a_3350_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3466_) == 0)
{
lean_object* v_cleanSuffix_3467_; lean_object* v___x_3468_; uint8_t v___y_3470_; lean_object* v___x_3473_; uint8_t v___x_3474_; 
lean_dec_ref_known(v___x_3466_, 1);
v_cleanSuffix_3467_ = lean_ctor_get(v_a_3350_, 2);
v___x_3468_ = lean_box(0);
v___x_3473_ = l_Lean_Expr_looseBVarRange(v_binderType_3457_);
lean_dec_ref(v_binderType_3457_);
v___x_3474_ = lean_nat_dec_le(v___x_3473_, v_cleanSuffix_3467_);
lean_dec(v___x_3473_);
if (v___x_3474_ == 0)
{
uint8_t v___x_3475_; 
v___x_3475_ = 1;
v___y_3470_ = v___x_3475_;
goto v___jp_3469_;
}
else
{
uint8_t v___x_3476_; 
v___x_3476_ = 0;
v___y_3470_ = v___x_3476_;
goto v___jp_3469_;
}
v___jp_3469_:
{
uint8_t v___x_3471_; lean_object* v___x_3472_; 
v___x_3471_ = 0;
v___x_3472_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_binderName_3456_, v_a_3465_, v___x_3468_, v___y_3470_, v___x_3471_, v___f_3463_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
return v___x_3472_;
}
}
else
{
lean_object* v_a_3477_; lean_object* v___x_3479_; uint8_t v_isShared_3480_; uint8_t v_isSharedCheck_3484_; 
lean_dec(v_a_3465_);
lean_dec_ref(v___f_3463_);
lean_dec_ref(v_binderType_3457_);
lean_dec(v_binderName_3456_);
v_a_3477_ = lean_ctor_get(v___x_3466_, 0);
v_isSharedCheck_3484_ = !lean_is_exclusive(v___x_3466_);
if (v_isSharedCheck_3484_ == 0)
{
v___x_3479_ = v___x_3466_;
v_isShared_3480_ = v_isSharedCheck_3484_;
goto v_resetjp_3478_;
}
else
{
lean_inc(v_a_3477_);
lean_dec(v___x_3466_);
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
else
{
lean_dec_ref(v___f_3463_);
lean_dec_ref(v_binderType_3457_);
lean_dec(v_binderName_3456_);
return v___x_3464_;
}
}
else
{
lean_dec_ref(v_body_3458_);
lean_dec_ref(v_binderType_3457_);
lean_dec(v_binderName_3456_);
lean_dec_ref_known(v_e_3349_, 3);
return v___x_3460_;
}
}
case 7:
{
lean_object* v___x_3485_; 
v___x_3485_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall(v_e_3349_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
return v___x_3485_;
}
case 8:
{
lean_object* v_declName_3486_; lean_object* v_type_3487_; lean_object* v_value_3488_; lean_object* v_body_3489_; uint8_t v_nondep_3490_; lean_object* v___x_3491_; 
v_declName_3486_ = lean_ctor_get(v_e_3349_, 0);
lean_inc(v_declName_3486_);
v_type_3487_ = lean_ctor_get(v_e_3349_, 1);
lean_inc_ref_n(v_type_3487_, 2);
v_value_3488_ = lean_ctor_get(v_e_3349_, 2);
lean_inc_ref(v_value_3488_);
v_body_3489_ = lean_ctor_get(v_e_3349_, 3);
lean_inc_ref(v_body_3489_);
v_nondep_3490_ = lean_ctor_get_uint8(v_e_3349_, sizeof(void*)*4 + 8);
v___x_3491_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_type_3487_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3491_) == 0)
{
lean_object* v_a_3492_; lean_object* v___x_3493_; 
v_a_3492_ = lean_ctor_get(v___x_3491_, 0);
lean_inc(v_a_3492_);
lean_dec_ref_known(v___x_3491_, 1);
lean_inc_ref(v_value_3488_);
v___x_3493_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_value_3488_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3493_) == 0)
{
lean_object* v_a_3494_; lean_object* v___x_3495_; 
v_a_3494_ = lean_ctor_get(v___x_3493_, 0);
lean_inc(v_a_3494_);
lean_dec_ref_known(v___x_3493_, 1);
lean_inc(v_a_3492_);
v___x_3495_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_a_3492_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3495_) == 0)
{
lean_object* v_a_3496_; lean_object* v___x_3498_; uint8_t v_isShared_3499_; uint8_t v_isSharedCheck_3580_; 
v_a_3496_ = lean_ctor_get(v___x_3495_, 0);
v_isSharedCheck_3580_ = !lean_is_exclusive(v___x_3495_);
if (v_isSharedCheck_3580_ == 0)
{
v___x_3498_ = v___x_3495_;
v_isShared_3499_ = v_isSharedCheck_3580_;
goto v_resetjp_3497_;
}
else
{
lean_inc(v_a_3496_);
lean_dec(v___x_3495_);
v___x_3498_ = lean_box(0);
v_isShared_3499_ = v_isSharedCheck_3580_;
goto v_resetjp_3497_;
}
v_resetjp_3497_:
{
lean_object* v_numCandidates_3500_; lean_object* v_cleanSuffix_3501_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3505_; uint8_t v___y_3506_; lean_object* v___y_3507_; lean_object* v___y_3508_; lean_object* v___y_3509_; lean_object* v___y_3510_; lean_object* v___y_3511_; lean_object* v___y_3512_; uint8_t v___y_3513_; lean_object* v___y_3529_; lean_object* v___y_3530_; lean_object* v___y_3531_; lean_object* v___y_3532_; lean_object* v___y_3533_; lean_object* v___y_3534_; lean_object* v___y_3535_; lean_object* v___y_3536_; lean_object* v___x_3543_; uint8_t v___x_3544_; 
v_numCandidates_3500_ = lean_ctor_get(v_a_3350_, 1);
v_cleanSuffix_3501_ = lean_ctor_get(v_a_3350_, 2);
v___x_3543_ = lean_unsigned_to_nat(0u);
v___x_3544_ = lean_nat_dec_lt(v___x_3543_, v_numCandidates_3500_);
if (v___x_3544_ == 0)
{
v___y_3529_ = v_a_3350_;
v___y_3530_ = v_a_3351_;
v___y_3531_ = v_a_3352_;
v___y_3532_ = v_a_3353_;
v___y_3533_ = v_a_3354_;
v___y_3534_ = v_a_3355_;
v___y_3535_ = v_a_3356_;
v___y_3536_ = v_a_3357_;
goto v___jp_3528_;
}
else
{
lean_object* v___x_3545_; 
lean_inc(v_a_3496_);
v___x_3545_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDomain___redArg(v_type_3487_, v_a_3496_, v_a_3350_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3545_) == 0)
{
lean_object* v___x_3568_; uint8_t v___x_3569_; 
lean_dec_ref_known(v___x_3545_, 1);
v___x_3568_ = l_Lean_Expr_looseBVarRange(v_type_3487_);
v___x_3569_ = lean_nat_dec_le(v___x_3568_, v_cleanSuffix_3501_);
lean_dec(v___x_3568_);
if (v___x_3569_ == 0)
{
goto v___jp_3546_;
}
else
{
lean_object* v___x_3570_; uint8_t v___x_3571_; 
v___x_3570_ = l_Lean_Expr_looseBVarRange(v_value_3488_);
v___x_3571_ = lean_nat_dec_le(v___x_3570_, v_cleanSuffix_3501_);
lean_dec(v___x_3570_);
if (v___x_3571_ == 0)
{
goto v___jp_3546_;
}
else
{
v___y_3529_ = v_a_3350_;
v___y_3530_ = v_a_3351_;
v___y_3531_ = v_a_3352_;
v___y_3532_ = v_a_3353_;
v___y_3533_ = v_a_3354_;
v___y_3534_ = v_a_3355_;
v___y_3535_ = v_a_3356_;
v___y_3536_ = v_a_3357_;
goto v___jp_3528_;
}
}
v___jp_3546_:
{
uint8_t v___x_3547_; 
v___x_3547_ = l_Lean_Expr_isLambda(v_value_3488_);
if (v___x_3547_ == 0)
{
lean_object* v___x_3548_; 
lean_inc_ref(v_value_3488_);
v___x_3548_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO(v_value_3488_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3548_) == 0)
{
lean_object* v_a_3549_; lean_object* v___x_3550_; 
v_a_3549_ = lean_ctor_get(v___x_3548_, 0);
lean_inc(v_a_3549_);
lean_dec_ref_known(v___x_3548_, 1);
lean_inc(v_a_3496_);
v___x_3550_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq(v_a_3549_, v_a_3496_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3550_) == 0)
{
lean_dec_ref_known(v___x_3550_, 1);
v___y_3529_ = v_a_3350_;
v___y_3530_ = v_a_3351_;
v___y_3531_ = v_a_3352_;
v___y_3532_ = v_a_3353_;
v___y_3533_ = v_a_3354_;
v___y_3534_ = v_a_3355_;
v___y_3535_ = v_a_3356_;
v___y_3536_ = v_a_3357_;
goto v___jp_3528_;
}
else
{
lean_object* v_a_3551_; lean_object* v___x_3553_; uint8_t v_isShared_3554_; uint8_t v_isSharedCheck_3558_; 
lean_del_object(v___x_3498_);
lean_dec(v_a_3496_);
lean_dec(v_a_3494_);
lean_dec(v_a_3492_);
lean_dec_ref(v_body_3489_);
lean_dec_ref(v_value_3488_);
lean_dec_ref(v_type_3487_);
lean_dec(v_declName_3486_);
lean_dec_ref_known(v_e_3349_, 4);
v_a_3551_ = lean_ctor_get(v___x_3550_, 0);
v_isSharedCheck_3558_ = !lean_is_exclusive(v___x_3550_);
if (v_isSharedCheck_3558_ == 0)
{
v___x_3553_ = v___x_3550_;
v_isShared_3554_ = v_isSharedCheck_3558_;
goto v_resetjp_3552_;
}
else
{
lean_inc(v_a_3551_);
lean_dec(v___x_3550_);
v___x_3553_ = lean_box(0);
v_isShared_3554_ = v_isSharedCheck_3558_;
goto v_resetjp_3552_;
}
v_resetjp_3552_:
{
lean_object* v___x_3556_; 
if (v_isShared_3554_ == 0)
{
v___x_3556_ = v___x_3553_;
goto v_reusejp_3555_;
}
else
{
lean_object* v_reuseFailAlloc_3557_; 
v_reuseFailAlloc_3557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3557_, 0, v_a_3551_);
v___x_3556_ = v_reuseFailAlloc_3557_;
goto v_reusejp_3555_;
}
v_reusejp_3555_:
{
return v___x_3556_;
}
}
}
}
else
{
lean_del_object(v___x_3498_);
lean_dec(v_a_3496_);
lean_dec(v_a_3494_);
lean_dec(v_a_3492_);
lean_dec_ref(v_body_3489_);
lean_dec_ref(v_value_3488_);
lean_dec_ref(v_type_3487_);
lean_dec(v_declName_3486_);
lean_dec_ref_known(v_e_3349_, 4);
return v___x_3548_;
}
}
else
{
lean_object* v___x_3559_; 
lean_inc(v_a_3496_);
lean_inc_ref(v_value_3488_);
v___x_3559_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkFun(v_value_3488_, v_a_3496_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
if (lean_ptr_tag(v___x_3559_) == 0)
{
lean_dec_ref_known(v___x_3559_, 1);
v___y_3529_ = v_a_3350_;
v___y_3530_ = v_a_3351_;
v___y_3531_ = v_a_3352_;
v___y_3532_ = v_a_3353_;
v___y_3533_ = v_a_3354_;
v___y_3534_ = v_a_3355_;
v___y_3535_ = v_a_3356_;
v___y_3536_ = v_a_3357_;
goto v___jp_3528_;
}
else
{
lean_object* v_a_3560_; lean_object* v___x_3562_; uint8_t v_isShared_3563_; uint8_t v_isSharedCheck_3567_; 
lean_del_object(v___x_3498_);
lean_dec(v_a_3496_);
lean_dec(v_a_3494_);
lean_dec(v_a_3492_);
lean_dec_ref(v_body_3489_);
lean_dec_ref(v_value_3488_);
lean_dec_ref(v_type_3487_);
lean_dec(v_declName_3486_);
lean_dec_ref_known(v_e_3349_, 4);
v_a_3560_ = lean_ctor_get(v___x_3559_, 0);
v_isSharedCheck_3567_ = !lean_is_exclusive(v___x_3559_);
if (v_isSharedCheck_3567_ == 0)
{
v___x_3562_ = v___x_3559_;
v_isShared_3563_ = v_isSharedCheck_3567_;
goto v_resetjp_3561_;
}
else
{
lean_inc(v_a_3560_);
lean_dec(v___x_3559_);
v___x_3562_ = lean_box(0);
v_isShared_3563_ = v_isSharedCheck_3567_;
goto v_resetjp_3561_;
}
v_resetjp_3561_:
{
lean_object* v___x_3565_; 
if (v_isShared_3563_ == 0)
{
v___x_3565_ = v___x_3562_;
goto v_reusejp_3564_;
}
else
{
lean_object* v_reuseFailAlloc_3566_; 
v_reuseFailAlloc_3566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3566_, 0, v_a_3560_);
v___x_3565_ = v_reuseFailAlloc_3566_;
goto v_reusejp_3564_;
}
v_reusejp_3564_:
{
return v___x_3565_;
}
}
}
}
}
}
else
{
lean_object* v_a_3572_; lean_object* v___x_3574_; uint8_t v_isShared_3575_; uint8_t v_isSharedCheck_3579_; 
lean_del_object(v___x_3498_);
lean_dec(v_a_3496_);
lean_dec(v_a_3494_);
lean_dec(v_a_3492_);
lean_dec_ref(v_body_3489_);
lean_dec_ref(v_value_3488_);
lean_dec_ref(v_type_3487_);
lean_dec(v_declName_3486_);
lean_dec_ref_known(v_e_3349_, 4);
v_a_3572_ = lean_ctor_get(v___x_3545_, 0);
v_isSharedCheck_3579_ = !lean_is_exclusive(v___x_3545_);
if (v_isSharedCheck_3579_ == 0)
{
v___x_3574_ = v___x_3545_;
v_isShared_3575_ = v_isSharedCheck_3579_;
goto v_resetjp_3573_;
}
else
{
lean_inc(v_a_3572_);
lean_dec(v___x_3545_);
v___x_3574_ = lean_box(0);
v_isShared_3575_ = v_isSharedCheck_3579_;
goto v_resetjp_3573_;
}
v_resetjp_3573_:
{
lean_object* v___x_3577_; 
if (v_isShared_3575_ == 0)
{
v___x_3577_ = v___x_3574_;
goto v_reusejp_3576_;
}
else
{
lean_object* v_reuseFailAlloc_3578_; 
v_reuseFailAlloc_3578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3578_, 0, v_a_3572_);
v___x_3577_ = v_reuseFailAlloc_3578_;
goto v_reusejp_3576_;
}
v_reusejp_3576_:
{
return v___x_3577_;
}
}
}
}
v___jp_3502_:
{
lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___f_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3520_; 
v___x_3514_ = lean_box(v_nondep_3490_);
v___x_3515_ = lean_box(v___y_3513_);
lean_inc(v_declName_3486_);
lean_inc_ref(v_type_3487_);
v___f_3516_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__1___boxed), 19, 9);
lean_closure_set(v___f_3516_, 0, v_body_3489_);
lean_closure_set(v___f_3516_, 1, v_type_3487_);
lean_closure_set(v___f_3516_, 2, v_a_3492_);
lean_closure_set(v___f_3516_, 3, v_declName_3486_);
lean_closure_set(v___f_3516_, 4, v_a_3494_);
lean_closure_set(v___f_3516_, 5, v___x_3514_);
lean_closure_set(v___f_3516_, 6, v_value_3488_);
lean_closure_set(v___f_3516_, 7, v_e_3349_);
lean_closure_set(v___f_3516_, 8, v___x_3515_);
v___x_3517_ = lean_box(v_nondep_3490_);
v___x_3518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3518_, 0, v___y_3512_);
lean_ctor_set(v___x_3518_, 1, v___x_3517_);
if (v_isShared_3499_ == 0)
{
lean_ctor_set_tag(v___x_3498_, 1);
lean_ctor_set(v___x_3498_, 0, v___x_3518_);
v___x_3520_ = v___x_3498_;
goto v_reusejp_3519_;
}
else
{
lean_object* v_reuseFailAlloc_3527_; 
v_reuseFailAlloc_3527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3527_, 0, v___x_3518_);
v___x_3520_ = v_reuseFailAlloc_3527_;
goto v_reusejp_3519_;
}
v_reusejp_3519_:
{
if (v___y_3506_ == 0)
{
lean_object* v___x_3521_; uint8_t v___x_3522_; 
v___x_3521_ = l_Lean_Expr_looseBVarRange(v_type_3487_);
lean_dec_ref(v_type_3487_);
v___x_3522_ = lean_nat_dec_le(v___x_3521_, v_cleanSuffix_3501_);
lean_dec(v___x_3521_);
if (v___x_3522_ == 0)
{
uint8_t v___x_3523_; lean_object* v___x_3524_; 
v___x_3523_ = 1;
v___x_3524_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_declName_3486_, v_a_3496_, v___x_3520_, v___x_3523_, v___y_3513_, v___f_3516_, v___y_3511_, v___y_3508_, v___y_3510_, v___y_3505_, v___y_3503_, v___y_3509_, v___y_3507_, v___y_3504_);
return v___x_3524_;
}
else
{
lean_object* v___x_3525_; 
v___x_3525_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_declName_3486_, v_a_3496_, v___x_3520_, v___y_3506_, v___y_3513_, v___f_3516_, v___y_3511_, v___y_3508_, v___y_3510_, v___y_3505_, v___y_3503_, v___y_3509_, v___y_3507_, v___y_3504_);
return v___x_3525_;
}
}
else
{
lean_object* v___x_3526_; 
lean_dec_ref(v_type_3487_);
v___x_3526_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg(v_declName_3486_, v_a_3496_, v___x_3520_, v___y_3506_, v___y_3513_, v___f_3516_, v___y_3511_, v___y_3508_, v___y_3510_, v___y_3505_, v___y_3503_, v___y_3509_, v___y_3507_, v___y_3504_);
return v___x_3526_;
}
}
}
v___jp_3528_:
{
lean_object* v___x_3537_; 
lean_inc(v_a_3494_);
v___x_3537_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_substEnv(v_a_3494_, v___y_3529_, v___y_3530_, v___y_3531_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_, v___y_3536_);
if (lean_ptr_tag(v___x_3537_) == 0)
{
if (v_nondep_3490_ == 0)
{
lean_object* v_a_3538_; uint8_t v___x_3539_; uint8_t v___x_3540_; 
v_a_3538_ = lean_ctor_get(v___x_3537_, 0);
lean_inc(v_a_3538_);
lean_dec_ref_known(v___x_3537_, 1);
v___x_3539_ = 1;
v___x_3540_ = l_Lean_Expr_hasExprMVar(v_e_3349_);
if (v___x_3540_ == 0)
{
v___y_3503_ = v___y_3533_;
v___y_3504_ = v___y_3536_;
v___y_3505_ = v___y_3532_;
v___y_3506_ = v___x_3539_;
v___y_3507_ = v___y_3535_;
v___y_3508_ = v___y_3530_;
v___y_3509_ = v___y_3534_;
v___y_3510_ = v___y_3531_;
v___y_3511_ = v___y_3529_;
v___y_3512_ = v_a_3538_;
v___y_3513_ = v___x_3539_;
goto v___jp_3502_;
}
else
{
v___y_3503_ = v___y_3533_;
v___y_3504_ = v___y_3536_;
v___y_3505_ = v___y_3532_;
v___y_3506_ = v___x_3539_;
v___y_3507_ = v___y_3535_;
v___y_3508_ = v___y_3530_;
v___y_3509_ = v___y_3534_;
v___y_3510_ = v___y_3531_;
v___y_3511_ = v___y_3529_;
v___y_3512_ = v_a_3538_;
v___y_3513_ = v_nondep_3490_;
goto v___jp_3502_;
}
}
else
{
lean_object* v_a_3541_; uint8_t v___x_3542_; 
v_a_3541_ = lean_ctor_get(v___x_3537_, 0);
lean_inc(v_a_3541_);
lean_dec_ref_known(v___x_3537_, 1);
v___x_3542_ = 0;
v___y_3503_ = v___y_3533_;
v___y_3504_ = v___y_3536_;
v___y_3505_ = v___y_3532_;
v___y_3506_ = v___x_3542_;
v___y_3507_ = v___y_3535_;
v___y_3508_ = v___y_3530_;
v___y_3509_ = v___y_3534_;
v___y_3510_ = v___y_3531_;
v___y_3511_ = v___y_3529_;
v___y_3512_ = v_a_3541_;
v___y_3513_ = v___x_3542_;
goto v___jp_3502_;
}
}
else
{
lean_del_object(v___x_3498_);
lean_dec(v_a_3496_);
lean_dec(v_a_3494_);
lean_dec(v_a_3492_);
lean_dec_ref(v_body_3489_);
lean_dec_ref(v_value_3488_);
lean_dec_ref(v_type_3487_);
lean_dec(v_declName_3486_);
lean_dec_ref_known(v_e_3349_, 4);
return v___x_3537_;
}
}
}
}
else
{
lean_dec(v_a_3494_);
lean_dec(v_a_3492_);
lean_dec_ref(v_body_3489_);
lean_dec_ref(v_value_3488_);
lean_dec_ref(v_type_3487_);
lean_dec(v_declName_3486_);
lean_dec_ref_known(v_e_3349_, 4);
return v___x_3495_;
}
}
else
{
lean_dec(v_a_3492_);
lean_dec_ref(v_body_3489_);
lean_dec_ref(v_value_3488_);
lean_dec_ref(v_type_3487_);
lean_dec_ref_known(v_e_3349_, 4);
lean_dec(v_declName_3486_);
return v___x_3493_;
}
}
else
{
lean_dec_ref(v_body_3489_);
lean_dec_ref(v_value_3488_);
lean_dec_ref(v_type_3487_);
lean_dec_ref_known(v_e_3349_, 4);
lean_dec(v_declName_3486_);
return v___x_3491_;
}
}
default: 
{
lean_object* v___x_3581_; lean_object* v___x_3582_; 
lean_dec_ref(v_e_3349_);
v___x_3581_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___closed__1);
v___x_3582_ = l_panic___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_inferTypeO_spec__0(v___x_3581_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_);
return v___x_3582_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg(lean_object* v_e_3583_, lean_object* v_a_3584_, lean_object* v_a_3585_, lean_object* v_a_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_){
_start:
{
lean_object* v___x_3592_; lean_object* v_visitedClosed_3593_; lean_object* v___x_3594_; 
v___x_3592_ = lean_st_ref_get(v_a_3584_);
v_visitedClosed_3593_ = lean_ctor_get(v___x_3592_, 3);
lean_inc_ref(v_visitedClosed_3593_);
lean_dec(v___x_3592_);
v___x_3594_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_visitedClosed_3593_, v_e_3583_);
lean_dec_ref(v_visitedClosed_3593_);
if (lean_obj_tag(v___x_3594_) == 1)
{
lean_object* v_val_3595_; lean_object* v___x_3597_; uint8_t v_isShared_3598_; uint8_t v_isSharedCheck_3602_; 
lean_dec_ref(v_e_3583_);
v_val_3595_ = lean_ctor_get(v___x_3594_, 0);
v_isSharedCheck_3602_ = !lean_is_exclusive(v___x_3594_);
if (v_isSharedCheck_3602_ == 0)
{
v___x_3597_ = v___x_3594_;
v_isShared_3598_ = v_isSharedCheck_3602_;
goto v_resetjp_3596_;
}
else
{
lean_inc(v_val_3595_);
lean_dec(v___x_3594_);
v___x_3597_ = lean_box(0);
v_isShared_3598_ = v_isSharedCheck_3602_;
goto v_resetjp_3596_;
}
v_resetjp_3596_:
{
lean_object* v___x_3600_; 
if (v_isShared_3598_ == 0)
{
lean_ctor_set_tag(v___x_3597_, 0);
v___x_3600_ = v___x_3597_;
goto v_reusejp_3599_;
}
else
{
lean_object* v_reuseFailAlloc_3601_; 
v_reuseFailAlloc_3601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3601_, 0, v_val_3595_);
v___x_3600_ = v_reuseFailAlloc_3601_;
goto v_reusejp_3599_;
}
v_reusejp_3599_:
{
return v___x_3600_;
}
}
}
else
{
lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v_visited_3605_; lean_object* v_types_3606_; lean_object* v_subst_3607_; lean_object* v_visitedClosed_3608_; lean_object* v_hasDepLetCache_3609_; lean_object* v_numConverted_3610_; lean_object* v___x_3612_; uint8_t v_isShared_3613_; uint8_t v_isSharedCheck_3680_; 
lean_dec(v___x_3594_);
v___x_3603_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2);
v___x_3604_ = lean_st_ref_take(v_a_3584_);
v_visited_3605_ = lean_ctor_get(v___x_3604_, 0);
v_types_3606_ = lean_ctor_get(v___x_3604_, 1);
v_subst_3607_ = lean_ctor_get(v___x_3604_, 2);
v_visitedClosed_3608_ = lean_ctor_get(v___x_3604_, 3);
v_hasDepLetCache_3609_ = lean_ctor_get(v___x_3604_, 4);
v_numConverted_3610_ = lean_ctor_get(v___x_3604_, 5);
v_isSharedCheck_3680_ = !lean_is_exclusive(v___x_3604_);
if (v_isSharedCheck_3680_ == 0)
{
v___x_3612_ = v___x_3604_;
v_isShared_3613_ = v_isSharedCheck_3680_;
goto v_resetjp_3611_;
}
else
{
lean_inc(v_numConverted_3610_);
lean_inc(v_hasDepLetCache_3609_);
lean_inc(v_visitedClosed_3608_);
lean_inc(v_subst_3607_);
lean_inc(v_types_3606_);
lean_inc(v_visited_3605_);
lean_dec(v___x_3604_);
v___x_3612_ = lean_box(0);
v_isShared_3613_ = v_isSharedCheck_3680_;
goto v_resetjp_3611_;
}
v_resetjp_3611_:
{
lean_object* v___x_3614_; lean_object* v___x_3616_; 
v___x_3614_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1);
if (v_isShared_3613_ == 0)
{
lean_ctor_set(v___x_3612_, 2, v___x_3614_);
lean_ctor_set(v___x_3612_, 1, v___x_3614_);
lean_ctor_set(v___x_3612_, 0, v___x_3614_);
v___x_3616_ = v___x_3612_;
goto v_reusejp_3615_;
}
else
{
lean_object* v_reuseFailAlloc_3679_; 
v_reuseFailAlloc_3679_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3679_, 0, v___x_3614_);
lean_ctor_set(v_reuseFailAlloc_3679_, 1, v___x_3614_);
lean_ctor_set(v_reuseFailAlloc_3679_, 2, v___x_3614_);
lean_ctor_set(v_reuseFailAlloc_3679_, 3, v_visitedClosed_3608_);
lean_ctor_set(v_reuseFailAlloc_3679_, 4, v_hasDepLetCache_3609_);
lean_ctor_set(v_reuseFailAlloc_3679_, 5, v_numConverted_3610_);
v___x_3616_ = v_reuseFailAlloc_3679_;
goto v_reusejp_3615_;
}
v_reusejp_3615_:
{
lean_object* v___x_3617_; lean_object* v_r_3618_; 
v___x_3617_ = lean_st_ref_put(v_a_3584_, v___x_3616_);
lean_inc_ref(v_e_3583_);
v_r_3618_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore(v_e_3583_, v___x_3603_, v_a_3584_, v_a_3585_, v_a_3586_, v_a_3587_, v_a_3588_, v_a_3589_, v_a_3590_);
if (lean_ptr_tag(v_r_3618_) == 0)
{
lean_object* v_a_3619_; lean_object* v___x_3621_; uint8_t v_isShared_3622_; uint8_t v_isSharedCheck_3659_; 
v_a_3619_ = lean_ctor_get(v_r_3618_, 0);
v_isSharedCheck_3659_ = !lean_is_exclusive(v_r_3618_);
if (v_isSharedCheck_3659_ == 0)
{
v___x_3621_ = v_r_3618_;
v_isShared_3622_ = v_isSharedCheck_3659_;
goto v_resetjp_3620_;
}
else
{
lean_inc(v_a_3619_);
lean_dec(v_r_3618_);
v___x_3621_ = lean_box(0);
v_isShared_3622_ = v_isSharedCheck_3659_;
goto v_resetjp_3620_;
}
v_resetjp_3620_:
{
lean_object* v___x_3624_; 
lean_inc(v_a_3619_);
if (v_isShared_3622_ == 0)
{
lean_ctor_set_tag(v___x_3621_, 1);
v___x_3624_ = v___x_3621_;
goto v_reusejp_3623_;
}
else
{
lean_object* v_reuseFailAlloc_3658_; 
v_reuseFailAlloc_3658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3658_, 0, v_a_3619_);
v___x_3624_ = v_reuseFailAlloc_3658_;
goto v_reusejp_3623_;
}
v_reusejp_3623_:
{
lean_object* v___x_3625_; 
v___x_3625_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0(v_a_3584_, v_visited_3605_, v_types_3606_, v_subst_3607_, v___x_3624_);
lean_dec_ref(v___x_3624_);
if (lean_ptr_tag(v___x_3625_) == 0)
{
lean_object* v___x_3627_; uint8_t v_isShared_3628_; uint8_t v_isSharedCheck_3648_; 
v_isSharedCheck_3648_ = !lean_is_exclusive(v___x_3625_);
if (v_isSharedCheck_3648_ == 0)
{
lean_object* v_unused_3649_; 
v_unused_3649_ = lean_ctor_get(v___x_3625_, 0);
lean_dec(v_unused_3649_);
v___x_3627_ = v___x_3625_;
v_isShared_3628_ = v_isSharedCheck_3648_;
goto v_resetjp_3626_;
}
else
{
lean_dec(v___x_3625_);
v___x_3627_ = lean_box(0);
v_isShared_3628_ = v_isSharedCheck_3648_;
goto v_resetjp_3626_;
}
v_resetjp_3626_:
{
lean_object* v___x_3629_; lean_object* v_visited_3630_; lean_object* v_types_3631_; lean_object* v_subst_3632_; lean_object* v_visitedClosed_3633_; lean_object* v_hasDepLetCache_3634_; lean_object* v_numConverted_3635_; lean_object* v___x_3637_; uint8_t v_isShared_3638_; uint8_t v_isSharedCheck_3647_; 
v___x_3629_ = lean_st_ref_take(v_a_3584_);
v_visited_3630_ = lean_ctor_get(v___x_3629_, 0);
v_types_3631_ = lean_ctor_get(v___x_3629_, 1);
v_subst_3632_ = lean_ctor_get(v___x_3629_, 2);
v_visitedClosed_3633_ = lean_ctor_get(v___x_3629_, 3);
v_hasDepLetCache_3634_ = lean_ctor_get(v___x_3629_, 4);
v_numConverted_3635_ = lean_ctor_get(v___x_3629_, 5);
v_isSharedCheck_3647_ = !lean_is_exclusive(v___x_3629_);
if (v_isSharedCheck_3647_ == 0)
{
v___x_3637_ = v___x_3629_;
v_isShared_3638_ = v_isSharedCheck_3647_;
goto v_resetjp_3636_;
}
else
{
lean_inc(v_numConverted_3635_);
lean_inc(v_hasDepLetCache_3634_);
lean_inc(v_visitedClosed_3633_);
lean_inc(v_subst_3632_);
lean_inc(v_types_3631_);
lean_inc(v_visited_3630_);
lean_dec(v___x_3629_);
v___x_3637_ = lean_box(0);
v_isShared_3638_ = v_isSharedCheck_3647_;
goto v_resetjp_3636_;
}
v_resetjp_3636_:
{
lean_object* v___x_3639_; lean_object* v___x_3641_; 
lean_inc(v_a_3619_);
v___x_3639_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_visitedClosed_3633_, v_e_3583_, v_a_3619_);
if (v_isShared_3638_ == 0)
{
lean_ctor_set(v___x_3637_, 3, v___x_3639_);
v___x_3641_ = v___x_3637_;
goto v_reusejp_3640_;
}
else
{
lean_object* v_reuseFailAlloc_3646_; 
v_reuseFailAlloc_3646_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3646_, 0, v_visited_3630_);
lean_ctor_set(v_reuseFailAlloc_3646_, 1, v_types_3631_);
lean_ctor_set(v_reuseFailAlloc_3646_, 2, v_subst_3632_);
lean_ctor_set(v_reuseFailAlloc_3646_, 3, v___x_3639_);
lean_ctor_set(v_reuseFailAlloc_3646_, 4, v_hasDepLetCache_3634_);
lean_ctor_set(v_reuseFailAlloc_3646_, 5, v_numConverted_3635_);
v___x_3641_ = v_reuseFailAlloc_3646_;
goto v_reusejp_3640_;
}
v_reusejp_3640_:
{
lean_object* v___x_3642_; lean_object* v___x_3644_; 
v___x_3642_ = lean_st_ref_put(v_a_3584_, v___x_3641_);
if (v_isShared_3628_ == 0)
{
lean_ctor_set(v___x_3627_, 0, v_a_3619_);
v___x_3644_ = v___x_3627_;
goto v_reusejp_3643_;
}
else
{
lean_object* v_reuseFailAlloc_3645_; 
v_reuseFailAlloc_3645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3645_, 0, v_a_3619_);
v___x_3644_ = v_reuseFailAlloc_3645_;
goto v_reusejp_3643_;
}
v_reusejp_3643_:
{
return v___x_3644_;
}
}
}
}
}
else
{
lean_object* v_a_3650_; lean_object* v___x_3652_; uint8_t v_isShared_3653_; uint8_t v_isSharedCheck_3657_; 
lean_dec(v_a_3619_);
lean_dec_ref(v_e_3583_);
v_a_3650_ = lean_ctor_get(v___x_3625_, 0);
v_isSharedCheck_3657_ = !lean_is_exclusive(v___x_3625_);
if (v_isSharedCheck_3657_ == 0)
{
v___x_3652_ = v___x_3625_;
v_isShared_3653_ = v_isSharedCheck_3657_;
goto v_resetjp_3651_;
}
else
{
lean_inc(v_a_3650_);
lean_dec(v___x_3625_);
v___x_3652_ = lean_box(0);
v_isShared_3653_ = v_isSharedCheck_3657_;
goto v_resetjp_3651_;
}
v_resetjp_3651_:
{
lean_object* v___x_3655_; 
if (v_isShared_3653_ == 0)
{
v___x_3655_ = v___x_3652_;
goto v_reusejp_3654_;
}
else
{
lean_object* v_reuseFailAlloc_3656_; 
v_reuseFailAlloc_3656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3656_, 0, v_a_3650_);
v___x_3655_ = v_reuseFailAlloc_3656_;
goto v_reusejp_3654_;
}
v_reusejp_3654_:
{
return v___x_3655_;
}
}
}
}
}
}
else
{
lean_object* v_a_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; 
lean_dec_ref(v_e_3583_);
v_a_3660_ = lean_ctor_get(v_r_3618_, 0);
lean_inc(v_a_3660_);
lean_dec_ref_known(v_r_3618_, 1);
v___x_3661_ = lean_box(0);
v___x_3662_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___lam__0(v_a_3584_, v_visited_3605_, v_types_3606_, v_subst_3607_, v___x_3661_);
if (lean_ptr_tag(v___x_3662_) == 0)
{
lean_object* v___x_3664_; uint8_t v_isShared_3665_; uint8_t v_isSharedCheck_3669_; 
v_isSharedCheck_3669_ = !lean_is_exclusive(v___x_3662_);
if (v_isSharedCheck_3669_ == 0)
{
lean_object* v_unused_3670_; 
v_unused_3670_ = lean_ctor_get(v___x_3662_, 0);
lean_dec(v_unused_3670_);
v___x_3664_ = v___x_3662_;
v_isShared_3665_ = v_isSharedCheck_3669_;
goto v_resetjp_3663_;
}
else
{
lean_dec(v___x_3662_);
v___x_3664_ = lean_box(0);
v_isShared_3665_ = v_isSharedCheck_3669_;
goto v_resetjp_3663_;
}
v_resetjp_3663_:
{
lean_object* v___x_3667_; 
if (v_isShared_3665_ == 0)
{
lean_ctor_set_tag(v___x_3664_, 1);
lean_ctor_set(v___x_3664_, 0, v_a_3660_);
v___x_3667_ = v___x_3664_;
goto v_reusejp_3666_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v_a_3660_);
v___x_3667_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3666_;
}
v_reusejp_3666_:
{
return v___x_3667_;
}
}
}
else
{
lean_object* v_a_3671_; lean_object* v___x_3673_; uint8_t v_isShared_3674_; uint8_t v_isSharedCheck_3678_; 
lean_dec(v_a_3660_);
v_a_3671_ = lean_ctor_get(v___x_3662_, 0);
v_isSharedCheck_3678_ = !lean_is_exclusive(v___x_3662_);
if (v_isSharedCheck_3678_ == 0)
{
v___x_3673_ = v___x_3662_;
v_isShared_3674_ = v_isSharedCheck_3678_;
goto v_resetjp_3672_;
}
else
{
lean_inc(v_a_3671_);
lean_dec(v___x_3662_);
v___x_3673_ = lean_box(0);
v_isShared_3674_ = v_isSharedCheck_3678_;
goto v_resetjp_3672_;
}
v_resetjp_3672_:
{
lean_object* v___x_3676_; 
if (v_isShared_3674_ == 0)
{
v___x_3676_ = v___x_3673_;
goto v_reusejp_3675_;
}
else
{
lean_object* v_reuseFailAlloc_3677_; 
v_reuseFailAlloc_3677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3677_, 0, v_a_3671_);
v___x_3676_ = v_reuseFailAlloc_3677_;
goto v_reusejp_3675_;
}
v_reusejp_3675_:
{
return v___x_3676_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(lean_object* v_e_3681_, lean_object* v_a_3682_, lean_object* v_a_3683_, lean_object* v_a_3684_, lean_object* v_a_3685_, lean_object* v_a_3686_, lean_object* v_a_3687_, lean_object* v_a_3688_, lean_object* v_a_3689_){
_start:
{
lean_object* v___y_3692_; lean_object* v___y_3693_; lean_object* v___y_3694_; lean_object* v___y_3695_; lean_object* v___y_3696_; lean_object* v___y_3697_; lean_object* v___y_3698_; lean_object* v___y_3699_; 
switch(lean_ptr_tag(v_e_3681_))
{
case 0:
{
lean_object* v___x_3757_; 
v___x_3757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3757_, 0, v_e_3681_);
return v___x_3757_;
}
case 1:
{
lean_object* v___x_3758_; 
v___x_3758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3758_, 0, v_e_3681_);
return v___x_3758_;
}
case 2:
{
lean_object* v___x_3759_; 
v___x_3759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3759_, 0, v_e_3681_);
return v___x_3759_;
}
case 3:
{
lean_object* v___x_3760_; 
v___x_3760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3760_, 0, v_e_3681_);
return v___x_3760_;
}
case 4:
{
lean_object* v___x_3761_; 
v___x_3761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3761_, 0, v_e_3681_);
return v___x_3761_;
}
case 9:
{
lean_object* v___x_3762_; 
v___x_3762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3762_, 0, v_e_3681_);
return v___x_3762_;
}
default: 
{
lean_object* v_numCandidates_3763_; lean_object* v_cleanSuffix_3764_; lean_object* v___x_3765_; uint8_t v___x_3766_; 
v_numCandidates_3763_ = lean_ctor_get(v_a_3682_, 1);
v_cleanSuffix_3764_ = lean_ctor_get(v_a_3682_, 2);
v___x_3765_ = lean_unsigned_to_nat(0u);
v___x_3766_ = lean_nat_dec_eq(v_numCandidates_3763_, v___x_3765_);
if (v___x_3766_ == 0)
{
lean_object* v___x_3767_; uint8_t v___x_3768_; 
v___x_3767_ = l_Lean_Expr_looseBVarRange(v_e_3681_);
v___x_3768_ = lean_nat_dec_le(v___x_3767_, v_cleanSuffix_3764_);
lean_dec(v___x_3767_);
if (v___x_3768_ == 0)
{
v___y_3692_ = v_a_3682_;
v___y_3693_ = v_a_3683_;
v___y_3694_ = v_a_3684_;
v___y_3695_ = v_a_3685_;
v___y_3696_ = v_a_3686_;
v___y_3697_ = v_a_3687_;
v___y_3698_ = v_a_3688_;
v___y_3699_ = v_a_3689_;
goto v___jp_3691_;
}
else
{
goto v___jp_3738_;
}
}
else
{
goto v___jp_3738_;
}
}
}
v___jp_3691_:
{
uint8_t v___x_3700_; 
v___x_3700_ = l_Lean_Expr_hasLooseBVars(v_e_3681_);
if (v___x_3700_ == 0)
{
lean_object* v___x_3701_; 
v___x_3701_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg(v_e_3681_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_, v___y_3697_, v___y_3698_, v___y_3699_);
return v___x_3701_;
}
else
{
lean_object* v___x_3702_; lean_object* v_visited_3703_; lean_object* v___x_3704_; 
v___x_3702_ = lean_st_ref_get(v___y_3693_);
v_visited_3703_ = lean_ctor_get(v___x_3702_, 0);
lean_inc_ref(v_visited_3703_);
lean_dec(v___x_3702_);
v___x_3704_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__0___redArg(v_visited_3703_, v_e_3681_);
lean_dec_ref(v_visited_3703_);
if (lean_obj_tag(v___x_3704_) == 1)
{
lean_object* v_val_3705_; lean_object* v___x_3707_; uint8_t v_isShared_3708_; uint8_t v_isSharedCheck_3712_; 
lean_dec_ref(v_e_3681_);
v_val_3705_ = lean_ctor_get(v___x_3704_, 0);
v_isSharedCheck_3712_ = !lean_is_exclusive(v___x_3704_);
if (v_isSharedCheck_3712_ == 0)
{
v___x_3707_ = v___x_3704_;
v_isShared_3708_ = v_isSharedCheck_3712_;
goto v_resetjp_3706_;
}
else
{
lean_inc(v_val_3705_);
lean_dec(v___x_3704_);
v___x_3707_ = lean_box(0);
v_isShared_3708_ = v_isSharedCheck_3712_;
goto v_resetjp_3706_;
}
v_resetjp_3706_:
{
lean_object* v___x_3710_; 
if (v_isShared_3708_ == 0)
{
lean_ctor_set_tag(v___x_3707_, 0);
v___x_3710_ = v___x_3707_;
goto v_reusejp_3709_;
}
else
{
lean_object* v_reuseFailAlloc_3711_; 
v_reuseFailAlloc_3711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3711_, 0, v_val_3705_);
v___x_3710_ = v_reuseFailAlloc_3711_;
goto v_reusejp_3709_;
}
v_reusejp_3709_:
{
return v___x_3710_;
}
}
}
else
{
lean_object* v___x_3713_; 
lean_dec(v___x_3704_);
lean_inc_ref(v_e_3681_);
v___x_3713_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore(v_e_3681_, v___y_3692_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_, v___y_3697_, v___y_3698_, v___y_3699_);
if (lean_ptr_tag(v___x_3713_) == 0)
{
lean_object* v_a_3714_; lean_object* v___x_3716_; uint8_t v_isShared_3717_; uint8_t v_isSharedCheck_3737_; 
v_a_3714_ = lean_ctor_get(v___x_3713_, 0);
v_isSharedCheck_3737_ = !lean_is_exclusive(v___x_3713_);
if (v_isSharedCheck_3737_ == 0)
{
v___x_3716_ = v___x_3713_;
v_isShared_3717_ = v_isSharedCheck_3737_;
goto v_resetjp_3715_;
}
else
{
lean_inc(v_a_3714_);
lean_dec(v___x_3713_);
v___x_3716_ = lean_box(0);
v_isShared_3717_ = v_isSharedCheck_3737_;
goto v_resetjp_3715_;
}
v_resetjp_3715_:
{
lean_object* v___x_3718_; lean_object* v_visited_3719_; lean_object* v_types_3720_; lean_object* v_subst_3721_; lean_object* v_visitedClosed_3722_; lean_object* v_hasDepLetCache_3723_; lean_object* v_numConverted_3724_; lean_object* v___x_3726_; uint8_t v_isShared_3727_; uint8_t v_isSharedCheck_3736_; 
v___x_3718_ = lean_st_ref_take(v___y_3693_);
v_visited_3719_ = lean_ctor_get(v___x_3718_, 0);
v_types_3720_ = lean_ctor_get(v___x_3718_, 1);
v_subst_3721_ = lean_ctor_get(v___x_3718_, 2);
v_visitedClosed_3722_ = lean_ctor_get(v___x_3718_, 3);
v_hasDepLetCache_3723_ = lean_ctor_get(v___x_3718_, 4);
v_numConverted_3724_ = lean_ctor_get(v___x_3718_, 5);
v_isSharedCheck_3736_ = !lean_is_exclusive(v___x_3718_);
if (v_isSharedCheck_3736_ == 0)
{
v___x_3726_ = v___x_3718_;
v_isShared_3727_ = v_isSharedCheck_3736_;
goto v_resetjp_3725_;
}
else
{
lean_inc(v_numConverted_3724_);
lean_inc(v_hasDepLetCache_3723_);
lean_inc(v_visitedClosed_3722_);
lean_inc(v_subst_3721_);
lean_inc(v_types_3720_);
lean_inc(v_visited_3719_);
lean_dec(v___x_3718_);
v___x_3726_ = lean_box(0);
v_isShared_3727_ = v_isSharedCheck_3736_;
goto v_resetjp_3725_;
}
v_resetjp_3725_:
{
lean_object* v___x_3728_; lean_object* v___x_3730_; 
lean_inc(v_a_3714_);
v___x_3728_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet_cached_spec__1___redArg(v_visited_3719_, v_e_3681_, v_a_3714_);
if (v_isShared_3727_ == 0)
{
lean_ctor_set(v___x_3726_, 0, v___x_3728_);
v___x_3730_ = v___x_3726_;
goto v_reusejp_3729_;
}
else
{
lean_object* v_reuseFailAlloc_3735_; 
v_reuseFailAlloc_3735_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3735_, 0, v___x_3728_);
lean_ctor_set(v_reuseFailAlloc_3735_, 1, v_types_3720_);
lean_ctor_set(v_reuseFailAlloc_3735_, 2, v_subst_3721_);
lean_ctor_set(v_reuseFailAlloc_3735_, 3, v_visitedClosed_3722_);
lean_ctor_set(v_reuseFailAlloc_3735_, 4, v_hasDepLetCache_3723_);
lean_ctor_set(v_reuseFailAlloc_3735_, 5, v_numConverted_3724_);
v___x_3730_ = v_reuseFailAlloc_3735_;
goto v_reusejp_3729_;
}
v_reusejp_3729_:
{
lean_object* v___x_3731_; lean_object* v___x_3733_; 
v___x_3731_ = lean_st_ref_put(v___y_3693_, v___x_3730_);
if (v_isShared_3717_ == 0)
{
v___x_3733_ = v___x_3716_;
goto v_reusejp_3732_;
}
else
{
lean_object* v_reuseFailAlloc_3734_; 
v_reuseFailAlloc_3734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3734_, 0, v_a_3714_);
v___x_3733_ = v_reuseFailAlloc_3734_;
goto v_reusejp_3732_;
}
v_reusejp_3732_:
{
return v___x_3733_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_3681_);
return v___x_3713_;
}
}
}
}
v___jp_3738_:
{
lean_object* v___x_3739_; 
lean_inc_ref(v_e_3681_);
v___x_3739_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_e_3681_, v_a_3682_, v_a_3683_, v_a_3684_, v_a_3685_, v_a_3686_, v_a_3687_, v_a_3688_, v_a_3689_);
if (lean_ptr_tag(v___x_3739_) == 0)
{
lean_object* v_a_3740_; lean_object* v___x_3742_; uint8_t v_isShared_3743_; uint8_t v_isSharedCheck_3748_; 
v_a_3740_ = lean_ctor_get(v___x_3739_, 0);
v_isSharedCheck_3748_ = !lean_is_exclusive(v___x_3739_);
if (v_isSharedCheck_3748_ == 0)
{
v___x_3742_ = v___x_3739_;
v_isShared_3743_ = v_isSharedCheck_3748_;
goto v_resetjp_3741_;
}
else
{
lean_inc(v_a_3740_);
lean_dec(v___x_3739_);
v___x_3742_ = lean_box(0);
v_isShared_3743_ = v_isSharedCheck_3748_;
goto v_resetjp_3741_;
}
v_resetjp_3741_:
{
uint8_t v___x_3744_; 
v___x_3744_ = lean_unbox(v_a_3740_);
lean_dec(v_a_3740_);
if (v___x_3744_ == 0)
{
lean_object* v___x_3746_; 
if (v_isShared_3743_ == 0)
{
lean_ctor_set(v___x_3742_, 0, v_e_3681_);
v___x_3746_ = v___x_3742_;
goto v_reusejp_3745_;
}
else
{
lean_object* v_reuseFailAlloc_3747_; 
v_reuseFailAlloc_3747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3747_, 0, v_e_3681_);
v___x_3746_ = v_reuseFailAlloc_3747_;
goto v_reusejp_3745_;
}
v_reusejp_3745_:
{
return v___x_3746_;
}
}
else
{
lean_del_object(v___x_3742_);
v___y_3692_ = v_a_3682_;
v___y_3693_ = v_a_3683_;
v___y_3694_ = v_a_3684_;
v___y_3695_ = v_a_3685_;
v___y_3696_ = v_a_3686_;
v___y_3697_ = v_a_3687_;
v___y_3698_ = v_a_3688_;
v___y_3699_ = v_a_3689_;
goto v___jp_3691_;
}
}
}
else
{
lean_object* v_a_3749_; lean_object* v___x_3751_; uint8_t v_isShared_3752_; uint8_t v_isSharedCheck_3756_; 
lean_dec_ref(v_e_3681_);
v_a_3749_ = lean_ctor_get(v___x_3739_, 0);
v_isSharedCheck_3756_ = !lean_is_exclusive(v___x_3739_);
if (v_isSharedCheck_3756_ == 0)
{
v___x_3751_ = v___x_3739_;
v_isShared_3752_ = v_isSharedCheck_3756_;
goto v_resetjp_3750_;
}
else
{
lean_inc(v_a_3749_);
lean_dec(v___x_3739_);
v___x_3751_ = lean_box(0);
v_isShared_3752_ = v_isSharedCheck_3756_;
goto v_resetjp_3750_;
}
v_resetjp_3750_:
{
lean_object* v___x_3754_; 
if (v_isShared_3752_ == 0)
{
v___x_3754_ = v___x_3751_;
goto v_reusejp_3753_;
}
else
{
lean_object* v_reuseFailAlloc_3755_; 
v_reuseFailAlloc_3755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3755_, 0, v_a_3749_);
v___x_3754_ = v_reuseFailAlloc_3755_;
goto v_reusejp_3753_;
}
v_reusejp_3753_:
{
return v___x_3754_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___lam__0(lean_object* v_body_3769_, lean_object* v_binderType_3770_, lean_object* v_a_3771_, lean_object* v_binderName_3772_, uint8_t v_binderInfo_3773_, lean_object* v_e_3774_, lean_object* v_x_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_, lean_object* v___y_3783_){
_start:
{
lean_object* v___x_3785_; 
lean_inc_ref(v_body_3769_);
v___x_3785_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_body_3769_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_);
if (lean_ptr_tag(v___x_3785_) == 0)
{
lean_object* v_a_3786_; lean_object* v___x_3788_; uint8_t v_isShared_3789_; uint8_t v_isSharedCheck_3801_; 
v_a_3786_ = lean_ctor_get(v___x_3785_, 0);
v_isSharedCheck_3801_ = !lean_is_exclusive(v___x_3785_);
if (v_isSharedCheck_3801_ == 0)
{
v___x_3788_ = v___x_3785_;
v_isShared_3789_ = v_isSharedCheck_3801_;
goto v_resetjp_3787_;
}
else
{
lean_inc(v_a_3786_);
lean_dec(v___x_3785_);
v___x_3788_ = lean_box(0);
v_isShared_3789_ = v_isSharedCheck_3801_;
goto v_resetjp_3787_;
}
v_resetjp_3787_:
{
size_t v___x_3790_; size_t v___x_3791_; uint8_t v___x_3792_; 
v___x_3790_ = lean_ptr_addr(v_binderType_3770_);
v___x_3791_ = lean_ptr_addr(v_a_3771_);
v___x_3792_ = lean_usize_dec_eq(v___x_3790_, v___x_3791_);
if (v___x_3792_ == 0)
{
lean_object* v___x_3793_; 
lean_del_object(v___x_3788_);
lean_dec_ref(v_e_3774_);
lean_dec_ref(v_body_3769_);
v___x_3793_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(v_binderName_3772_, v_binderInfo_3773_, v_a_3771_, v_a_3786_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_);
return v___x_3793_;
}
else
{
size_t v___x_3794_; size_t v___x_3795_; uint8_t v___x_3796_; 
v___x_3794_ = lean_ptr_addr(v_body_3769_);
lean_dec_ref(v_body_3769_);
v___x_3795_ = lean_ptr_addr(v_a_3786_);
v___x_3796_ = lean_usize_dec_eq(v___x_3794_, v___x_3795_);
if (v___x_3796_ == 0)
{
lean_object* v___x_3797_; 
lean_del_object(v___x_3788_);
lean_dec_ref(v_e_3774_);
v___x_3797_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(v_binderName_3772_, v_binderInfo_3773_, v_a_3771_, v_a_3786_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_);
return v___x_3797_;
}
else
{
lean_object* v___x_3799_; 
lean_dec(v_a_3786_);
lean_dec(v_binderName_3772_);
lean_dec_ref(v_a_3771_);
if (v_isShared_3789_ == 0)
{
lean_ctor_set(v___x_3788_, 0, v_e_3774_);
v___x_3799_ = v___x_3788_;
goto v_reusejp_3798_;
}
else
{
lean_object* v_reuseFailAlloc_3800_; 
v_reuseFailAlloc_3800_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3800_, 0, v_e_3774_);
v___x_3799_ = v_reuseFailAlloc_3800_;
goto v_reusejp_3798_;
}
v_reusejp_3798_:
{
return v___x_3799_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_3774_);
lean_dec(v_binderName_3772_);
lean_dec_ref(v_a_3771_);
lean_dec_ref(v_body_3769_);
return v___x_3785_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall___boxed(lean_object* v_e_3802_, lean_object* v_a_3803_, lean_object* v_a_3804_, lean_object* v_a_3805_, lean_object* v_a_3806_, lean_object* v_a_3807_, lean_object* v_a_3808_, lean_object* v_a_3809_, lean_object* v_a_3810_, lean_object* v_a_3811_){
_start:
{
lean_object* v_res_3812_; 
v_res_3812_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall(v_e_3802_, v_a_3803_, v_a_3804_, v_a_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_);
lean_dec(v_a_3810_);
lean_dec_ref(v_a_3809_);
lean_dec(v_a_3808_);
lean_dec_ref(v_a_3807_);
lean_dec(v_a_3806_);
lean_dec_ref(v_a_3805_);
lean_dec(v_a_3804_);
lean_dec_ref(v_a_3803_);
return v_res_3812_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___boxed(lean_object* v_e_3813_, lean_object* v_a_3814_, lean_object* v_a_3815_, lean_object* v_a_3816_, lean_object* v_a_3817_, lean_object* v_a_3818_, lean_object* v_a_3819_, lean_object* v_a_3820_, lean_object* v_a_3821_){
_start:
{
lean_object* v_res_3822_; 
v_res_3822_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg(v_e_3813_, v_a_3814_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_);
lean_dec(v_a_3820_);
lean_dec_ref(v_a_3819_);
lean_dec(v_a_3818_);
lean_dec_ref(v_a_3817_);
lean_dec(v_a_3816_);
lean_dec_ref(v_a_3815_);
lean_dec(v_a_3814_);
return v_res_3822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit___boxed(lean_object* v_e_3823_, lean_object* v_a_3824_, lean_object* v_a_3825_, lean_object* v_a_3826_, lean_object* v_a_3827_, lean_object* v_a_3828_, lean_object* v_a_3829_, lean_object* v_a_3830_, lean_object* v_a_3831_, lean_object* v_a_3832_){
_start:
{
lean_object* v_res_3833_; 
v_res_3833_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_e_3823_, v_a_3824_, v_a_3825_, v_a_3826_, v_a_3827_, v_a_3828_, v_a_3829_, v_a_3830_, v_a_3831_);
lean_dec(v_a_3831_);
lean_dec_ref(v_a_3830_);
lean_dec(v_a_3829_);
lean_dec_ref(v_a_3828_);
lean_dec(v_a_3827_);
lean_dec_ref(v_a_3826_);
lean_dec(v_a_3825_);
lean_dec_ref(v_a_3824_);
return v_res_3833_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore___boxed(lean_object* v_e_3834_, lean_object* v_a_3835_, lean_object* v_a_3836_, lean_object* v_a_3837_, lean_object* v_a_3838_, lean_object* v_a_3839_, lean_object* v_a_3840_, lean_object* v_a_3841_, lean_object* v_a_3842_, lean_object* v_a_3843_){
_start:
{
lean_object* v_res_3844_; 
v_res_3844_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore(v_e_3834_, v_a_3835_, v_a_3836_, v_a_3837_, v_a_3838_, v_a_3839_, v_a_3840_, v_a_3841_, v_a_3842_);
lean_dec(v_a_3842_);
lean_dec_ref(v_a_3841_);
lean_dec(v_a_3840_);
lean_dec_ref(v_a_3839_);
lean_dec(v_a_3838_);
lean_dec_ref(v_a_3837_);
lean_dec(v_a_3836_);
lean_dec_ref(v_a_3835_);
return v_res_3844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1(lean_object* v_f_3845_, lean_object* v_a_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_, lean_object* v___y_3850_, lean_object* v___y_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_, lean_object* v___y_3854_){
_start:
{
lean_object* v___x_3856_; 
v___x_3856_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___redArg(v_f_3845_, v_a_3846_, v___y_3849_, v___y_3850_, v___y_3851_, v___y_3852_, v___y_3853_, v___y_3854_);
return v___x_3856_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1___boxed(lean_object* v_f_3857_, lean_object* v_a_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_, lean_object* v___y_3862_, lean_object* v___y_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_){
_start:
{
lean_object* v_res_3868_; 
v_res_3868_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__1(v_f_3857_, v_a_3858_, v___y_3859_, v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_);
lean_dec(v___y_3866_);
lean_dec_ref(v___y_3865_);
lean_dec(v___y_3864_);
lean_dec_ref(v___y_3863_);
lean_dec(v___y_3862_);
lean_dec_ref(v___y_3861_);
lean_dec(v___y_3860_);
lean_dec_ref(v___y_3859_);
return v_res_3868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2(lean_object* v_d_3869_, lean_object* v_e_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_, lean_object* v___y_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_){
_start:
{
lean_object* v___x_3880_; 
v___x_3880_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___redArg(v_d_3869_, v_e_3870_, v___y_3873_, v___y_3874_, v___y_3875_, v___y_3876_, v___y_3877_, v___y_3878_);
return v___x_3880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2___boxed(lean_object* v_d_3881_, lean_object* v_e_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_, lean_object* v___y_3888_, lean_object* v___y_3889_, lean_object* v___y_3890_, lean_object* v___y_3891_){
_start:
{
lean_object* v_res_3892_; 
v_res_3892_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__2(v_d_3881_, v_e_3882_, v___y_3883_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_, v___y_3888_, v___y_3889_, v___y_3890_);
lean_dec(v___y_3890_);
lean_dec_ref(v___y_3889_);
lean_dec(v___y_3888_);
lean_dec_ref(v___y_3887_);
lean_dec(v___y_3886_);
lean_dec_ref(v___y_3885_);
lean_dec(v___y_3884_);
lean_dec_ref(v___y_3883_);
return v_res_3892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3(lean_object* v_structName_3893_, lean_object* v_idx_3894_, lean_object* v_struct_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_){
_start:
{
lean_object* v___x_3905_; 
v___x_3905_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___redArg(v_structName_3893_, v_idx_3894_, v_struct_3895_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_);
return v___x_3905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3___boxed(lean_object* v_structName_3906_, lean_object* v_idx_3907_, lean_object* v_struct_3908_, lean_object* v___y_3909_, lean_object* v___y_3910_, lean_object* v___y_3911_, lean_object* v___y_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_, lean_object* v___y_3917_){
_start:
{
lean_object* v_res_3918_; 
v_res_3918_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__3(v_structName_3906_, v_idx_3907_, v_struct_3908_, v___y_3909_, v___y_3910_, v___y_3911_, v___y_3912_, v___y_3913_, v___y_3914_, v___y_3915_, v___y_3916_);
lean_dec(v___y_3916_);
lean_dec_ref(v___y_3915_);
lean_dec(v___y_3914_);
lean_dec_ref(v___y_3913_);
lean_dec(v___y_3912_);
lean_dec_ref(v___y_3911_);
lean_dec(v___y_3910_);
lean_dec_ref(v___y_3909_);
return v_res_3918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4(lean_object* v_x_3919_, uint8_t v_bi_3920_, lean_object* v_t_3921_, lean_object* v_b_3922_, lean_object* v___y_3923_, lean_object* v___y_3924_, lean_object* v___y_3925_, lean_object* v___y_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_){
_start:
{
lean_object* v___x_3932_; 
v___x_3932_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___redArg(v_x_3919_, v_bi_3920_, v_t_3921_, v_b_3922_, v___y_3925_, v___y_3926_, v___y_3927_, v___y_3928_, v___y_3929_, v___y_3930_);
return v___x_3932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4___boxed(lean_object* v_x_3933_, lean_object* v_bi_3934_, lean_object* v_t_3935_, lean_object* v_b_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_){
_start:
{
uint8_t v_bi_boxed_3946_; lean_object* v_res_3947_; 
v_bi_boxed_3946_ = lean_unbox(v_bi_3934_);
v_res_3947_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__4(v_x_3933_, v_bi_boxed_3946_, v_t_3935_, v_b_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_);
lean_dec(v___y_3944_);
lean_dec_ref(v___y_3943_);
lean_dec(v___y_3942_);
lean_dec_ref(v___y_3941_);
lean_dec(v___y_3940_);
lean_dec_ref(v___y_3939_);
lean_dec(v___y_3938_);
lean_dec_ref(v___y_3937_);
return v_res_3947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5(lean_object* v_x_3948_, lean_object* v_t_3949_, lean_object* v_v_3950_, lean_object* v_b_3951_, uint8_t v_nondep_3952_, lean_object* v___y_3953_, lean_object* v___y_3954_, lean_object* v___y_3955_, lean_object* v___y_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_, lean_object* v___y_3960_){
_start:
{
lean_object* v___x_3962_; 
v___x_3962_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___redArg(v_x_3948_, v_t_3949_, v_v_3950_, v_b_3951_, v_nondep_3952_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_, v___y_3959_, v___y_3960_);
return v___x_3962_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5___boxed(lean_object* v_x_3963_, lean_object* v_t_3964_, lean_object* v_v_3965_, lean_object* v_b_3966_, lean_object* v_nondep_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_){
_start:
{
uint8_t v_nondep_boxed_3977_; lean_object* v_res_3978_; 
v_nondep_boxed_3977_ = lean_unbox(v_nondep_3967_);
v_res_3978_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__5(v_x_3963_, v_t_3964_, v_v_3965_, v_b_3966_, v_nondep_boxed_3977_, v___y_3968_, v___y_3969_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_, v___y_3974_, v___y_3975_);
lean_dec(v___y_3975_);
lean_dec_ref(v___y_3974_);
lean_dec(v___y_3973_);
lean_dec_ref(v___y_3972_);
lean_dec(v___y_3971_);
lean_dec_ref(v___y_3970_);
lean_dec(v___y_3969_);
lean_dec_ref(v___y_3968_);
return v_res_3978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8(lean_object* v_x_3979_, uint8_t v_bi_3980_, lean_object* v_t_3981_, lean_object* v_b_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_, lean_object* v___y_3990_){
_start:
{
lean_object* v___x_3992_; 
v___x_3992_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___redArg(v_x_3979_, v_bi_3980_, v_t_3981_, v_b_3982_, v___y_3985_, v___y_3986_, v___y_3987_, v___y_3988_, v___y_3989_, v___y_3990_);
return v___x_3992_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8___boxed(lean_object* v_x_3993_, lean_object* v_bi_3994_, lean_object* v_t_3995_, lean_object* v_b_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_, lean_object* v___y_4005_){
_start:
{
uint8_t v_bi_boxed_4006_; lean_object* v_res_4007_; 
v_bi_boxed_4006_ = lean_unbox(v_bi_3994_);
v_res_4007_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitForall_spec__8(v_x_3993_, v_bi_boxed_4006_, v_t_3995_, v_b_3996_, v___y_3997_, v___y_3998_, v___y_3999_, v___y_4000_, v___y_4001_, v___y_4002_, v___y_4003_, v___y_4004_);
lean_dec(v___y_4004_);
lean_dec_ref(v___y_4003_);
lean_dec(v___y_4002_);
lean_dec_ref(v___y_4001_);
lean_dec(v___y_4000_);
lean_dec_ref(v___y_3999_);
lean_dec(v___y_3998_);
lean_dec_ref(v___y_3997_);
return v_res_4007_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed(lean_object* v_e_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_, lean_object* v_a_4011_, lean_object* v_a_4012_, lean_object* v_a_4013_, lean_object* v_a_4014_, lean_object* v_a_4015_, lean_object* v_a_4016_){
_start:
{
lean_object* v___x_4018_; 
v___x_4018_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg(v_e_4008_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_, v_a_4015_, v_a_4016_);
return v___x_4018_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___boxed(lean_object* v_e_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_, lean_object* v_a_4022_, lean_object* v_a_4023_, lean_object* v_a_4024_, lean_object* v_a_4025_, lean_object* v_a_4026_, lean_object* v_a_4027_, lean_object* v_a_4028_){
_start:
{
lean_object* v_res_4029_; 
v_res_4029_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed(v_e_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_);
lean_dec(v_a_4027_);
lean_dec_ref(v_a_4026_);
lean_dec(v_a_4025_);
lean_dec_ref(v_a_4024_);
lean_dec(v_a_4023_);
lean_dec_ref(v_a_4022_);
lean_dec(v_a_4021_);
lean_dec_ref(v_a_4020_);
return v_res_4029_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6(lean_object* v_00_u03b2_4030_, lean_object* v_k_4031_, lean_object* v_t_4032_){
_start:
{
uint8_t v___x_4033_; 
v___x_4033_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___redArg(v_k_4031_, v_t_4032_);
return v___x_4033_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6___boxed(lean_object* v_00_u03b2_4034_, lean_object* v_k_4035_, lean_object* v_t_4036_){
_start:
{
uint8_t v_res_4037_; lean_object* v_r_4038_; 
v_res_4037_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitCore_spec__6(v_00_u03b2_4034_, v_k_4035_, v_t_4036_);
lean_dec(v_t_4036_);
lean_dec(v_k_4035_);
v_r_4038_ = lean_box(v_res_4037_);
return v_r_4038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0(lean_object* v_x_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_, lean_object* v___y_4044_, lean_object* v___y_4045_){
_start:
{
lean_object* v___x_4047_; 
lean_inc(v___y_4041_);
lean_inc_ref(v___y_4040_);
v___x_4047_ = lean_apply_7(v_x_4039_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_, lean_box(0));
return v___x_4047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0___boxed(lean_object* v_x_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_){
_start:
{
lean_object* v_res_4056_; 
v_res_4056_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0(v_x_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_);
lean_dec(v___y_4050_);
lean_dec_ref(v___y_4049_);
return v_res_4056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg(lean_object* v_lctx_4057_, lean_object* v_localInsts_4058_, lean_object* v_x_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_, lean_object* v___y_4063_, lean_object* v___y_4064_, lean_object* v___y_4065_){
_start:
{
lean_object* v___f_4067_; lean_object* v___x_4068_; 
lean_inc(v___y_4061_);
lean_inc_ref(v___y_4060_);
v___f_4067_ = lean_alloc_closure((void*)(l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4067_, 0, v_x_4059_);
lean_closure_set(v___f_4067_, 1, v___y_4060_);
lean_closure_set(v___f_4067_, 2, v___y_4061_);
v___x_4068_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_4057_, v_localInsts_4058_, v___f_4067_, v___y_4062_, v___y_4063_, v___y_4064_, v___y_4065_);
if (lean_ptr_tag(v___x_4068_) == 0)
{
return v___x_4068_;
}
else
{
lean_object* v_a_4069_; lean_object* v___x_4071_; uint8_t v_isShared_4072_; uint8_t v_isSharedCheck_4076_; 
v_a_4069_ = lean_ctor_get(v___x_4068_, 0);
v_isSharedCheck_4076_ = !lean_is_exclusive(v___x_4068_);
if (v_isSharedCheck_4076_ == 0)
{
v___x_4071_ = v___x_4068_;
v_isShared_4072_ = v_isSharedCheck_4076_;
goto v_resetjp_4070_;
}
else
{
lean_inc(v_a_4069_);
lean_dec(v___x_4068_);
v___x_4071_ = lean_box(0);
v_isShared_4072_ = v_isSharedCheck_4076_;
goto v_resetjp_4070_;
}
v_resetjp_4070_:
{
lean_object* v___x_4074_; 
if (v_isShared_4072_ == 0)
{
v___x_4074_ = v___x_4071_;
goto v_reusejp_4073_;
}
else
{
lean_object* v_reuseFailAlloc_4075_; 
v_reuseFailAlloc_4075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4075_, 0, v_a_4069_);
v___x_4074_ = v_reuseFailAlloc_4075_;
goto v_reusejp_4073_;
}
v_reusejp_4073_:
{
return v___x_4074_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg___boxed(lean_object* v_lctx_4077_, lean_object* v_localInsts_4078_, lean_object* v_x_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_){
_start:
{
lean_object* v_res_4087_; 
v_res_4087_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg(v_lctx_4077_, v_localInsts_4078_, v_x_4079_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_);
lean_dec(v___y_4085_);
lean_dec_ref(v___y_4084_);
lean_dec(v___y_4083_);
lean_dec_ref(v___y_4082_);
lean_dec(v___y_4081_);
lean_dec_ref(v___y_4080_);
return v_res_4087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0(lean_object* v_00_u03b1_4088_, lean_object* v_lctx_4089_, lean_object* v_localInsts_4090_, lean_object* v_x_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_){
_start:
{
lean_object* v___x_4099_; 
v___x_4099_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg(v_lctx_4089_, v_localInsts_4090_, v_x_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_, v___y_4096_, v___y_4097_);
return v___x_4099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___boxed(lean_object* v_00_u03b1_4100_, lean_object* v_lctx_4101_, lean_object* v_localInsts_4102_, lean_object* v_x_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_){
_start:
{
lean_object* v_res_4111_; 
v_res_4111_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0(v_00_u03b1_4100_, v_lctx_4101_, v_localInsts_4102_, v_x_4103_, v___y_4104_, v___y_4105_, v___y_4106_, v___y_4107_, v___y_4108_, v___y_4109_);
lean_dec(v___y_4109_);
lean_dec_ref(v___y_4108_);
lean_dec(v___y_4107_);
lean_dec_ref(v___y_4106_);
lean_dec(v___y_4105_);
lean_dec_ref(v___y_4104_);
return v_res_4111_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_4112_; 
v___x_4112_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4112_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_4113_; lean_object* v___x_4114_; 
v___x_4113_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0);
v___x_4114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4114_, 0, v___x_4113_);
return v___x_4114_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg(){
_start:
{
lean_object* v___x_4116_; 
v___x_4116_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__1);
return v___x_4116_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___boxed(lean_object* v___dummy_4117_){
_start:
{
lean_object* v_res_4118_; 
v_res_4118_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg();
return v_res_4118_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0(void){
_start:
{
lean_object* v___x_4119_; 
v___x_4119_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg();
return v___x_4119_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2(lean_object* v_00_u03b2_4120_){
_start:
{
lean_object* v___x_4121_; 
v___x_4121_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0);
return v___x_4121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0(lean_object* v_k_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_){
_start:
{
lean_object* v___x_4130_; 
lean_inc(v___y_4124_);
lean_inc_ref(v___y_4123_);
v___x_4130_ = lean_apply_7(v_k_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_, v___y_4128_, lean_box(0));
return v___x_4130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0___boxed(lean_object* v_k_4131_, lean_object* v___y_4132_, lean_object* v___y_4133_, lean_object* v___y_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_){
_start:
{
lean_object* v_res_4139_; 
v_res_4139_ = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0(v_k_4131_, v___y_4132_, v___y_4133_, v___y_4134_, v___y_4135_, v___y_4136_, v___y_4137_);
lean_dec(v___y_4133_);
lean_dec_ref(v___y_4132_);
return v_res_4139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg(lean_object* v_k_4140_, uint8_t v_allowLevelAssignments_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_){
_start:
{
lean_object* v___f_4149_; lean_object* v___x_4150_; 
lean_inc(v___y_4143_);
lean_inc_ref(v___y_4142_);
v___f_4149_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4149_, 0, v_k_4140_);
lean_closure_set(v___f_4149_, 1, v___y_4142_);
lean_closure_set(v___f_4149_, 2, v___y_4143_);
v___x_4150_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_4141_, v___f_4149_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_);
if (lean_ptr_tag(v___x_4150_) == 0)
{
return v___x_4150_;
}
else
{
lean_object* v_a_4151_; lean_object* v___x_4153_; uint8_t v_isShared_4154_; uint8_t v_isSharedCheck_4158_; 
v_a_4151_ = lean_ctor_get(v___x_4150_, 0);
v_isSharedCheck_4158_ = !lean_is_exclusive(v___x_4150_);
if (v_isSharedCheck_4158_ == 0)
{
v___x_4153_ = v___x_4150_;
v_isShared_4154_ = v_isSharedCheck_4158_;
goto v_resetjp_4152_;
}
else
{
lean_inc(v_a_4151_);
lean_dec(v___x_4150_);
v___x_4153_ = lean_box(0);
v_isShared_4154_ = v_isSharedCheck_4158_;
goto v_resetjp_4152_;
}
v_resetjp_4152_:
{
lean_object* v___x_4156_; 
if (v_isShared_4154_ == 0)
{
v___x_4156_ = v___x_4153_;
goto v_reusejp_4155_;
}
else
{
lean_object* v_reuseFailAlloc_4157_; 
v_reuseFailAlloc_4157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4157_, 0, v_a_4151_);
v___x_4156_ = v_reuseFailAlloc_4157_;
goto v_reusejp_4155_;
}
v_reusejp_4155_:
{
return v___x_4156_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg___boxed(lean_object* v_k_4159_, lean_object* v_allowLevelAssignments_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_, lean_object* v___y_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_, lean_object* v___y_4166_, lean_object* v___y_4167_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_4168_; lean_object* v_res_4169_; 
v_allowLevelAssignments_boxed_4168_ = lean_unbox(v_allowLevelAssignments_4160_);
v_res_4169_ = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg(v_k_4159_, v_allowLevelAssignments_boxed_4168_, v___y_4161_, v___y_4162_, v___y_4163_, v___y_4164_, v___y_4165_, v___y_4166_);
lean_dec(v___y_4166_);
lean_dec_ref(v___y_4165_);
lean_dec(v___y_4164_);
lean_dec_ref(v___y_4163_);
lean_dec(v___y_4162_);
lean_dec_ref(v___y_4161_);
return v_res_4169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3(lean_object* v_00_u03b1_4170_, lean_object* v_k_4171_, uint8_t v_allowLevelAssignments_4172_, lean_object* v___y_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_){
_start:
{
lean_object* v___x_4180_; 
v___x_4180_ = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___redArg(v_k_4171_, v_allowLevelAssignments_4172_, v___y_4173_, v___y_4174_, v___y_4175_, v___y_4176_, v___y_4177_, v___y_4178_);
return v___x_4180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___boxed(lean_object* v_00_u03b1_4181_, lean_object* v_k_4182_, lean_object* v_allowLevelAssignments_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_4191_; lean_object* v_res_4192_; 
v_allowLevelAssignments_boxed_4191_ = lean_unbox(v_allowLevelAssignments_4183_);
v_res_4192_ = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3(v_00_u03b1_4181_, v_k_4182_, v_allowLevelAssignments_boxed_4191_, v___y_4184_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_, v___y_4189_);
lean_dec(v___y_4189_);
lean_dec_ref(v___y_4188_);
lean_dec(v___y_4187_);
lean_dec_ref(v___y_4186_);
lean_dec(v___y_4185_);
lean_dec_ref(v___y_4184_);
return v_res_4192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__0(lean_object* v_cfg_4193_){
_start:
{
uint8_t v_foApprox_4194_; uint8_t v_ctxApprox_4195_; uint8_t v_quasiPatternApprox_4196_; uint8_t v_constApprox_4197_; uint8_t v_isDefEqStuckEx_4198_; uint8_t v_unificationHints_4199_; uint8_t v_proofIrrelevance_4200_; uint8_t v_assignSyntheticOpaque_4201_; uint8_t v_offsetCnstrs_4202_; uint8_t v_transparency_4203_; uint8_t v_univApprox_4204_; uint8_t v_zetaUnused_4205_; uint8_t v_canUnfoldPredicateConfig_4206_; uint8_t v_stringLitToCtor_4207_; lean_object* v___x_4209_; uint8_t v_isShared_4210_; uint8_t v_isSharedCheck_4217_; 
v_foApprox_4194_ = lean_ctor_get_uint8(v_cfg_4193_, 0);
v_ctxApprox_4195_ = lean_ctor_get_uint8(v_cfg_4193_, 1);
v_quasiPatternApprox_4196_ = lean_ctor_get_uint8(v_cfg_4193_, 2);
v_constApprox_4197_ = lean_ctor_get_uint8(v_cfg_4193_, 3);
v_isDefEqStuckEx_4198_ = lean_ctor_get_uint8(v_cfg_4193_, 4);
v_unificationHints_4199_ = lean_ctor_get_uint8(v_cfg_4193_, 5);
v_proofIrrelevance_4200_ = lean_ctor_get_uint8(v_cfg_4193_, 6);
v_assignSyntheticOpaque_4201_ = lean_ctor_get_uint8(v_cfg_4193_, 7);
v_offsetCnstrs_4202_ = lean_ctor_get_uint8(v_cfg_4193_, 8);
v_transparency_4203_ = lean_ctor_get_uint8(v_cfg_4193_, 9);
v_univApprox_4204_ = lean_ctor_get_uint8(v_cfg_4193_, 11);
v_zetaUnused_4205_ = lean_ctor_get_uint8(v_cfg_4193_, 17);
v_canUnfoldPredicateConfig_4206_ = lean_ctor_get_uint8(v_cfg_4193_, 19);
v_stringLitToCtor_4207_ = lean_ctor_get_uint8(v_cfg_4193_, 20);
v_isSharedCheck_4217_ = !lean_is_exclusive(v_cfg_4193_);
if (v_isSharedCheck_4217_ == 0)
{
v___x_4209_ = v_cfg_4193_;
v_isShared_4210_ = v_isSharedCheck_4217_;
goto v_resetjp_4208_;
}
else
{
lean_dec(v_cfg_4193_);
v___x_4209_ = lean_box(0);
v_isShared_4210_ = v_isSharedCheck_4217_;
goto v_resetjp_4208_;
}
v_resetjp_4208_:
{
uint8_t v___x_4211_; uint8_t v___x_4212_; uint8_t v___x_4213_; lean_object* v___x_4215_; 
v___x_4211_ = 0;
v___x_4212_ = 1;
v___x_4213_ = 2;
if (v_isShared_4210_ == 0)
{
v___x_4215_ = v___x_4209_;
goto v_reusejp_4214_;
}
else
{
lean_object* v_reuseFailAlloc_4216_; 
v_reuseFailAlloc_4216_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 0, v_foApprox_4194_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 1, v_ctxApprox_4195_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 2, v_quasiPatternApprox_4196_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 3, v_constApprox_4197_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 4, v_isDefEqStuckEx_4198_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 5, v_unificationHints_4199_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 6, v_proofIrrelevance_4200_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 7, v_assignSyntheticOpaque_4201_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 8, v_offsetCnstrs_4202_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 9, v_transparency_4203_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 11, v_univApprox_4204_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 17, v_zetaUnused_4205_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 19, v_canUnfoldPredicateConfig_4206_);
lean_ctor_set_uint8(v_reuseFailAlloc_4216_, 20, v_stringLitToCtor_4207_);
v___x_4215_ = v_reuseFailAlloc_4216_;
goto v_reusejp_4214_;
}
v_reusejp_4214_:
{
lean_ctor_set_uint8(v___x_4215_, 10, v___x_4211_);
lean_ctor_set_uint8(v___x_4215_, 12, v___x_4212_);
lean_ctor_set_uint8(v___x_4215_, 13, v___x_4212_);
lean_ctor_set_uint8(v___x_4215_, 14, v___x_4213_);
lean_ctor_set_uint8(v___x_4215_, 15, v___x_4212_);
lean_ctor_set_uint8(v___x_4215_, 16, v___x_4212_);
lean_ctor_set_uint8(v___x_4215_, 18, v___x_4212_);
return v___x_4215_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__1(lean_object* v___x_4218_, lean_object* v_e_4219_, lean_object* v___x_4220_, lean_object* v___y_4221_, lean_object* v___y_4222_, lean_object* v___y_4223_, lean_object* v___y_4224_, lean_object* v___y_4225_, lean_object* v___y_4226_){
_start:
{
lean_object* v___x_4228_; lean_object* v_a_4230_; lean_object* v___x_4233_; 
v___x_4228_ = lean_st_mk_ref(v___x_4218_);
lean_inc_ref(v_e_4219_);
v___x_4233_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_hasDepLet(v_e_4219_, v___x_4220_, v___x_4228_, v___y_4221_, v___y_4222_, v___y_4223_, v___y_4224_, v___y_4225_, v___y_4226_);
if (lean_ptr_tag(v___x_4233_) == 0)
{
lean_object* v_a_4234_; uint8_t v___x_4235_; 
v_a_4234_ = lean_ctor_get(v___x_4233_, 0);
lean_inc(v_a_4234_);
lean_dec_ref_known(v___x_4233_, 1);
v___x_4235_ = lean_unbox(v_a_4234_);
lean_dec(v_a_4234_);
if (v___x_4235_ == 0)
{
v_a_4230_ = v_e_4219_;
goto v___jp_4229_;
}
else
{
lean_object* v___x_4236_; 
v___x_4236_ = l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visit(v_e_4219_, v___x_4220_, v___x_4228_, v___y_4221_, v___y_4222_, v___y_4223_, v___y_4224_, v___y_4225_, v___y_4226_);
if (lean_ptr_tag(v___x_4236_) == 0)
{
lean_object* v_a_4237_; 
v_a_4237_ = lean_ctor_get(v___x_4236_, 0);
lean_inc(v_a_4237_);
lean_dec_ref_known(v___x_4236_, 1);
v_a_4230_ = v_a_4237_;
goto v___jp_4229_;
}
else
{
lean_dec(v___x_4228_);
return v___x_4236_;
}
}
}
else
{
lean_object* v_a_4238_; lean_object* v___x_4240_; uint8_t v_isShared_4241_; uint8_t v_isSharedCheck_4245_; 
lean_dec(v___x_4228_);
lean_dec_ref(v_e_4219_);
v_a_4238_ = lean_ctor_get(v___x_4233_, 0);
v_isSharedCheck_4245_ = !lean_is_exclusive(v___x_4233_);
if (v_isSharedCheck_4245_ == 0)
{
v___x_4240_ = v___x_4233_;
v_isShared_4241_ = v_isSharedCheck_4245_;
goto v_resetjp_4239_;
}
else
{
lean_inc(v_a_4238_);
lean_dec(v___x_4233_);
v___x_4240_ = lean_box(0);
v_isShared_4241_ = v_isSharedCheck_4245_;
goto v_resetjp_4239_;
}
v_resetjp_4239_:
{
lean_object* v___x_4243_; 
if (v_isShared_4241_ == 0)
{
v___x_4243_ = v___x_4240_;
goto v_reusejp_4242_;
}
else
{
lean_object* v_reuseFailAlloc_4244_; 
v_reuseFailAlloc_4244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4244_, 0, v_a_4238_);
v___x_4243_ = v_reuseFailAlloc_4244_;
goto v_reusejp_4242_;
}
v_reusejp_4242_:
{
return v___x_4243_;
}
}
}
v___jp_4229_:
{
lean_object* v___x_4231_; lean_object* v___x_4232_; 
v___x_4231_ = lean_st_ref_get(v___x_4228_);
lean_dec(v___x_4228_);
lean_dec(v___x_4231_);
v___x_4232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4232_, 0, v_a_4230_);
return v___x_4232_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__1___boxed(lean_object* v___x_4246_, lean_object* v_e_4247_, lean_object* v___x_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_, lean_object* v___y_4254_, lean_object* v___y_4255_){
_start:
{
lean_object* v_res_4256_; 
v_res_4256_ = l_Lean_Meta_Sym_letToHave___lam__1(v___x_4246_, v_e_4247_, v___x_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_, v___y_4254_);
lean_dec(v___y_4254_);
lean_dec_ref(v___y_4253_);
lean_dec(v___y_4252_);
lean_dec_ref(v___y_4251_);
lean_dec(v___y_4250_);
lean_dec_ref(v___y_4249_);
lean_dec_ref(v___x_4248_);
return v_res_4256_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__2___closed__0(void){
_start:
{
lean_object* v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; 
v___x_4257_ = lean_unsigned_to_nat(0u);
v___x_4258_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withNewScope___redArg___closed__1);
v___x_4259_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4259_, 0, v___x_4258_);
lean_ctor_set(v___x_4259_, 1, v___x_4258_);
lean_ctor_set(v___x_4259_, 2, v___x_4258_);
lean_ctor_set(v___x_4259_, 3, v___x_4258_);
lean_ctor_set(v___x_4259_, 4, v___x_4258_);
lean_ctor_set(v___x_4259_, 5, v___x_4257_);
return v___x_4259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__2(lean_object* v_e_4260_, lean_object* v_____do__lift_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_, lean_object* v___y_4267_){
_start:
{
lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; lean_object* v___f_4272_; lean_object* v___x_4273_; 
v___x_4269_ = ((lean_object*)(l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_withBinder___redArg___closed__0));
v___x_4270_ = lean_obj_once(&l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2, &l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_visitClosed___redArg___closed__2);
v___x_4271_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__2___closed__0, &l_Lean_Meta_Sym_letToHave___lam__2___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__2___closed__0);
v___f_4272_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_letToHave___lam__1___boxed), 10, 3);
lean_closure_set(v___f_4272_, 0, v___x_4271_);
lean_closure_set(v___f_4272_, 1, v_e_4260_);
lean_closure_set(v___f_4272_, 2, v___x_4270_);
v___x_4273_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_Sym_letToHave_spec__0___redArg(v_____do__lift_4261_, v___x_4269_, v___f_4272_, v___y_4262_, v___y_4263_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_);
return v___x_4273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__2___boxed(lean_object* v_e_4274_, lean_object* v_____do__lift_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_, lean_object* v___y_4281_, lean_object* v___y_4282_){
_start:
{
lean_object* v_res_4283_; 
v_res_4283_ = l_Lean_Meta_Sym_letToHave___lam__2(v_e_4274_, v_____do__lift_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_);
lean_dec(v___y_4281_);
lean_dec_ref(v___y_4280_);
lean_dec(v___y_4279_);
lean_dec_ref(v___y_4278_);
lean_dec(v___y_4277_);
lean_dec_ref(v___y_4276_);
return v_res_4283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__3(lean_object* v___y_4284_, lean_object* v_cache_4285_, lean_object* v_a_x3f_4286_){
_start:
{
lean_object* v___x_4288_; lean_object* v_mctx_4289_; lean_object* v_zetaDeltaFVarIds_4290_; lean_object* v_postponed_4291_; lean_object* v_diag_4292_; lean_object* v___x_4294_; uint8_t v_isShared_4295_; uint8_t v_isSharedCheck_4302_; 
v___x_4288_ = lean_st_ref_take(v___y_4284_);
v_mctx_4289_ = lean_ctor_get(v___x_4288_, 0);
v_zetaDeltaFVarIds_4290_ = lean_ctor_get(v___x_4288_, 2);
v_postponed_4291_ = lean_ctor_get(v___x_4288_, 3);
v_diag_4292_ = lean_ctor_get(v___x_4288_, 4);
v_isSharedCheck_4302_ = !lean_is_exclusive(v___x_4288_);
if (v_isSharedCheck_4302_ == 0)
{
lean_object* v_unused_4303_; 
v_unused_4303_ = lean_ctor_get(v___x_4288_, 1);
lean_dec(v_unused_4303_);
v___x_4294_ = v___x_4288_;
v_isShared_4295_ = v_isSharedCheck_4302_;
goto v_resetjp_4293_;
}
else
{
lean_inc(v_diag_4292_);
lean_inc(v_postponed_4291_);
lean_inc(v_zetaDeltaFVarIds_4290_);
lean_inc(v_mctx_4289_);
lean_dec(v___x_4288_);
v___x_4294_ = lean_box(0);
v_isShared_4295_ = v_isSharedCheck_4302_;
goto v_resetjp_4293_;
}
v_resetjp_4293_:
{
lean_object* v___x_4296_; lean_object* v___x_4298_; 
v___x_4296_ = lean_box(0);
if (v_isShared_4295_ == 0)
{
lean_ctor_set(v___x_4294_, 1, v_cache_4285_);
v___x_4298_ = v___x_4294_;
goto v_reusejp_4297_;
}
else
{
lean_object* v_reuseFailAlloc_4301_; 
v_reuseFailAlloc_4301_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4301_, 0, v_mctx_4289_);
lean_ctor_set(v_reuseFailAlloc_4301_, 1, v_cache_4285_);
lean_ctor_set(v_reuseFailAlloc_4301_, 2, v_zetaDeltaFVarIds_4290_);
lean_ctor_set(v_reuseFailAlloc_4301_, 3, v_postponed_4291_);
lean_ctor_set(v_reuseFailAlloc_4301_, 4, v_diag_4292_);
v___x_4298_ = v_reuseFailAlloc_4301_;
goto v_reusejp_4297_;
}
v_reusejp_4297_:
{
lean_object* v___x_4299_; lean_object* v___x_4300_; 
v___x_4299_ = lean_st_ref_put(v___y_4284_, v___x_4298_);
v___x_4300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4300_, 0, v___x_4296_);
return v___x_4300_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__3___boxed(lean_object* v___y_4304_, lean_object* v_cache_4305_, lean_object* v_a_x3f_4306_, lean_object* v___y_4307_){
_start:
{
lean_object* v_res_4308_; 
v_res_4308_ = l_Lean_Meta_Sym_letToHave___lam__3(v___y_4304_, v_cache_4305_, v_a_x3f_4306_);
lean_dec(v_a_x3f_4306_);
lean_dec(v___y_4304_);
return v_res_4308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__4(lean_object* v___y_4309_, lean_object* v_zetaDeltaFVarIds_4310_, lean_object* v_a_x3f_4311_){
_start:
{
lean_object* v___x_4313_; lean_object* v_mctx_4314_; lean_object* v_cache_4315_; lean_object* v_postponed_4316_; lean_object* v_diag_4317_; lean_object* v___x_4319_; uint8_t v_isShared_4320_; uint8_t v_isSharedCheck_4327_; 
v___x_4313_ = lean_st_ref_take(v___y_4309_);
v_mctx_4314_ = lean_ctor_get(v___x_4313_, 0);
v_cache_4315_ = lean_ctor_get(v___x_4313_, 1);
v_postponed_4316_ = lean_ctor_get(v___x_4313_, 3);
v_diag_4317_ = lean_ctor_get(v___x_4313_, 4);
v_isSharedCheck_4327_ = !lean_is_exclusive(v___x_4313_);
if (v_isSharedCheck_4327_ == 0)
{
lean_object* v_unused_4328_; 
v_unused_4328_ = lean_ctor_get(v___x_4313_, 2);
lean_dec(v_unused_4328_);
v___x_4319_ = v___x_4313_;
v_isShared_4320_ = v_isSharedCheck_4327_;
goto v_resetjp_4318_;
}
else
{
lean_inc(v_diag_4317_);
lean_inc(v_postponed_4316_);
lean_inc(v_cache_4315_);
lean_inc(v_mctx_4314_);
lean_dec(v___x_4313_);
v___x_4319_ = lean_box(0);
v_isShared_4320_ = v_isSharedCheck_4327_;
goto v_resetjp_4318_;
}
v_resetjp_4318_:
{
lean_object* v___x_4321_; lean_object* v___x_4323_; 
v___x_4321_ = lean_box(0);
if (v_isShared_4320_ == 0)
{
lean_ctor_set(v___x_4319_, 2, v_zetaDeltaFVarIds_4310_);
v___x_4323_ = v___x_4319_;
goto v_reusejp_4322_;
}
else
{
lean_object* v_reuseFailAlloc_4326_; 
v_reuseFailAlloc_4326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4326_, 0, v_mctx_4314_);
lean_ctor_set(v_reuseFailAlloc_4326_, 1, v_cache_4315_);
lean_ctor_set(v_reuseFailAlloc_4326_, 2, v_zetaDeltaFVarIds_4310_);
lean_ctor_set(v_reuseFailAlloc_4326_, 3, v_postponed_4316_);
lean_ctor_set(v_reuseFailAlloc_4326_, 4, v_diag_4317_);
v___x_4323_ = v_reuseFailAlloc_4326_;
goto v_reusejp_4322_;
}
v_reusejp_4322_:
{
lean_object* v___x_4324_; lean_object* v___x_4325_; 
v___x_4324_ = lean_st_ref_put(v___y_4309_, v___x_4323_);
v___x_4325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4325_, 0, v___x_4321_);
return v___x_4325_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__4___boxed(lean_object* v___y_4329_, lean_object* v_zetaDeltaFVarIds_4330_, lean_object* v_a_x3f_4331_, lean_object* v___y_4332_){
_start:
{
lean_object* v_res_4333_; 
v_res_4333_ = l_Lean_Meta_Sym_letToHave___lam__4(v___y_4329_, v_zetaDeltaFVarIds_4330_, v_a_x3f_4331_);
lean_dec(v_a_x3f_4331_);
lean_dec(v___y_4329_);
return v_res_4333_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_4334_; lean_object* v___x_4335_; 
v___x_4334_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0);
v___x_4335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4335_, 0, v___x_4334_);
return v___x_4335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_4337_; 
v___x_4337_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___closed__0);
return v___x_4337_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_4338_){
_start:
{
lean_object* v_res_4339_; 
v_res_4339_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg();
return v_res_4339_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0(void){
_start:
{
lean_object* v___x_4340_; 
v___x_4340_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1___redArg();
return v___x_4340_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__1(void){
_start:
{
lean_object* v___x_4341_; lean_object* v___x_4342_; 
v___x_4341_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0);
v___x_4342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4342_, 0, v___x_4341_);
return v___x_4342_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__2(void){
_start:
{
lean_object* v___x_4343_; lean_object* v___x_4344_; 
v___x_4343_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__1, &l_Lean_Meta_Sym_letToHave___lam__5___closed__1_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__1);
v___x_4344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4344_, 0, v___x_4343_);
lean_ctor_set(v___x_4344_, 1, v___x_4343_);
return v___x_4344_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__3(void){
_start:
{
lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v___x_4347_; 
v___x_4345_ = lean_unsigned_to_nat(0u);
v___x_4346_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__1, &l_Lean_Meta_Sym_letToHave___lam__5___closed__1_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__1);
v___x_4347_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4347_, 0, v___x_4346_);
lean_ctor_set(v___x_4347_, 1, v___x_4346_);
lean_ctor_set(v___x_4347_, 2, v___x_4345_);
return v___x_4347_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__4(void){
_start:
{
lean_object* v___x_4348_; lean_object* v___x_4349_; 
v___x_4348_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0);
v___x_4349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4349_, 0, v___x_4348_);
lean_ctor_set(v___x_4349_, 1, v___x_4348_);
return v___x_4349_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__5(void){
_start:
{
lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; 
v___x_4350_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0);
v___x_4351_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__4, &l_Lean_Meta_Sym_letToHave___lam__5___closed__4_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__4);
v___x_4352_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__3, &l_Lean_Meta_Sym_letToHave___lam__5___closed__3_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__3);
v___x_4353_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__2, &l_Lean_Meta_Sym_letToHave___lam__5___closed__2_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__2);
v___x_4354_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__1, &l_Lean_Meta_Sym_letToHave___lam__5___closed__1_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__1);
v___x_4355_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__0, &l_Lean_Meta_Sym_letToHave___lam__5___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0);
v___x_4356_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_4356_, 0, v___x_4355_);
lean_ctor_set(v___x_4356_, 1, v___x_4354_);
lean_ctor_set(v___x_4356_, 2, v___x_4353_);
lean_ctor_set(v___x_4356_, 3, v___x_4354_);
lean_ctor_set(v___x_4356_, 4, v___x_4354_);
lean_ctor_set(v___x_4356_, 5, v___x_4354_);
lean_ctor_set(v___x_4356_, 6, v___x_4352_);
lean_ctor_set(v___x_4356_, 7, v___x_4351_);
lean_ctor_set(v___x_4356_, 8, v___x_4350_);
return v___x_4356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__5(uint8_t v___x_4357_, lean_object* v___f_4358_, lean_object* v___f_4359_, lean_object* v___y_4360_, lean_object* v___y_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_, lean_object* v___y_4364_, lean_object* v___y_4365_){
_start:
{
lean_object* v___x_4367_; lean_object* v___x_4368_; lean_object* v_cache_4369_; lean_object* v_a_4371_; lean_object* v___x_4382_; lean_object* v_mctx_4383_; lean_object* v_zetaDeltaFVarIds_4384_; lean_object* v_postponed_4385_; lean_object* v_diag_4386_; lean_object* v___x_4388_; uint8_t v_isShared_4389_; uint8_t v_isSharedCheck_4458_; 
v___x_4367_ = lean_box(1);
v___x_4368_ = lean_st_ref_get(v___y_4363_);
v_cache_4369_ = lean_ctor_get(v___x_4368_, 1);
lean_inc_ref(v_cache_4369_);
lean_dec(v___x_4368_);
v___x_4382_ = lean_st_ref_take(v___y_4363_);
v_mctx_4383_ = lean_ctor_get(v___x_4382_, 0);
v_zetaDeltaFVarIds_4384_ = lean_ctor_get(v___x_4382_, 2);
v_postponed_4385_ = lean_ctor_get(v___x_4382_, 3);
v_diag_4386_ = lean_ctor_get(v___x_4382_, 4);
v_isSharedCheck_4458_ = !lean_is_exclusive(v___x_4382_);
if (v_isSharedCheck_4458_ == 0)
{
lean_object* v_unused_4459_; 
v_unused_4459_ = lean_ctor_get(v___x_4382_, 1);
lean_dec(v_unused_4459_);
v___x_4388_ = v___x_4382_;
v_isShared_4389_ = v_isSharedCheck_4458_;
goto v_resetjp_4387_;
}
else
{
lean_inc(v_diag_4386_);
lean_inc(v_postponed_4385_);
lean_inc(v_zetaDeltaFVarIds_4384_);
lean_inc(v_mctx_4383_);
lean_dec(v___x_4382_);
v___x_4388_ = lean_box(0);
v_isShared_4389_ = v_isSharedCheck_4458_;
goto v_resetjp_4387_;
}
v___jp_4370_:
{
lean_object* v___x_4372_; lean_object* v___x_4373_; lean_object* v___x_4375_; uint8_t v_isShared_4376_; uint8_t v_isSharedCheck_4380_; 
v___x_4372_ = lean_box(0);
v___x_4373_ = l_Lean_Meta_Sym_letToHave___lam__3(v___y_4363_, v_cache_4369_, v___x_4372_);
v_isSharedCheck_4380_ = !lean_is_exclusive(v___x_4373_);
if (v_isSharedCheck_4380_ == 0)
{
lean_object* v_unused_4381_; 
v_unused_4381_ = lean_ctor_get(v___x_4373_, 0);
lean_dec(v_unused_4381_);
v___x_4375_ = v___x_4373_;
v_isShared_4376_ = v_isSharedCheck_4380_;
goto v_resetjp_4374_;
}
else
{
lean_dec(v___x_4373_);
v___x_4375_ = lean_box(0);
v_isShared_4376_ = v_isSharedCheck_4380_;
goto v_resetjp_4374_;
}
v_resetjp_4374_:
{
lean_object* v___x_4378_; 
if (v_isShared_4376_ == 0)
{
lean_ctor_set_tag(v___x_4375_, 1);
lean_ctor_set(v___x_4375_, 0, v_a_4371_);
v___x_4378_ = v___x_4375_;
goto v_reusejp_4377_;
}
else
{
lean_object* v_reuseFailAlloc_4379_; 
v_reuseFailAlloc_4379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4379_, 0, v_a_4371_);
v___x_4378_ = v_reuseFailAlloc_4379_;
goto v_reusejp_4377_;
}
v_reusejp_4377_:
{
return v___x_4378_;
}
}
}
v_resetjp_4387_:
{
lean_object* v___x_4390_; lean_object* v___x_4392_; 
v___x_4390_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__5, &l_Lean_Meta_Sym_letToHave___lam__5___closed__5_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__5);
if (v_isShared_4389_ == 0)
{
lean_ctor_set(v___x_4388_, 1, v___x_4390_);
v___x_4392_ = v___x_4388_;
goto v_reusejp_4391_;
}
else
{
lean_object* v_reuseFailAlloc_4457_; 
v_reuseFailAlloc_4457_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4457_, 0, v_mctx_4383_);
lean_ctor_set(v_reuseFailAlloc_4457_, 1, v___x_4390_);
lean_ctor_set(v_reuseFailAlloc_4457_, 2, v_zetaDeltaFVarIds_4384_);
lean_ctor_set(v_reuseFailAlloc_4457_, 3, v_postponed_4385_);
lean_ctor_set(v_reuseFailAlloc_4457_, 4, v_diag_4386_);
v___x_4392_ = v_reuseFailAlloc_4457_;
goto v_reusejp_4391_;
}
v_reusejp_4391_:
{
lean_object* v___x_4393_; lean_object* v_keyedConfig_4394_; lean_object* v_zetaDeltaSet_4395_; lean_object* v_lctx_4396_; lean_object* v_localInstances_4397_; lean_object* v_defEqCtx_x3f_4398_; lean_object* v_synthPendingDepth_4399_; lean_object* v_customCanUnfoldPredicate_x3f_4400_; uint8_t v_univApprox_4401_; uint8_t v_inTypeClassResolution_4402_; uint8_t v_cacheInferType_4403_; uint8_t v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; lean_object* v_mctx_4407_; lean_object* v_cache_4408_; lean_object* v_zetaDeltaFVarIds_4409_; lean_object* v_postponed_4410_; lean_object* v_diag_4411_; lean_object* v___x_4413_; uint8_t v_isShared_4414_; uint8_t v_isSharedCheck_4456_; 
v___x_4393_ = lean_st_ref_put(v___y_4363_, v___x_4392_);
v_keyedConfig_4394_ = lean_ctor_get(v___y_4362_, 0);
v_zetaDeltaSet_4395_ = lean_ctor_get(v___y_4362_, 1);
v_lctx_4396_ = lean_ctor_get(v___y_4362_, 2);
v_localInstances_4397_ = lean_ctor_get(v___y_4362_, 3);
v_defEqCtx_x3f_4398_ = lean_ctor_get(v___y_4362_, 4);
v_synthPendingDepth_4399_ = lean_ctor_get(v___y_4362_, 5);
v_customCanUnfoldPredicate_x3f_4400_ = lean_ctor_get(v___y_4362_, 6);
v_univApprox_4401_ = lean_ctor_get_uint8(v___y_4362_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4402_ = lean_ctor_get_uint8(v___y_4362_, sizeof(void*)*7 + 2);
v_cacheInferType_4403_ = lean_ctor_get_uint8(v___y_4362_, sizeof(void*)*7 + 3);
v___x_4404_ = 1;
lean_inc(v_customCanUnfoldPredicate_x3f_4400_);
lean_inc(v_synthPendingDepth_4399_);
lean_inc(v_defEqCtx_x3f_4398_);
lean_inc_ref(v_localInstances_4397_);
lean_inc_ref(v_lctx_4396_);
lean_inc(v_zetaDeltaSet_4395_);
lean_inc_ref(v_keyedConfig_4394_);
v___x_4405_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4405_, 0, v_keyedConfig_4394_);
lean_ctor_set(v___x_4405_, 1, v_zetaDeltaSet_4395_);
lean_ctor_set(v___x_4405_, 2, v_lctx_4396_);
lean_ctor_set(v___x_4405_, 3, v_localInstances_4397_);
lean_ctor_set(v___x_4405_, 4, v_defEqCtx_x3f_4398_);
lean_ctor_set(v___x_4405_, 5, v_synthPendingDepth_4399_);
lean_ctor_set(v___x_4405_, 6, v_customCanUnfoldPredicate_x3f_4400_);
lean_ctor_set_uint8(v___x_4405_, sizeof(void*)*7, v___x_4404_);
lean_ctor_set_uint8(v___x_4405_, sizeof(void*)*7 + 1, v_univApprox_4401_);
lean_ctor_set_uint8(v___x_4405_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4402_);
lean_ctor_set_uint8(v___x_4405_, sizeof(void*)*7 + 3, v_cacheInferType_4403_);
v___x_4406_ = lean_st_ref_take(v___y_4363_);
v_mctx_4407_ = lean_ctor_get(v___x_4406_, 0);
v_cache_4408_ = lean_ctor_get(v___x_4406_, 1);
v_zetaDeltaFVarIds_4409_ = lean_ctor_get(v___x_4406_, 2);
v_postponed_4410_ = lean_ctor_get(v___x_4406_, 3);
v_diag_4411_ = lean_ctor_get(v___x_4406_, 4);
v_isSharedCheck_4456_ = !lean_is_exclusive(v___x_4406_);
if (v_isSharedCheck_4456_ == 0)
{
v___x_4413_ = v___x_4406_;
v_isShared_4414_ = v_isSharedCheck_4456_;
goto v_resetjp_4412_;
}
else
{
lean_inc(v_diag_4411_);
lean_inc(v_postponed_4410_);
lean_inc(v_zetaDeltaFVarIds_4409_);
lean_inc(v_cache_4408_);
lean_inc(v_mctx_4407_);
lean_dec(v___x_4406_);
v___x_4413_ = lean_box(0);
v_isShared_4414_ = v_isSharedCheck_4456_;
goto v_resetjp_4412_;
}
v_resetjp_4412_:
{
lean_object* v_a_4416_; lean_object* v_a_4420_; lean_object* v___x_4433_; 
if (v_isShared_4414_ == 0)
{
lean_ctor_set(v___x_4413_, 2, v___x_4367_);
v___x_4433_ = v___x_4413_;
goto v_reusejp_4432_;
}
else
{
lean_object* v_reuseFailAlloc_4455_; 
v_reuseFailAlloc_4455_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4455_, 0, v_mctx_4407_);
lean_ctor_set(v_reuseFailAlloc_4455_, 1, v_cache_4408_);
lean_ctor_set(v_reuseFailAlloc_4455_, 2, v___x_4367_);
lean_ctor_set(v_reuseFailAlloc_4455_, 3, v_postponed_4410_);
lean_ctor_set(v_reuseFailAlloc_4455_, 4, v_diag_4411_);
v___x_4433_ = v_reuseFailAlloc_4455_;
goto v_reusejp_4432_;
}
v___jp_4415_:
{
lean_object* v___x_4417_; lean_object* v___x_4418_; 
v___x_4417_ = lean_box(0);
v___x_4418_ = l_Lean_Meta_Sym_letToHave___lam__4(v___y_4363_, v_zetaDeltaFVarIds_4409_, v___x_4417_);
lean_dec_ref(v___x_4418_);
v_a_4371_ = v_a_4416_;
goto v___jp_4370_;
}
v___jp_4419_:
{
lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4425_; uint8_t v_isShared_4426_; uint8_t v_isSharedCheck_4430_; 
lean_inc(v_a_4420_);
v___x_4421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4421_, 0, v_a_4420_);
v___x_4422_ = l_Lean_Meta_Sym_letToHave___lam__4(v___y_4363_, v_zetaDeltaFVarIds_4409_, v___x_4421_);
lean_dec_ref(v___x_4422_);
v___x_4423_ = l_Lean_Meta_Sym_letToHave___lam__3(v___y_4363_, v_cache_4369_, v___x_4421_);
lean_dec_ref_known(v___x_4421_, 1);
v_isSharedCheck_4430_ = !lean_is_exclusive(v___x_4423_);
if (v_isSharedCheck_4430_ == 0)
{
lean_object* v_unused_4431_; 
v_unused_4431_ = lean_ctor_get(v___x_4423_, 0);
lean_dec(v_unused_4431_);
v___x_4425_ = v___x_4423_;
v_isShared_4426_ = v_isSharedCheck_4430_;
goto v_resetjp_4424_;
}
else
{
lean_dec(v___x_4423_);
v___x_4425_ = lean_box(0);
v_isShared_4426_ = v_isSharedCheck_4430_;
goto v_resetjp_4424_;
}
v_resetjp_4424_:
{
lean_object* v___x_4428_; 
if (v_isShared_4426_ == 0)
{
lean_ctor_set(v___x_4425_, 0, v_a_4420_);
v___x_4428_ = v___x_4425_;
goto v_reusejp_4427_;
}
else
{
lean_object* v_reuseFailAlloc_4429_; 
v_reuseFailAlloc_4429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4429_, 0, v_a_4420_);
v___x_4428_ = v_reuseFailAlloc_4429_;
goto v_reusejp_4427_;
}
v_reusejp_4427_:
{
return v___x_4428_;
}
}
}
v_reusejp_4432_:
{
lean_object* v___x_4434_; lean_object* v___x_4435_; uint8_t v_transparency_4436_; uint8_t v___x_4437_; 
v___x_4434_ = lean_st_ref_put(v___y_4363_, v___x_4433_);
v___x_4435_ = l_Lean_Meta_Context_config(v___x_4405_);
lean_dec_ref_known(v___x_4405_, 7);
v_transparency_4436_ = lean_ctor_get_uint8(v___x_4435_, 9);
v___x_4437_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4436_, v___x_4357_);
if (v___x_4437_ == 0)
{
lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; lean_object* v___x_4441_; uint64_t v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; 
lean_dec_ref(v___x_4435_);
lean_inc_ref(v_keyedConfig_4394_);
v___x_4438_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4357_, v_keyedConfig_4394_);
lean_inc_n(v_customCanUnfoldPredicate_x3f_4400_, 2);
lean_inc_n(v_synthPendingDepth_4399_, 2);
lean_inc_n(v_defEqCtx_x3f_4398_, 2);
lean_inc_ref_n(v_localInstances_4397_, 2);
lean_inc_ref_n(v_lctx_4396_, 3);
lean_inc_n(v_zetaDeltaSet_4395_, 2);
v___x_4439_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4439_, 0, v___x_4438_);
lean_ctor_set(v___x_4439_, 1, v_zetaDeltaSet_4395_);
lean_ctor_set(v___x_4439_, 2, v_lctx_4396_);
lean_ctor_set(v___x_4439_, 3, v_localInstances_4397_);
lean_ctor_set(v___x_4439_, 4, v_defEqCtx_x3f_4398_);
lean_ctor_set(v___x_4439_, 5, v_synthPendingDepth_4399_);
lean_ctor_set(v___x_4439_, 6, v_customCanUnfoldPredicate_x3f_4400_);
lean_ctor_set_uint8(v___x_4439_, sizeof(void*)*7, v___x_4404_);
lean_ctor_set_uint8(v___x_4439_, sizeof(void*)*7 + 1, v_univApprox_4401_);
lean_ctor_set_uint8(v___x_4439_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4402_);
lean_ctor_set_uint8(v___x_4439_, sizeof(void*)*7 + 3, v_cacheInferType_4403_);
v___x_4440_ = l_Lean_Meta_Context_config(v___x_4439_);
lean_dec_ref_known(v___x_4439_, 7);
v___x_4441_ = lean_apply_1(v___f_4358_, v___x_4440_);
v___x_4442_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4441_);
v___x_4443_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4443_, 0, v___x_4441_);
lean_ctor_set_uint64(v___x_4443_, sizeof(void*)*1, v___x_4442_);
v___x_4444_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4444_, 0, v___x_4443_);
lean_ctor_set(v___x_4444_, 1, v_zetaDeltaSet_4395_);
lean_ctor_set(v___x_4444_, 2, v_lctx_4396_);
lean_ctor_set(v___x_4444_, 3, v_localInstances_4397_);
lean_ctor_set(v___x_4444_, 4, v_defEqCtx_x3f_4398_);
lean_ctor_set(v___x_4444_, 5, v_synthPendingDepth_4399_);
lean_ctor_set(v___x_4444_, 6, v_customCanUnfoldPredicate_x3f_4400_);
lean_ctor_set_uint8(v___x_4444_, sizeof(void*)*7, v___x_4404_);
lean_ctor_set_uint8(v___x_4444_, sizeof(void*)*7 + 1, v_univApprox_4401_);
lean_ctor_set_uint8(v___x_4444_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4402_);
lean_ctor_set_uint8(v___x_4444_, sizeof(void*)*7 + 3, v_cacheInferType_4403_);
lean_inc(v___y_4365_);
lean_inc_ref(v___y_4364_);
lean_inc(v___y_4363_);
lean_inc(v___y_4361_);
lean_inc_ref(v___y_4360_);
v___x_4445_ = lean_apply_8(v___f_4359_, v_lctx_4396_, v___y_4360_, v___y_4361_, v___x_4444_, v___y_4363_, v___y_4364_, v___y_4365_, lean_box(0));
if (lean_ptr_tag(v___x_4445_) == 0)
{
lean_object* v_a_4446_; 
v_a_4446_ = lean_ctor_get(v___x_4445_, 0);
lean_inc(v_a_4446_);
lean_dec_ref_known(v___x_4445_, 1);
v_a_4420_ = v_a_4446_;
goto v___jp_4419_;
}
else
{
lean_object* v_a_4447_; 
v_a_4447_ = lean_ctor_get(v___x_4445_, 0);
lean_inc(v_a_4447_);
lean_dec_ref_known(v___x_4445_, 1);
v_a_4416_ = v_a_4447_;
goto v___jp_4415_;
}
}
else
{
lean_object* v___x_4448_; uint64_t v___x_4449_; lean_object* v___x_4450_; lean_object* v___x_4451_; lean_object* v___x_4452_; 
v___x_4448_ = lean_apply_1(v___f_4358_, v___x_4435_);
v___x_4449_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4448_);
v___x_4450_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4450_, 0, v___x_4448_);
lean_ctor_set_uint64(v___x_4450_, sizeof(void*)*1, v___x_4449_);
lean_inc(v_customCanUnfoldPredicate_x3f_4400_);
lean_inc(v_synthPendingDepth_4399_);
lean_inc(v_defEqCtx_x3f_4398_);
lean_inc_ref(v_localInstances_4397_);
lean_inc_ref_n(v_lctx_4396_, 2);
lean_inc(v_zetaDeltaSet_4395_);
v___x_4451_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4451_, 0, v___x_4450_);
lean_ctor_set(v___x_4451_, 1, v_zetaDeltaSet_4395_);
lean_ctor_set(v___x_4451_, 2, v_lctx_4396_);
lean_ctor_set(v___x_4451_, 3, v_localInstances_4397_);
lean_ctor_set(v___x_4451_, 4, v_defEqCtx_x3f_4398_);
lean_ctor_set(v___x_4451_, 5, v_synthPendingDepth_4399_);
lean_ctor_set(v___x_4451_, 6, v_customCanUnfoldPredicate_x3f_4400_);
lean_ctor_set_uint8(v___x_4451_, sizeof(void*)*7, v___x_4404_);
lean_ctor_set_uint8(v___x_4451_, sizeof(void*)*7 + 1, v_univApprox_4401_);
lean_ctor_set_uint8(v___x_4451_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4402_);
lean_ctor_set_uint8(v___x_4451_, sizeof(void*)*7 + 3, v_cacheInferType_4403_);
lean_inc(v___y_4365_);
lean_inc_ref(v___y_4364_);
lean_inc(v___y_4363_);
lean_inc(v___y_4361_);
lean_inc_ref(v___y_4360_);
v___x_4452_ = lean_apply_8(v___f_4359_, v_lctx_4396_, v___y_4360_, v___y_4361_, v___x_4451_, v___y_4363_, v___y_4364_, v___y_4365_, lean_box(0));
if (lean_ptr_tag(v___x_4452_) == 0)
{
lean_object* v_a_4453_; 
v_a_4453_ = lean_ctor_get(v___x_4452_, 0);
lean_inc(v_a_4453_);
lean_dec_ref_known(v___x_4452_, 1);
v_a_4420_ = v_a_4453_;
goto v___jp_4419_;
}
else
{
lean_object* v_a_4454_; 
v_a_4454_ = lean_ctor_get(v___x_4452_, 0);
lean_inc(v_a_4454_);
lean_dec_ref_known(v___x_4452_, 1);
v_a_4416_ = v_a_4454_;
goto v___jp_4415_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___lam__5___boxed(lean_object* v___x_4460_, lean_object* v___f_4461_, lean_object* v___f_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_){
_start:
{
uint8_t v___x_17774__boxed_4470_; lean_object* v_res_4471_; 
v___x_17774__boxed_4470_ = lean_unbox(v___x_4460_);
v_res_4471_ = l_Lean_Meta_Sym_letToHave___lam__5(v___x_17774__boxed_4470_, v___f_4461_, v___f_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_);
lean_dec(v___y_4468_);
lean_dec_ref(v___y_4467_);
lean_dec(v___y_4466_);
lean_dec_ref(v___y_4465_);
lean_dec(v___y_4464_);
lean_dec_ref(v___y_4463_);
return v_res_4471_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg(lean_object* v_msg_4472_, lean_object* v___y_4473_, lean_object* v___y_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_){
_start:
{
lean_object* v_ref_4478_; lean_object* v___x_4479_; lean_object* v_a_4480_; lean_object* v___x_4482_; uint8_t v_isShared_4483_; uint8_t v_isSharedCheck_4488_; 
v_ref_4478_ = lean_ctor_get(v___y_4475_, 2);
v___x_4479_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LetToHave_0__Lean_Meta_Sym_LetToHave_checkDefEq_spec__0_spec__0(v_msg_4472_, v___y_4473_, v___y_4474_, v___y_4475_, v___y_4476_);
v_a_4480_ = lean_ctor_get(v___x_4479_, 0);
v_isSharedCheck_4488_ = !lean_is_exclusive(v___x_4479_);
if (v_isSharedCheck_4488_ == 0)
{
v___x_4482_ = v___x_4479_;
v_isShared_4483_ = v_isSharedCheck_4488_;
goto v_resetjp_4481_;
}
else
{
lean_inc(v_a_4480_);
lean_dec(v___x_4479_);
v___x_4482_ = lean_box(0);
v_isShared_4483_ = v_isSharedCheck_4488_;
goto v_resetjp_4481_;
}
v_resetjp_4481_:
{
lean_object* v___x_4484_; lean_object* v___x_4486_; 
lean_inc(v_ref_4478_);
v___x_4484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4484_, 0, v_ref_4478_);
lean_ctor_set(v___x_4484_, 1, v_a_4480_);
if (v_isShared_4483_ == 0)
{
lean_ctor_set_tag(v___x_4482_, 1);
lean_ctor_set(v___x_4482_, 0, v___x_4484_);
v___x_4486_ = v___x_4482_;
goto v_reusejp_4485_;
}
else
{
lean_object* v_reuseFailAlloc_4487_; 
v_reuseFailAlloc_4487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4487_, 0, v___x_4484_);
v___x_4486_ = v_reuseFailAlloc_4487_;
goto v_reusejp_4485_;
}
v_reusejp_4485_:
{
return v___x_4486_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg___boxed(lean_object* v_msg_4489_, lean_object* v___y_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_, lean_object* v___y_4494_){
_start:
{
lean_object* v_res_4495_; 
v_res_4495_ = l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg(v_msg_4489_, v___y_4490_, v___y_4491_, v___y_4492_, v___y_4493_);
lean_dec(v___y_4493_);
lean_dec_ref(v___y_4492_);
lean_dec(v___y_4491_);
lean_dec_ref(v___y_4490_);
return v_res_4495_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0(lean_object* v___y_4496_, uint8_t v_isExporting_4497_, lean_object* v___x_4498_, lean_object* v___y_4499_, lean_object* v___x_4500_, lean_object* v_a_x3f_4501_){
_start:
{
lean_object* v___x_4503_; lean_object* v_env_4504_; lean_object* v_nextMacroScope_4505_; lean_object* v_ngen_4506_; lean_object* v_auxDeclNGen_4507_; lean_object* v_traceState_4508_; lean_object* v_recordedDeps_4509_; lean_object* v_messages_4510_; lean_object* v_infoState_4511_; lean_object* v_snapshotTasks_4512_; lean_object* v___x_4514_; uint8_t v_isShared_4515_; uint8_t v_isSharedCheck_4537_; 
v___x_4503_ = lean_st_ref_take(v___y_4496_);
v_env_4504_ = lean_ctor_get(v___x_4503_, 0);
v_nextMacroScope_4505_ = lean_ctor_get(v___x_4503_, 1);
v_ngen_4506_ = lean_ctor_get(v___x_4503_, 2);
v_auxDeclNGen_4507_ = lean_ctor_get(v___x_4503_, 3);
v_traceState_4508_ = lean_ctor_get(v___x_4503_, 4);
v_recordedDeps_4509_ = lean_ctor_get(v___x_4503_, 6);
v_messages_4510_ = lean_ctor_get(v___x_4503_, 7);
v_infoState_4511_ = lean_ctor_get(v___x_4503_, 8);
v_snapshotTasks_4512_ = lean_ctor_get(v___x_4503_, 9);
v_isSharedCheck_4537_ = !lean_is_exclusive(v___x_4503_);
if (v_isSharedCheck_4537_ == 0)
{
lean_object* v_unused_4538_; 
v_unused_4538_ = lean_ctor_get(v___x_4503_, 5);
lean_dec(v_unused_4538_);
v___x_4514_ = v___x_4503_;
v_isShared_4515_ = v_isSharedCheck_4537_;
goto v_resetjp_4513_;
}
else
{
lean_inc(v_snapshotTasks_4512_);
lean_inc(v_infoState_4511_);
lean_inc(v_messages_4510_);
lean_inc(v_recordedDeps_4509_);
lean_inc(v_traceState_4508_);
lean_inc(v_auxDeclNGen_4507_);
lean_inc(v_ngen_4506_);
lean_inc(v_nextMacroScope_4505_);
lean_inc(v_env_4504_);
lean_dec(v___x_4503_);
v___x_4514_ = lean_box(0);
v_isShared_4515_ = v_isSharedCheck_4537_;
goto v_resetjp_4513_;
}
v_resetjp_4513_:
{
lean_object* v___x_4516_; lean_object* v___x_4518_; 
v___x_4516_ = l_Lean_Environment_setExporting(v_env_4504_, v_isExporting_4497_);
if (v_isShared_4515_ == 0)
{
lean_ctor_set(v___x_4514_, 5, v___x_4498_);
lean_ctor_set(v___x_4514_, 0, v___x_4516_);
v___x_4518_ = v___x_4514_;
goto v_reusejp_4517_;
}
else
{
lean_object* v_reuseFailAlloc_4536_; 
v_reuseFailAlloc_4536_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4536_, 0, v___x_4516_);
lean_ctor_set(v_reuseFailAlloc_4536_, 1, v_nextMacroScope_4505_);
lean_ctor_set(v_reuseFailAlloc_4536_, 2, v_ngen_4506_);
lean_ctor_set(v_reuseFailAlloc_4536_, 3, v_auxDeclNGen_4507_);
lean_ctor_set(v_reuseFailAlloc_4536_, 4, v_traceState_4508_);
lean_ctor_set(v_reuseFailAlloc_4536_, 5, v___x_4498_);
lean_ctor_set(v_reuseFailAlloc_4536_, 6, v_recordedDeps_4509_);
lean_ctor_set(v_reuseFailAlloc_4536_, 7, v_messages_4510_);
lean_ctor_set(v_reuseFailAlloc_4536_, 8, v_infoState_4511_);
lean_ctor_set(v_reuseFailAlloc_4536_, 9, v_snapshotTasks_4512_);
v___x_4518_ = v_reuseFailAlloc_4536_;
goto v_reusejp_4517_;
}
v_reusejp_4517_:
{
lean_object* v___x_4519_; lean_object* v___x_4520_; lean_object* v_mctx_4521_; lean_object* v_zetaDeltaFVarIds_4522_; lean_object* v_postponed_4523_; lean_object* v_diag_4524_; lean_object* v___x_4526_; uint8_t v_isShared_4527_; uint8_t v_isSharedCheck_4534_; 
v___x_4519_ = lean_st_ref_put(v___y_4496_, v___x_4518_);
v___x_4520_ = lean_st_ref_take(v___y_4499_);
v_mctx_4521_ = lean_ctor_get(v___x_4520_, 0);
v_zetaDeltaFVarIds_4522_ = lean_ctor_get(v___x_4520_, 2);
v_postponed_4523_ = lean_ctor_get(v___x_4520_, 3);
v_diag_4524_ = lean_ctor_get(v___x_4520_, 4);
v_isSharedCheck_4534_ = !lean_is_exclusive(v___x_4520_);
if (v_isSharedCheck_4534_ == 0)
{
lean_object* v_unused_4535_; 
v_unused_4535_ = lean_ctor_get(v___x_4520_, 1);
lean_dec(v_unused_4535_);
v___x_4526_ = v___x_4520_;
v_isShared_4527_ = v_isSharedCheck_4534_;
goto v_resetjp_4525_;
}
else
{
lean_inc(v_diag_4524_);
lean_inc(v_postponed_4523_);
lean_inc(v_zetaDeltaFVarIds_4522_);
lean_inc(v_mctx_4521_);
lean_dec(v___x_4520_);
v___x_4526_ = lean_box(0);
v_isShared_4527_ = v_isSharedCheck_4534_;
goto v_resetjp_4525_;
}
v_resetjp_4525_:
{
lean_object* v___x_4528_; lean_object* v___x_4530_; 
v___x_4528_ = lean_box(0);
if (v_isShared_4527_ == 0)
{
lean_ctor_set(v___x_4526_, 1, v___x_4500_);
v___x_4530_ = v___x_4526_;
goto v_reusejp_4529_;
}
else
{
lean_object* v_reuseFailAlloc_4533_; 
v_reuseFailAlloc_4533_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4533_, 0, v_mctx_4521_);
lean_ctor_set(v_reuseFailAlloc_4533_, 1, v___x_4500_);
lean_ctor_set(v_reuseFailAlloc_4533_, 2, v_zetaDeltaFVarIds_4522_);
lean_ctor_set(v_reuseFailAlloc_4533_, 3, v_postponed_4523_);
lean_ctor_set(v_reuseFailAlloc_4533_, 4, v_diag_4524_);
v___x_4530_ = v_reuseFailAlloc_4533_;
goto v_reusejp_4529_;
}
v_reusejp_4529_:
{
lean_object* v___x_4531_; lean_object* v___x_4532_; 
v___x_4531_ = lean_st_ref_put(v___y_4499_, v___x_4530_);
v___x_4532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4532_, 0, v___x_4528_);
return v___x_4532_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0___boxed(lean_object* v___y_4539_, lean_object* v_isExporting_4540_, lean_object* v___x_4541_, lean_object* v___y_4542_, lean_object* v___x_4543_, lean_object* v_a_x3f_4544_, lean_object* v___y_4545_){
_start:
{
uint8_t v_isExporting_boxed_4546_; lean_object* v_res_4547_; 
v_isExporting_boxed_4546_ = lean_unbox(v_isExporting_4540_);
v_res_4547_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0(v___y_4539_, v_isExporting_boxed_4546_, v___x_4541_, v___y_4542_, v___x_4543_, v_a_x3f_4544_);
lean_dec(v_a_x3f_4544_);
lean_dec(v___y_4542_);
lean_dec(v___y_4539_);
return v_res_4547_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_4548_; lean_object* v___x_4549_; 
v___x_4548_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___redArg___closed__0);
v___x_4549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4549_, 0, v___x_4548_);
return v___x_4549_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_4550_; lean_object* v___x_4551_; 
v___x_4550_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0);
v___x_4551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4551_, 0, v___x_4550_);
lean_ctor_set(v___x_4551_, 1, v___x_4550_);
return v___x_4551_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_4552_; lean_object* v___x_4553_; 
v___x_4552_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0);
v___x_4553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4553_, 0, v___x_4552_);
lean_ctor_set(v___x_4553_, 1, v___x_4552_);
return v___x_4553_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_4554_; lean_object* v___x_4555_; lean_object* v___x_4556_; 
v___x_4554_ = lean_unsigned_to_nat(0u);
v___x_4555_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0);
v___x_4556_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4556_, 0, v___x_4555_);
lean_ctor_set(v___x_4556_, 1, v___x_4555_);
lean_ctor_set(v___x_4556_, 2, v___x_4554_);
return v___x_4556_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__4(void){
_start:
{
lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; lean_object* v___x_4563_; 
v___x_4557_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_letToHave_spec__2___closed__0);
v___x_4558_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__4, &l_Lean_Meta_Sym_letToHave___lam__5___closed__4_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__4);
v___x_4559_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__3);
v___x_4560_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__2);
v___x_4561_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__0);
v___x_4562_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__0, &l_Lean_Meta_Sym_letToHave___lam__5___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0);
v___x_4563_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_4563_, 0, v___x_4562_);
lean_ctor_set(v___x_4563_, 1, v___x_4561_);
lean_ctor_set(v___x_4563_, 2, v___x_4560_);
lean_ctor_set(v___x_4563_, 3, v___x_4561_);
lean_ctor_set(v___x_4563_, 4, v___x_4561_);
lean_ctor_set(v___x_4563_, 5, v___x_4561_);
lean_ctor_set(v___x_4563_, 6, v___x_4559_);
lean_ctor_set(v___x_4563_, 7, v___x_4558_);
lean_ctor_set(v___x_4563_, 8, v___x_4557_);
return v___x_4563_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg(lean_object* v_x_4564_, uint8_t v_isExporting_4565_, lean_object* v___y_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_){
_start:
{
lean_object* v___x_4573_; lean_object* v_env_4574_; lean_object* v___x_4575_; uint8_t v_isModule_4576_; 
v___x_4573_ = lean_st_ref_get(v___y_4571_);
v_env_4574_ = lean_ctor_get(v___x_4573_, 0);
lean_inc_ref(v_env_4574_);
lean_dec(v___x_4573_);
v___x_4575_ = l_Lean_Environment_header(v_env_4574_);
v_isModule_4576_ = lean_ctor_get_uint8(v___x_4575_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4575_);
if (v_isModule_4576_ == 0)
{
lean_object* v___x_4577_; 
lean_dec_ref(v_env_4574_);
lean_inc(v___y_4571_);
lean_inc_ref(v___y_4570_);
lean_inc(v___y_4569_);
lean_inc_ref(v___y_4568_);
lean_inc(v___y_4567_);
lean_inc_ref(v___y_4566_);
v___x_4577_ = lean_apply_7(v_x_4564_, v___y_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_, lean_box(0));
return v___x_4577_;
}
else
{
uint8_t v_isExporting_4578_; 
v_isExporting_4578_ = lean_ctor_get_uint8(v_env_4574_, sizeof(void*)*13);
lean_dec_ref(v_env_4574_);
if (v_isExporting_4565_ == 0)
{
if (v_isExporting_4578_ == 0)
{
lean_object* v___x_4645_; 
lean_inc(v___y_4571_);
lean_inc_ref(v___y_4570_);
lean_inc(v___y_4569_);
lean_inc_ref(v___y_4568_);
lean_inc(v___y_4567_);
lean_inc_ref(v___y_4566_);
v___x_4645_ = lean_apply_7(v_x_4564_, v___y_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_, lean_box(0));
return v___x_4645_;
}
else
{
goto v___jp_4579_;
}
}
else
{
if (v_isExporting_4578_ == 0)
{
goto v___jp_4579_;
}
else
{
lean_object* v___x_4646_; 
lean_inc(v___y_4571_);
lean_inc_ref(v___y_4570_);
lean_inc(v___y_4569_);
lean_inc_ref(v___y_4568_);
lean_inc(v___y_4567_);
lean_inc_ref(v___y_4566_);
v___x_4646_ = lean_apply_7(v_x_4564_, v___y_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_, lean_box(0));
return v___x_4646_;
}
}
v___jp_4579_:
{
lean_object* v___x_4580_; lean_object* v_env_4581_; lean_object* v_nextMacroScope_4582_; lean_object* v_ngen_4583_; lean_object* v_auxDeclNGen_4584_; lean_object* v_traceState_4585_; lean_object* v_recordedDeps_4586_; lean_object* v_messages_4587_; lean_object* v_infoState_4588_; lean_object* v_snapshotTasks_4589_; lean_object* v___x_4591_; uint8_t v_isShared_4592_; uint8_t v_isSharedCheck_4643_; 
v___x_4580_ = lean_st_ref_take(v___y_4571_);
v_env_4581_ = lean_ctor_get(v___x_4580_, 0);
v_nextMacroScope_4582_ = lean_ctor_get(v___x_4580_, 1);
v_ngen_4583_ = lean_ctor_get(v___x_4580_, 2);
v_auxDeclNGen_4584_ = lean_ctor_get(v___x_4580_, 3);
v_traceState_4585_ = lean_ctor_get(v___x_4580_, 4);
v_recordedDeps_4586_ = lean_ctor_get(v___x_4580_, 6);
v_messages_4587_ = lean_ctor_get(v___x_4580_, 7);
v_infoState_4588_ = lean_ctor_get(v___x_4580_, 8);
v_snapshotTasks_4589_ = lean_ctor_get(v___x_4580_, 9);
v_isSharedCheck_4643_ = !lean_is_exclusive(v___x_4580_);
if (v_isSharedCheck_4643_ == 0)
{
lean_object* v_unused_4644_; 
v_unused_4644_ = lean_ctor_get(v___x_4580_, 5);
lean_dec(v_unused_4644_);
v___x_4591_ = v___x_4580_;
v_isShared_4592_ = v_isSharedCheck_4643_;
goto v_resetjp_4590_;
}
else
{
lean_inc(v_snapshotTasks_4589_);
lean_inc(v_infoState_4588_);
lean_inc(v_messages_4587_);
lean_inc(v_recordedDeps_4586_);
lean_inc(v_traceState_4585_);
lean_inc(v_auxDeclNGen_4584_);
lean_inc(v_ngen_4583_);
lean_inc(v_nextMacroScope_4582_);
lean_inc(v_env_4581_);
lean_dec(v___x_4580_);
v___x_4591_ = lean_box(0);
v_isShared_4592_ = v_isSharedCheck_4643_;
goto v_resetjp_4590_;
}
v_resetjp_4590_:
{
lean_object* v___x_4593_; lean_object* v___x_4594_; lean_object* v___x_4596_; 
v___x_4593_ = l_Lean_Environment_setExporting(v_env_4581_, v_isExporting_4565_);
v___x_4594_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__1);
if (v_isShared_4592_ == 0)
{
lean_ctor_set(v___x_4591_, 5, v___x_4594_);
lean_ctor_set(v___x_4591_, 0, v___x_4593_);
v___x_4596_ = v___x_4591_;
goto v_reusejp_4595_;
}
else
{
lean_object* v_reuseFailAlloc_4642_; 
v_reuseFailAlloc_4642_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4642_, 0, v___x_4593_);
lean_ctor_set(v_reuseFailAlloc_4642_, 1, v_nextMacroScope_4582_);
lean_ctor_set(v_reuseFailAlloc_4642_, 2, v_ngen_4583_);
lean_ctor_set(v_reuseFailAlloc_4642_, 3, v_auxDeclNGen_4584_);
lean_ctor_set(v_reuseFailAlloc_4642_, 4, v_traceState_4585_);
lean_ctor_set(v_reuseFailAlloc_4642_, 5, v___x_4594_);
lean_ctor_set(v_reuseFailAlloc_4642_, 6, v_recordedDeps_4586_);
lean_ctor_set(v_reuseFailAlloc_4642_, 7, v_messages_4587_);
lean_ctor_set(v_reuseFailAlloc_4642_, 8, v_infoState_4588_);
lean_ctor_set(v_reuseFailAlloc_4642_, 9, v_snapshotTasks_4589_);
v___x_4596_ = v_reuseFailAlloc_4642_;
goto v_reusejp_4595_;
}
v_reusejp_4595_:
{
lean_object* v___x_4597_; lean_object* v___x_4598_; lean_object* v_mctx_4599_; lean_object* v_zetaDeltaFVarIds_4600_; lean_object* v_postponed_4601_; lean_object* v_diag_4602_; lean_object* v___x_4604_; uint8_t v_isShared_4605_; uint8_t v_isSharedCheck_4640_; 
v___x_4597_ = lean_st_ref_put(v___y_4571_, v___x_4596_);
v___x_4598_ = lean_st_ref_take(v___y_4569_);
v_mctx_4599_ = lean_ctor_get(v___x_4598_, 0);
v_zetaDeltaFVarIds_4600_ = lean_ctor_get(v___x_4598_, 2);
v_postponed_4601_ = lean_ctor_get(v___x_4598_, 3);
v_diag_4602_ = lean_ctor_get(v___x_4598_, 4);
v_isSharedCheck_4640_ = !lean_is_exclusive(v___x_4598_);
if (v_isSharedCheck_4640_ == 0)
{
lean_object* v_unused_4641_; 
v_unused_4641_ = lean_ctor_get(v___x_4598_, 1);
lean_dec(v_unused_4641_);
v___x_4604_ = v___x_4598_;
v_isShared_4605_ = v_isSharedCheck_4640_;
goto v_resetjp_4603_;
}
else
{
lean_inc(v_diag_4602_);
lean_inc(v_postponed_4601_);
lean_inc(v_zetaDeltaFVarIds_4600_);
lean_inc(v_mctx_4599_);
lean_dec(v___x_4598_);
v___x_4604_ = lean_box(0);
v_isShared_4605_ = v_isSharedCheck_4640_;
goto v_resetjp_4603_;
}
v_resetjp_4603_:
{
lean_object* v___x_4606_; lean_object* v___x_4608_; 
v___x_4606_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___closed__4);
if (v_isShared_4605_ == 0)
{
lean_ctor_set(v___x_4604_, 1, v___x_4606_);
v___x_4608_ = v___x_4604_;
goto v_reusejp_4607_;
}
else
{
lean_object* v_reuseFailAlloc_4639_; 
v_reuseFailAlloc_4639_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4639_, 0, v_mctx_4599_);
lean_ctor_set(v_reuseFailAlloc_4639_, 1, v___x_4606_);
lean_ctor_set(v_reuseFailAlloc_4639_, 2, v_zetaDeltaFVarIds_4600_);
lean_ctor_set(v_reuseFailAlloc_4639_, 3, v_postponed_4601_);
lean_ctor_set(v_reuseFailAlloc_4639_, 4, v_diag_4602_);
v___x_4608_ = v_reuseFailAlloc_4639_;
goto v_reusejp_4607_;
}
v_reusejp_4607_:
{
lean_object* v___x_4609_; lean_object* v_r_4610_; 
v___x_4609_ = lean_st_ref_put(v___y_4569_, v___x_4608_);
lean_inc(v___y_4571_);
lean_inc_ref(v___y_4570_);
lean_inc(v___y_4569_);
lean_inc_ref(v___y_4568_);
lean_inc(v___y_4567_);
lean_inc_ref(v___y_4566_);
v_r_4610_ = lean_apply_7(v_x_4564_, v___y_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_, lean_box(0));
if (lean_ptr_tag(v_r_4610_) == 0)
{
lean_object* v_a_4611_; lean_object* v___x_4613_; uint8_t v_isShared_4614_; uint8_t v_isSharedCheck_4627_; 
v_a_4611_ = lean_ctor_get(v_r_4610_, 0);
v_isSharedCheck_4627_ = !lean_is_exclusive(v_r_4610_);
if (v_isSharedCheck_4627_ == 0)
{
v___x_4613_ = v_r_4610_;
v_isShared_4614_ = v_isSharedCheck_4627_;
goto v_resetjp_4612_;
}
else
{
lean_inc(v_a_4611_);
lean_dec(v_r_4610_);
v___x_4613_ = lean_box(0);
v_isShared_4614_ = v_isSharedCheck_4627_;
goto v_resetjp_4612_;
}
v_resetjp_4612_:
{
lean_object* v___x_4616_; 
lean_inc(v_a_4611_);
if (v_isShared_4614_ == 0)
{
lean_ctor_set_tag(v___x_4613_, 1);
v___x_4616_ = v___x_4613_;
goto v_reusejp_4615_;
}
else
{
lean_object* v_reuseFailAlloc_4626_; 
v_reuseFailAlloc_4626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4626_, 0, v_a_4611_);
v___x_4616_ = v_reuseFailAlloc_4626_;
goto v_reusejp_4615_;
}
v_reusejp_4615_:
{
lean_object* v___x_4617_; lean_object* v___x_4619_; uint8_t v_isShared_4620_; uint8_t v_isSharedCheck_4624_; 
v___x_4617_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0(v___y_4571_, v_isExporting_4578_, v___x_4594_, v___y_4569_, v___x_4606_, v___x_4616_);
lean_dec_ref(v___x_4616_);
v_isSharedCheck_4624_ = !lean_is_exclusive(v___x_4617_);
if (v_isSharedCheck_4624_ == 0)
{
lean_object* v_unused_4625_; 
v_unused_4625_ = lean_ctor_get(v___x_4617_, 0);
lean_dec(v_unused_4625_);
v___x_4619_ = v___x_4617_;
v_isShared_4620_ = v_isSharedCheck_4624_;
goto v_resetjp_4618_;
}
else
{
lean_dec(v___x_4617_);
v___x_4619_ = lean_box(0);
v_isShared_4620_ = v_isSharedCheck_4624_;
goto v_resetjp_4618_;
}
v_resetjp_4618_:
{
lean_object* v___x_4622_; 
if (v_isShared_4620_ == 0)
{
lean_ctor_set(v___x_4619_, 0, v_a_4611_);
v___x_4622_ = v___x_4619_;
goto v_reusejp_4621_;
}
else
{
lean_object* v_reuseFailAlloc_4623_; 
v_reuseFailAlloc_4623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4623_, 0, v_a_4611_);
v___x_4622_ = v_reuseFailAlloc_4623_;
goto v_reusejp_4621_;
}
v_reusejp_4621_:
{
return v___x_4622_;
}
}
}
}
}
else
{
lean_object* v_a_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4632_; uint8_t v_isShared_4633_; uint8_t v_isSharedCheck_4637_; 
v_a_4628_ = lean_ctor_get(v_r_4610_, 0);
lean_inc(v_a_4628_);
lean_dec_ref_known(v_r_4610_, 1);
v___x_4629_ = lean_box(0);
v___x_4630_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___lam__0(v___y_4571_, v_isExporting_4578_, v___x_4594_, v___y_4569_, v___x_4606_, v___x_4629_);
v_isSharedCheck_4637_ = !lean_is_exclusive(v___x_4630_);
if (v_isSharedCheck_4637_ == 0)
{
lean_object* v_unused_4638_; 
v_unused_4638_ = lean_ctor_get(v___x_4630_, 0);
lean_dec(v_unused_4638_);
v___x_4632_ = v___x_4630_;
v_isShared_4633_ = v_isSharedCheck_4637_;
goto v_resetjp_4631_;
}
else
{
lean_dec(v___x_4630_);
v___x_4632_ = lean_box(0);
v_isShared_4633_ = v_isSharedCheck_4637_;
goto v_resetjp_4631_;
}
v_resetjp_4631_:
{
lean_object* v___x_4635_; 
if (v_isShared_4633_ == 0)
{
lean_ctor_set_tag(v___x_4632_, 1);
lean_ctor_set(v___x_4632_, 0, v_a_4628_);
v___x_4635_ = v___x_4632_;
goto v_reusejp_4634_;
}
else
{
lean_object* v_reuseFailAlloc_4636_; 
v_reuseFailAlloc_4636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4636_, 0, v_a_4628_);
v___x_4635_ = v_reuseFailAlloc_4636_;
goto v_reusejp_4634_;
}
v_reusejp_4634_:
{
return v___x_4635_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg___boxed(lean_object* v_x_4647_, lean_object* v_isExporting_4648_, lean_object* v___y_4649_, lean_object* v___y_4650_, lean_object* v___y_4651_, lean_object* v___y_4652_, lean_object* v___y_4653_, lean_object* v___y_4654_, lean_object* v___y_4655_){
_start:
{
uint8_t v_isExporting_boxed_4656_; lean_object* v_res_4657_; 
v_isExporting_boxed_4656_ = lean_unbox(v_isExporting_4648_);
v_res_4657_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg(v_x_4647_, v_isExporting_boxed_4656_, v___y_4649_, v___y_4650_, v___y_4651_, v___y_4652_, v___y_4653_, v___y_4654_);
lean_dec(v___y_4654_);
lean_dec_ref(v___y_4653_);
lean_dec(v___y_4652_);
lean_dec_ref(v___y_4651_);
lean_dec(v___y_4650_);
lean_dec_ref(v___y_4649_);
return v_res_4657_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg(lean_object* v_x_4658_, uint8_t v_when_4659_, lean_object* v___y_4660_, lean_object* v___y_4661_, lean_object* v___y_4662_, lean_object* v___y_4663_, lean_object* v___y_4664_, lean_object* v___y_4665_){
_start:
{
if (v_when_4659_ == 0)
{
lean_object* v___x_4667_; 
lean_inc(v___y_4665_);
lean_inc_ref(v___y_4664_);
lean_inc(v___y_4663_);
lean_inc_ref(v___y_4662_);
lean_inc(v___y_4661_);
lean_inc_ref(v___y_4660_);
v___x_4667_ = lean_apply_7(v_x_4658_, v___y_4660_, v___y_4661_, v___y_4662_, v___y_4663_, v___y_4664_, v___y_4665_, lean_box(0));
return v___x_4667_;
}
else
{
uint8_t v___x_4668_; lean_object* v___x_4669_; 
v___x_4668_ = 0;
v___x_4669_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg(v_x_4658_, v___x_4668_, v___y_4660_, v___y_4661_, v___y_4662_, v___y_4663_, v___y_4664_, v___y_4665_);
return v___x_4669_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg___boxed(lean_object* v_x_4670_, lean_object* v_when_4671_, lean_object* v___y_4672_, lean_object* v___y_4673_, lean_object* v___y_4674_, lean_object* v___y_4675_, lean_object* v___y_4676_, lean_object* v___y_4677_, lean_object* v___y_4678_){
_start:
{
uint8_t v_when_boxed_4679_; lean_object* v_res_4680_; 
v_when_boxed_4679_ = lean_unbox(v_when_4671_);
v_res_4680_ = l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg(v_x_4670_, v_when_boxed_4679_, v___y_4672_, v___y_4673_, v___y_4674_, v___y_4675_, v___y_4676_, v___y_4677_);
lean_dec(v___y_4677_);
lean_dec_ref(v___y_4676_);
lean_dec(v___y_4675_);
lean_dec_ref(v___y_4674_);
lean_dec(v___y_4673_);
lean_dec_ref(v___y_4672_);
return v_res_4680_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_letToHave___closed__2(void){
_start:
{
lean_object* v___x_4683_; lean_object* v___x_4684_; 
v___x_4683_ = ((lean_object*)(l_Lean_Meta_Sym_letToHave___closed__1));
v___x_4684_ = l_Lean_stringToMessageData(v___x_4683_);
return v___x_4684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave(lean_object* v_e_4685_, lean_object* v_a_4686_, lean_object* v_a_4687_, lean_object* v_a_4688_, lean_object* v_a_4689_, lean_object* v_a_4690_, lean_object* v_a_4691_){
_start:
{
lean_object* v___f_4693_; lean_object* v___f_4694_; lean_object* v___y_4696_; lean_object* v___y_4697_; lean_object* v___y_4698_; lean_object* v___y_4699_; lean_object* v___y_4700_; lean_object* v___y_4701_; uint8_t v___x_4710_; 
v___f_4693_ = ((lean_object*)(l_Lean_Meta_Sym_letToHave___closed__0));
lean_inc_ref(v_e_4685_);
v___f_4694_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_letToHave___lam__2___boxed), 9, 1);
lean_closure_set(v___f_4694_, 0, v_e_4685_);
v___x_4710_ = l_Lean_Expr_hasLooseBVars(v_e_4685_);
lean_dec_ref(v_e_4685_);
if (v___x_4710_ == 0)
{
v___y_4696_ = v_a_4686_;
v___y_4697_ = v_a_4687_;
v___y_4698_ = v_a_4688_;
v___y_4699_ = v_a_4689_;
v___y_4700_ = v_a_4690_;
v___y_4701_ = v_a_4691_;
goto v___jp_4695_;
}
else
{
lean_object* v___x_4711_; lean_object* v___x_4712_; lean_object* v_a_4713_; lean_object* v___x_4715_; uint8_t v_isShared_4716_; uint8_t v_isSharedCheck_4720_; 
lean_dec_ref(v___f_4694_);
v___x_4711_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___closed__2, &l_Lean_Meta_Sym_letToHave___closed__2_once, _init_l_Lean_Meta_Sym_letToHave___closed__2);
v___x_4712_ = l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg(v___x_4711_, v_a_4688_, v_a_4689_, v_a_4690_, v_a_4691_);
v_a_4713_ = lean_ctor_get(v___x_4712_, 0);
v_isSharedCheck_4720_ = !lean_is_exclusive(v___x_4712_);
if (v_isSharedCheck_4720_ == 0)
{
v___x_4715_ = v___x_4712_;
v_isShared_4716_ = v_isSharedCheck_4720_;
goto v_resetjp_4714_;
}
else
{
lean_inc(v_a_4713_);
lean_dec(v___x_4712_);
v___x_4715_ = lean_box(0);
v_isShared_4716_ = v_isSharedCheck_4720_;
goto v_resetjp_4714_;
}
v_resetjp_4714_:
{
lean_object* v___x_4718_; 
if (v_isShared_4716_ == 0)
{
v___x_4718_ = v___x_4715_;
goto v_reusejp_4717_;
}
else
{
lean_object* v_reuseFailAlloc_4719_; 
v_reuseFailAlloc_4719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4719_, 0, v_a_4713_);
v___x_4718_ = v_reuseFailAlloc_4719_;
goto v_reusejp_4717_;
}
v_reusejp_4717_:
{
return v___x_4718_;
}
}
}
v___jp_4695_:
{
uint8_t v___x_4702_; lean_object* v___x_4703_; lean_object* v___f_4704_; uint8_t v___x_4705_; lean_object* v___x_4706_; lean_object* v___x_4707_; uint8_t v___x_4708_; lean_object* v___x_4709_; 
v___x_4702_ = 0;
v___x_4703_ = lean_box(v___x_4702_);
v___f_4704_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_letToHave___lam__5___boxed), 10, 3);
lean_closure_set(v___f_4704_, 0, v___x_4703_);
lean_closure_set(v___f_4704_, 1, v___f_4693_);
lean_closure_set(v___f_4704_, 2, v___f_4694_);
v___x_4705_ = 0;
v___x_4706_ = lean_box(v___x_4705_);
v___x_4707_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_letToHave_spec__3___boxed), 10, 3);
lean_closure_set(v___x_4707_, 0, lean_box(0));
lean_closure_set(v___x_4707_, 1, v___f_4704_);
lean_closure_set(v___x_4707_, 2, v___x_4706_);
v___x_4708_ = 1;
v___x_4709_ = l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg(v___x_4707_, v___x_4708_, v___y_4696_, v___y_4697_, v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_);
return v___x_4709_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_letToHave___boxed(lean_object* v_e_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_, lean_object* v_a_4724_, lean_object* v_a_4725_, lean_object* v_a_4726_, lean_object* v_a_4727_, lean_object* v_a_4728_){
_start:
{
lean_object* v_res_4729_; 
v_res_4729_ = l_Lean_Meta_Sym_letToHave(v_e_4721_, v_a_4722_, v_a_4723_, v_a_4724_, v_a_4725_, v_a_4726_, v_a_4727_);
lean_dec(v_a_4727_);
lean_dec_ref(v_a_4726_);
lean_dec(v_a_4725_);
lean_dec_ref(v_a_4724_);
lean_dec(v_a_4723_);
lean_dec_ref(v_a_4722_);
return v_res_4729_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1_spec__1(lean_object* v_00_u03b2_4730_){
_start:
{
lean_object* v___x_4731_; 
v___x_4731_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__0, &l_Lean_Meta_Sym_letToHave___lam__5___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0);
return v___x_4731_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1___redArg(){
_start:
{
lean_object* v___x_4733_; 
v___x_4733_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__0, &l_Lean_Meta_Sym_letToHave___lam__5___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0);
return v___x_4733_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1___redArg___boxed(lean_object* v___dummy_4734_){
_start:
{
lean_object* v_res_4735_; 
v_res_4735_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1___redArg();
return v_res_4735_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Sym_letToHave_spec__1(lean_object* v_00_u03b2_4736_){
_start:
{
lean_object* v___x_4737_; 
v___x_4737_ = lean_obj_once(&l_Lean_Meta_Sym_letToHave___lam__5___closed__0, &l_Lean_Meta_Sym_letToHave___lam__5___closed__0_once, _init_l_Lean_Meta_Sym_letToHave___lam__5___closed__0);
return v___x_4737_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4(lean_object* v_00_u03b1_4738_, lean_object* v_x_4739_, uint8_t v_when_4740_, lean_object* v___y_4741_, lean_object* v___y_4742_, lean_object* v___y_4743_, lean_object* v___y_4744_, lean_object* v___y_4745_, lean_object* v___y_4746_){
_start:
{
lean_object* v___x_4748_; 
v___x_4748_ = l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___redArg(v_x_4739_, v_when_4740_, v___y_4741_, v___y_4742_, v___y_4743_, v___y_4744_, v___y_4745_, v___y_4746_);
return v___x_4748_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4___boxed(lean_object* v_00_u03b1_4749_, lean_object* v_x_4750_, lean_object* v_when_4751_, lean_object* v___y_4752_, lean_object* v___y_4753_, lean_object* v___y_4754_, lean_object* v___y_4755_, lean_object* v___y_4756_, lean_object* v___y_4757_, lean_object* v___y_4758_){
_start:
{
uint8_t v_when_boxed_4759_; lean_object* v_res_4760_; 
v_when_boxed_4759_ = lean_unbox(v_when_4751_);
v_res_4760_ = l_Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4(v_00_u03b1_4749_, v_x_4750_, v_when_boxed_4759_, v___y_4752_, v___y_4753_, v___y_4754_, v___y_4755_, v___y_4756_, v___y_4757_);
lean_dec(v___y_4757_);
lean_dec_ref(v___y_4756_);
lean_dec(v___y_4755_);
lean_dec_ref(v___y_4754_);
lean_dec(v___y_4753_);
lean_dec_ref(v___y_4752_);
return v_res_4760_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5(lean_object* v_00_u03b1_4761_, lean_object* v_msg_4762_, lean_object* v___y_4763_, lean_object* v___y_4764_, lean_object* v___y_4765_, lean_object* v___y_4766_, lean_object* v___y_4767_, lean_object* v___y_4768_){
_start:
{
lean_object* v___x_4770_; 
v___x_4770_ = l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___redArg(v_msg_4762_, v___y_4765_, v___y_4766_, v___y_4767_, v___y_4768_);
return v___x_4770_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5___boxed(lean_object* v_00_u03b1_4771_, lean_object* v_msg_4772_, lean_object* v___y_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_){
_start:
{
lean_object* v_res_4780_; 
v_res_4780_ = l_Lean_throwError___at___00Lean_Meta_Sym_letToHave_spec__5(v_00_u03b1_4771_, v_msg_4772_, v___y_4773_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_, v___y_4778_);
lean_dec(v___y_4778_);
lean_dec_ref(v___y_4777_);
lean_dec(v___y_4776_);
lean_dec_ref(v___y_4775_);
lean_dec(v___y_4774_);
lean_dec_ref(v___y_4773_);
return v_res_4780_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5(lean_object* v_00_u03b1_4781_, lean_object* v_x_4782_, uint8_t v_isExporting_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_, lean_object* v___y_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_){
_start:
{
lean_object* v___x_4791_; 
v___x_4791_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___redArg(v_x_4782_, v_isExporting_4783_, v___y_4784_, v___y_4785_, v___y_4786_, v___y_4787_, v___y_4788_, v___y_4789_);
return v___x_4791_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5___boxed(lean_object* v_00_u03b1_4792_, lean_object* v_x_4793_, lean_object* v_isExporting_4794_, lean_object* v___y_4795_, lean_object* v___y_4796_, lean_object* v___y_4797_, lean_object* v___y_4798_, lean_object* v___y_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_){
_start:
{
uint8_t v_isExporting_boxed_4802_; lean_object* v_res_4803_; 
v_isExporting_boxed_4802_ = lean_unbox(v_isExporting_4794_);
v_res_4803_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Sym_letToHave_spec__4_spec__5(v_00_u03b1_4792_, v_x_4793_, v_isExporting_boxed_4802_, v___y_4795_, v___y_4796_, v___y_4797_, v___y_4798_, v___y_4799_, v___y_4800_);
lean_dec(v___y_4800_);
lean_dec_ref(v___y_4799_);
lean_dec(v___y_4798_);
lean_dec_ref(v___y_4797_);
lean_dec(v___y_4796_);
lean_dec_ref(v___y_4795_);
return v_res_4803_;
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
