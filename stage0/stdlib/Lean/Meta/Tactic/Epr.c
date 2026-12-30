// Lean compiler output
// Module: Lean.Meta.Tactic.Epr
// Imports: public import Lean.Meta.Basic public import Std.Tactic.BVDecide.Syntax import Lean.Meta.Sym.Simp.NNF import Lean.Meta.Sym.Simp.Prenex import Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps import Lean.Meta.Tactic.BVDecide.Main import Lean.Meta.Tactic.Grind.Main public import Lean.Meta.Tactic.BVDecide.TacticContext import Lean.Meta.Sym.Apply import Lean.Meta.Sym.InferType import Lean.Meta.Sym.Intro import Lean.Meta.Sym.InstantiateMVarsS import Lean.Meta.Sym.SynthInstance import Init.Sym.Lemmas import Lean.Meta.Sym.Util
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
lean_object* l_Lean_Meta_Sym_Simp_pullForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_Meta_Sym_instantiateMVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_registerInstance___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Expr_collectFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Meta_Sym_preprocessMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_mkDefaultParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_GrindM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sym_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_minscope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_pullExists___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_nnf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_bvDecide(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21___boxed(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Nonempty"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 191, 110, 220, 210, 100, 152, 183)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 191, 110, 220, 210, 100, 152, 183)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__2_value),LEAN_SCALAR_PTR_LITERAL(113, 209, 180, 93, 84, 117, 67, 110)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_nnf___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__1_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed__const__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "left"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__2_value),LEAN_SCALAR_PTR_LITERAL(12, 252, 227, 83, 88, 185, 40, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "right"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__5_value),LEAN_SCALAR_PTR_LITERAL(18, 204, 165, 192, 253, 41, 237, 145)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_pullForall___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__0_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__6_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__7_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__8_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__9_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__10_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__11_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__6_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__7_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__13_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__8_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__9_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__10_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__11_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__14_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__12_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__15_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_fvarId_x21___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__16_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0_value)} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__17_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3_spec__4(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.Data.DTreeMap.Internal.Queries"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Std.DTreeMap.Internal.Impl.Const.get!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Key is not present in map"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(lean_object*, lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "sk"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__4_value),LEAN_SCALAR_PTR_LITERAL(50, 39, 162, 236, 16, 180, 71, 105)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__5_value;
static const lean_array_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__2_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "congrFun'"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__5_value),LEAN_SCALAR_PTR_LITERAL(219, 239, 156, 219, 118, 185, 235, 192)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__8_value),LEAN_SCALAR_PTR_LITERAL(56, 82, 209, 127, 228, 246, 91, 162)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "pi_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 59, 165, 47, 128, 36, 68, 242)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Exists"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 29, 48, 135, 199, 176, 149, 70)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "epsilon"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Classical"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__6_value),LEAN_SCALAR_PTR_LITERAL(40, 236, 220, 79, 38, 141, 161, 150)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__7_value),LEAN_SCALAR_PTR_LITERAL(134, 194, 5, 235, 120, 71, 56, 25)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "exists_eq_epsilon"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sym"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__9_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__10_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__11_value),LEAN_SCALAR_PTR_LITERAL(8, 86, 173, 179, 107, 183, 217, 93)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__13_value),LEAN_SCALAR_PTR_LITERAL(157, 40, 198, 234, 16, 168, 79, 243)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__14_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Failed to skolemize at "};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__16_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__18_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19;
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = " is not `Nonempty`"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__20_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_minscope___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__0_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_pullExists___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__2_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mp"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(183, 66, 254, 161, 210, 133, 94, 78)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Tactic_epr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*19 + 40, .m_other = 19, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(9) << 1) | 1)),((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(100000) << 1) | 1)),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(10000) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(16) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1048576) << 1) | 1)),((lean_object*)(((size_t)(10) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 1, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 1, 1, 0, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 1, 1, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Tactic_epr___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_epr___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(lean_object* v_fvarId_1_, lean_object* v___y_2_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = l_Lean_Expr_fvar___override(v_fvarId_1_);
v___x_5_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_4_, v___y_2_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg___boxed(lean_object* v_fvarId_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_6_, v___y_7_);
lean_dec(v___y_7_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1(lean_object* v_fvarId_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_10_, v___y_12_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___boxed(lean_object* v_fvarId_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
lean_object* v_res_27_; 
v_res_27_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1(v_fvarId_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(lean_object* v_declName_28_, lean_object* v_us_29_, lean_object* v___y_30_){
_start:
{
lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_32_ = l_Lean_Expr_const___override(v_declName_28_, v_us_29_);
v___x_33_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_32_, v___y_30_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg___boxed(lean_object* v_declName_34_, lean_object* v_us_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v_declName_34_, v_us_35_, v___y_36_);
lean_dec(v___y_36_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2(lean_object* v_declName_39_, lean_object* v_us_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v_declName_39_, v_us_40_, v___y_42_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___boxed(lean_object* v_declName_49_, lean_object* v_us_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2(v_declName_49_, v_us_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_);
lean_dec(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(lean_object* v_f_59_, lean_object* v_a_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
lean_object* v___y_69_; lean_object* v___x_72_; uint8_t v_debug_73_; 
v___x_72_ = lean_st_ref_get(v___y_62_);
v_debug_73_ = lean_ctor_get_uint8(v___x_72_, sizeof(void*)*13);
lean_dec(v___x_72_);
if (v_debug_73_ == 0)
{
v___y_69_ = v___y_62_;
goto v___jp_68_;
}
else
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_59_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
if (lean_ptr_tag(v___x_74_) == 0)
{
lean_object* v___x_75_; 
lean_dec_ref_known(v___x_74_, 1);
v___x_75_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
if (lean_ptr_tag(v___x_75_) == 0)
{
lean_dec_ref_known(v___x_75_, 1);
v___y_69_ = v___y_62_;
goto v___jp_68_;
}
else
{
lean_object* v_a_76_; lean_object* v___x_78_; uint8_t v_isShared_79_; uint8_t v_isSharedCheck_83_; 
lean_dec_ref(v_a_60_);
lean_dec_ref(v_f_59_);
v_a_76_ = lean_ctor_get(v___x_75_, 0);
v_isSharedCheck_83_ = !lean_is_exclusive(v___x_75_);
if (v_isSharedCheck_83_ == 0)
{
v___x_78_ = v___x_75_;
v_isShared_79_ = v_isSharedCheck_83_;
goto v_resetjp_77_;
}
else
{
lean_inc(v_a_76_);
lean_dec(v___x_75_);
v___x_78_ = lean_box(0);
v_isShared_79_ = v_isSharedCheck_83_;
goto v_resetjp_77_;
}
v_resetjp_77_:
{
lean_object* v___x_81_; 
if (v_isShared_79_ == 0)
{
v___x_81_ = v___x_78_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v_a_76_);
v___x_81_ = v_reuseFailAlloc_82_;
goto v_reusejp_80_;
}
v_reusejp_80_:
{
return v___x_81_;
}
}
}
}
else
{
lean_object* v_a_84_; lean_object* v___x_86_; uint8_t v_isShared_87_; uint8_t v_isSharedCheck_91_; 
lean_dec_ref(v_a_60_);
lean_dec_ref(v_f_59_);
v_a_84_ = lean_ctor_get(v___x_74_, 0);
v_isSharedCheck_91_ = !lean_is_exclusive(v___x_74_);
if (v_isSharedCheck_91_ == 0)
{
v___x_86_ = v___x_74_;
v_isShared_87_ = v_isSharedCheck_91_;
goto v_resetjp_85_;
}
else
{
lean_inc(v_a_84_);
lean_dec(v___x_74_);
v___x_86_ = lean_box(0);
v_isShared_87_ = v_isSharedCheck_91_;
goto v_resetjp_85_;
}
v_resetjp_85_:
{
lean_object* v___x_89_; 
if (v_isShared_87_ == 0)
{
v___x_89_ = v___x_86_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_90_; 
v_reuseFailAlloc_90_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_90_, 0, v_a_84_);
v___x_89_ = v_reuseFailAlloc_90_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
return v___x_89_;
}
}
}
}
v___jp_68_:
{
lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_70_ = l_Lean_Expr_app___override(v_f_59_, v_a_60_);
v___x_71_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_70_, v___y_69_);
return v___x_71_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3___boxed(lean_object* v_f_92_, lean_object* v_a_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_){
_start:
{
lean_object* v_res_101_; 
v_res_101_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_f_92_, v_a_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_);
lean_dec(v___y_99_);
lean_dec_ref(v___y_98_);
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0(lean_object* v_x_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
lean_object* v___x_110_; 
lean_inc(v___y_104_);
lean_inc_ref(v___y_103_);
v___x_110_ = lean_apply_7(v_x_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, lean_box(0));
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0___boxed(lean_object* v_x_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0(v_x_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_, v___y_117_);
lean_dec(v___y_113_);
lean_dec_ref(v___y_112_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(lean_object* v_mvarId_120_, lean_object* v_x_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
lean_object* v___f_129_; lean_object* v___x_130_; 
lean_inc(v___y_123_);
lean_inc_ref(v___y_122_);
v___f_129_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_129_, 0, v_x_121_);
lean_closure_set(v___f_129_, 1, v___y_122_);
lean_closure_set(v___f_129_, 2, v___y_123_);
v___x_130_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_120_, v___f_129_, v___y_124_, v___y_125_, v___y_126_, v___y_127_);
if (lean_ptr_tag(v___x_130_) == 0)
{
return v___x_130_;
}
else
{
lean_object* v_a_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_138_; 
v_a_131_ = lean_ctor_get(v___x_130_, 0);
v_isSharedCheck_138_ = !lean_is_exclusive(v___x_130_);
if (v_isSharedCheck_138_ == 0)
{
v___x_133_ = v___x_130_;
v_isShared_134_ = v_isSharedCheck_138_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_a_131_);
lean_dec(v___x_130_);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___boxed(lean_object* v_mvarId_139_, lean_object* v_x_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
lean_object* v_res_148_; 
v_res_148_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_mvarId_139_, v_x_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
lean_dec(v___y_146_);
lean_dec_ref(v___y_145_);
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8(lean_object* v_00_u03b1_149_, lean_object* v_mvarId_150_, lean_object* v_x_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_mvarId_150_, v_x_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_, v___y_157_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___boxed(lean_object* v_00_u03b1_160_, lean_object* v_mvarId_161_, lean_object* v_x_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_){
_start:
{
lean_object* v_res_170_; 
v_res_170_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8(v_00_u03b1_160_, v_mvarId_161_, v_x_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
lean_dec(v___y_168_);
lean_dec_ref(v___y_167_);
lean_dec(v___y_166_);
lean_dec_ref(v___y_165_);
lean_dec(v___y_164_);
lean_dec_ref(v___y_163_);
return v_res_170_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(lean_object* v_a_171_, lean_object* v_x_172_){
_start:
{
if (!lean_is_scalar(v_x_172_))
{
lean_object* v_key_174_; lean_object* v_tail_175_; uint8_t v___x_176_; 
v_key_174_ = lean_ctor_get(v_x_172_, 0);
v_tail_175_ = lean_ctor_get(v_x_172_, 2);
v___x_176_ = l_Lean_instBEqFVarId_beq(v_key_174_, v_a_171_);
if (v___x_176_ == 0)
{
v_x_172_ = v_tail_175_;
goto _start;
}
else
{
return v___x_176_;
}
}
else
{
uint8_t v___x_173_; 
v___x_173_ = 0;
return v___x_173_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg___boxed(lean_object* v_a_178_, lean_object* v_x_179_){
_start:
{
uint8_t v_res_180_; lean_object* v_r_181_; 
v_res_180_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_178_, v_x_179_);
lean_dec(v_x_179_);
lean_dec(v_a_178_);
v_r_181_ = lean_box(v_res_180_);
return v_r_181_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(lean_object* v_m_182_, lean_object* v_a_183_){
_start:
{
lean_object* v_buckets_184_; lean_object* v___x_185_; uint64_t v___x_186_; uint64_t v___x_187_; uint64_t v___x_188_; uint64_t v_fold_189_; uint64_t v___x_190_; uint64_t v___x_191_; uint64_t v___x_192_; size_t v___x_193_; size_t v___x_194_; size_t v___x_195_; size_t v___x_196_; size_t v___x_197_; lean_object* v___x_198_; uint8_t v___x_199_; 
v_buckets_184_ = lean_ctor_get(v_m_182_, 1);
v___x_185_ = lean_array_get_size(v_buckets_184_);
v___x_186_ = l_Lean_instHashableFVarId_hash(v_a_183_);
v___x_187_ = 32ULL;
v___x_188_ = lean_uint64_shift_right(v___x_186_, v___x_187_);
v_fold_189_ = lean_uint64_xor(v___x_186_, v___x_188_);
v___x_190_ = 16ULL;
v___x_191_ = lean_uint64_shift_right(v_fold_189_, v___x_190_);
v___x_192_ = lean_uint64_xor(v_fold_189_, v___x_191_);
v___x_193_ = lean_uint64_to_usize(v___x_192_);
v___x_194_ = lean_usize_of_nat(v___x_185_);
v___x_195_ = ((size_t)1ULL);
v___x_196_ = lean_usize_sub(v___x_194_, v___x_195_);
v___x_197_ = lean_usize_land(v___x_193_, v___x_196_);
v___x_198_ = lean_array_uget_borrowed(v_buckets_184_, v___x_197_);
v___x_199_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_183_, v___x_198_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg___boxed(lean_object* v_m_200_, lean_object* v_a_201_){
_start:
{
uint8_t v_res_202_; lean_object* v_r_203_; 
v_res_202_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_m_200_, v_a_201_);
lean_dec(v_a_201_);
lean_dec_ref(v_m_200_);
v_r_203_ = lean_box(v_res_202_);
return v_r_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(lean_object* v_f_204_, lean_object* v_a_u2081_205_, lean_object* v_a_u2082_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_f_204_, v_a_u2081_205_, v___y_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_);
if (lean_ptr_tag(v___x_214_) == 0)
{
lean_object* v_a_215_; lean_object* v___x_216_; 
v_a_215_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_a_215_);
lean_dec_ref_known(v___x_214_, 1);
v___x_216_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_215_, v_a_u2082_206_, v___y_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_);
return v___x_216_;
}
else
{
lean_dec_ref(v_a_u2082_206_);
return v___x_214_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4___boxed(lean_object* v_f_217_, lean_object* v_a_u2081_218_, lean_object* v_a_u2082_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v_f_217_, v_a_u2081_218_, v_a_u2082_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_);
lean_dec(v___y_225_);
lean_dec_ref(v___y_224_);
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(lean_object* v_a_228_, lean_object* v_x_229_){
_start:
{
if (!lean_is_scalar(v_x_229_))
{
lean_object* v_key_230_; lean_object* v_value_231_; lean_object* v_tail_232_; lean_object* v___x_234_; uint8_t v_isShared_235_; uint8_t v_isSharedCheck_241_; 
v_key_230_ = lean_ctor_get(v_x_229_, 0);
v_value_231_ = lean_ctor_get(v_x_229_, 1);
v_tail_232_ = lean_ctor_get(v_x_229_, 2);
v_isSharedCheck_241_ = !lean_is_exclusive(v_x_229_);
if (v_isSharedCheck_241_ == 0)
{
v___x_234_ = v_x_229_;
v_isShared_235_ = v_isSharedCheck_241_;
goto v_resetjp_233_;
}
else
{
lean_inc(v_tail_232_);
lean_inc(v_value_231_);
lean_inc(v_key_230_);
lean_dec(v_x_229_);
v___x_234_ = lean_box(0);
v_isShared_235_ = v_isSharedCheck_241_;
goto v_resetjp_233_;
}
v_resetjp_233_:
{
uint8_t v___x_236_; 
v___x_236_ = l_Lean_instBEqFVarId_beq(v_key_230_, v_a_228_);
if (v___x_236_ == 0)
{
lean_object* v___x_237_; lean_object* v___x_239_; 
v___x_237_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(v_a_228_, v_tail_232_);
if (v_isShared_235_ == 0)
{
lean_ctor_set(v___x_234_, 2, v___x_237_);
v___x_239_ = v___x_234_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v_key_230_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v_value_231_);
lean_ctor_set(v_reuseFailAlloc_240_, 2, v___x_237_);
v___x_239_ = v_reuseFailAlloc_240_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
return v___x_239_;
}
}
else
{
lean_del_object(v___x_234_);
lean_dec(v_value_231_);
lean_dec(v_key_230_);
return v_tail_232_;
}
}
}
else
{
return v_x_229_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg___boxed(lean_object* v_a_242_, lean_object* v_x_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(v_a_242_, v_x_243_);
lean_dec(v_a_242_);
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(lean_object* v_m_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_size_247_; lean_object* v_buckets_248_; lean_object* v___x_249_; uint64_t v___x_250_; uint64_t v___x_251_; uint64_t v___x_252_; uint64_t v_fold_253_; uint64_t v___x_254_; uint64_t v___x_255_; uint64_t v___x_256_; size_t v___x_257_; size_t v___x_258_; size_t v___x_259_; size_t v___x_260_; size_t v___x_261_; lean_object* v_bkt_262_; uint8_t v___x_263_; 
v_size_247_ = lean_ctor_get(v_m_245_, 0);
v_buckets_248_ = lean_ctor_get(v_m_245_, 1);
v___x_249_ = lean_array_get_size(v_buckets_248_);
v___x_250_ = l_Lean_instHashableFVarId_hash(v_a_246_);
v___x_251_ = 32ULL;
v___x_252_ = lean_uint64_shift_right(v___x_250_, v___x_251_);
v_fold_253_ = lean_uint64_xor(v___x_250_, v___x_252_);
v___x_254_ = 16ULL;
v___x_255_ = lean_uint64_shift_right(v_fold_253_, v___x_254_);
v___x_256_ = lean_uint64_xor(v_fold_253_, v___x_255_);
v___x_257_ = lean_uint64_to_usize(v___x_256_);
v___x_258_ = lean_usize_of_nat(v___x_249_);
v___x_259_ = ((size_t)1ULL);
v___x_260_ = lean_usize_sub(v___x_258_, v___x_259_);
v___x_261_ = lean_usize_land(v___x_257_, v___x_260_);
v_bkt_262_ = lean_array_uget_borrowed(v_buckets_248_, v___x_261_);
v___x_263_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_246_, v_bkt_262_);
if (v___x_263_ == 0)
{
return v_m_245_;
}
else
{
lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_276_; 
lean_inc(v_bkt_262_);
lean_inc_ref(v_buckets_248_);
lean_inc(v_size_247_);
v_isSharedCheck_276_ = !lean_is_exclusive(v_m_245_);
if (v_isSharedCheck_276_ == 0)
{
lean_object* v_unused_277_; lean_object* v_unused_278_; 
v_unused_277_ = lean_ctor_get(v_m_245_, 1);
lean_dec(v_unused_277_);
v_unused_278_ = lean_ctor_get(v_m_245_, 0);
lean_dec(v_unused_278_);
v___x_265_ = v_m_245_;
v_isShared_266_ = v_isSharedCheck_276_;
goto v_resetjp_264_;
}
else
{
lean_dec(v_m_245_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_276_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
lean_object* v___x_267_; lean_object* v_buckets_x27_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_274_; 
v___x_267_ = lean_box(0);
v_buckets_x27_268_ = lean_array_uset(v_buckets_248_, v___x_261_, v___x_267_);
v___x_269_ = lean_unsigned_to_nat(1u);
v___x_270_ = lean_nat_sub(v_size_247_, v___x_269_);
lean_dec(v_size_247_);
v___x_271_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(v_a_246_, v_bkt_262_);
v___x_272_ = lean_array_uset(v_buckets_x27_268_, v___x_261_, v___x_271_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 1, v___x_272_);
lean_ctor_set(v___x_265_, 0, v___x_270_);
v___x_274_ = v___x_265_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_275_; 
v_reuseFailAlloc_275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_275_, 0, v___x_270_);
lean_ctor_set(v_reuseFailAlloc_275_, 1, v___x_272_);
v___x_274_ = v_reuseFailAlloc_275_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
return v___x_274_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg___boxed(lean_object* v_m_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_m_279_, v_a_280_);
lean_dec(v_a_280_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12___redArg(lean_object* v_x_282_, lean_object* v_x_283_){
_start:
{
if (!lean_is_scalar(v_x_283_))
{
lean_object* v_key_284_; lean_object* v_value_285_; lean_object* v_tail_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_309_; 
v_key_284_ = lean_ctor_get(v_x_283_, 0);
v_value_285_ = lean_ctor_get(v_x_283_, 1);
v_tail_286_ = lean_ctor_get(v_x_283_, 2);
v_isSharedCheck_309_ = !lean_is_exclusive(v_x_283_);
if (v_isSharedCheck_309_ == 0)
{
v___x_288_ = v_x_283_;
v_isShared_289_ = v_isSharedCheck_309_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_tail_286_);
lean_inc(v_value_285_);
lean_inc(v_key_284_);
lean_dec(v_x_283_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_309_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_290_; uint64_t v___x_291_; uint64_t v___x_292_; uint64_t v___x_293_; uint64_t v_fold_294_; uint64_t v___x_295_; uint64_t v___x_296_; uint64_t v___x_297_; size_t v___x_298_; size_t v___x_299_; size_t v___x_300_; size_t v___x_301_; size_t v___x_302_; lean_object* v___x_303_; lean_object* v___x_305_; 
v___x_290_ = lean_array_get_size(v_x_282_);
v___x_291_ = l_Lean_instHashableFVarId_hash(v_key_284_);
v___x_292_ = 32ULL;
v___x_293_ = lean_uint64_shift_right(v___x_291_, v___x_292_);
v_fold_294_ = lean_uint64_xor(v___x_291_, v___x_293_);
v___x_295_ = 16ULL;
v___x_296_ = lean_uint64_shift_right(v_fold_294_, v___x_295_);
v___x_297_ = lean_uint64_xor(v_fold_294_, v___x_296_);
v___x_298_ = lean_uint64_to_usize(v___x_297_);
v___x_299_ = lean_usize_of_nat(v___x_290_);
v___x_300_ = ((size_t)1ULL);
v___x_301_ = lean_usize_sub(v___x_299_, v___x_300_);
v___x_302_ = lean_usize_land(v___x_298_, v___x_301_);
v___x_303_ = lean_array_uget_borrowed(v_x_282_, v___x_302_);
lean_inc(v___x_303_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 2, v___x_303_);
v___x_305_ = v___x_288_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v_key_284_);
lean_ctor_set(v_reuseFailAlloc_308_, 1, v_value_285_);
lean_ctor_set(v_reuseFailAlloc_308_, 2, v___x_303_);
v___x_305_ = v_reuseFailAlloc_308_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
lean_object* v___x_306_; 
v___x_306_ = lean_array_uset(v_x_282_, v___x_302_, v___x_305_);
v_x_282_ = v___x_306_;
v_x_283_ = v_tail_286_;
goto _start;
}
}
}
else
{
return v_x_282_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10___redArg(lean_object* v_i_310_, lean_object* v_source_311_, lean_object* v_target_312_){
_start:
{
lean_object* v___x_313_; uint8_t v___x_314_; 
v___x_313_ = lean_array_get_size(v_source_311_);
v___x_314_ = lean_nat_dec_lt(v_i_310_, v___x_313_);
if (v___x_314_ == 0)
{
lean_dec_ref(v_source_311_);
lean_dec(v_i_310_);
return v_target_312_;
}
else
{
lean_object* v_xs_315_; lean_object* v_es_316_; lean_object* v___x_317_; lean_object* v_source_318_; lean_object* v_target_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v_xs_315_ = lean_ensure_exclusive_array(v_source_311_);
v_es_316_ = lean_array_fget_borrowed(v_xs_315_, v_i_310_);
v___x_317_ = lean_box(0);
v_source_318_ = lean_array_fset_exclusive_no_dec(v_xs_315_, v_i_310_, v___x_317_);
v_target_319_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12___redArg(v_target_312_, v_es_316_);
v___x_320_ = lean_unsigned_to_nat(1u);
v___x_321_ = lean_nat_add(v_i_310_, v___x_320_);
lean_dec(v_i_310_);
v_i_310_ = v___x_321_;
v_source_311_ = v_source_318_;
v_target_312_ = v_target_319_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8___redArg(lean_object* v_data_323_){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v_nbuckets_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_324_ = lean_array_get_size(v_data_323_);
v___x_325_ = lean_unsigned_to_nat(2u);
v_nbuckets_326_ = lean_nat_mul(v___x_324_, v___x_325_);
v___x_327_ = lean_unsigned_to_nat(0u);
v___x_328_ = lean_box(0);
v___x_329_ = lean_mk_array(v_nbuckets_326_, v___x_328_);
v___x_330_ = lean_array_propagate_mark(v_data_323_, v___x_329_);
v___x_331_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10___redArg(v___x_327_, v_data_323_, v___x_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(lean_object* v_m_332_, lean_object* v_a_333_, lean_object* v_b_334_){
_start:
{
lean_object* v_size_335_; lean_object* v_buckets_336_; lean_object* v___x_337_; uint64_t v___x_338_; uint64_t v___x_339_; uint64_t v___x_340_; uint64_t v_fold_341_; uint64_t v___x_342_; uint64_t v___x_343_; uint64_t v___x_344_; size_t v___x_345_; size_t v___x_346_; size_t v___x_347_; size_t v___x_348_; size_t v___x_349_; lean_object* v_bkt_350_; uint8_t v___x_351_; 
v_size_335_ = lean_ctor_get(v_m_332_, 0);
v_buckets_336_ = lean_ctor_get(v_m_332_, 1);
v___x_337_ = lean_array_get_size(v_buckets_336_);
v___x_338_ = l_Lean_instHashableFVarId_hash(v_a_333_);
v___x_339_ = 32ULL;
v___x_340_ = lean_uint64_shift_right(v___x_338_, v___x_339_);
v_fold_341_ = lean_uint64_xor(v___x_338_, v___x_340_);
v___x_342_ = 16ULL;
v___x_343_ = lean_uint64_shift_right(v_fold_341_, v___x_342_);
v___x_344_ = lean_uint64_xor(v_fold_341_, v___x_343_);
v___x_345_ = lean_uint64_to_usize(v___x_344_);
v___x_346_ = lean_usize_of_nat(v___x_337_);
v___x_347_ = ((size_t)1ULL);
v___x_348_ = lean_usize_sub(v___x_346_, v___x_347_);
v___x_349_ = lean_usize_land(v___x_345_, v___x_348_);
v_bkt_350_ = lean_array_uget_borrowed(v_buckets_336_, v___x_349_);
v___x_351_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_333_, v_bkt_350_);
if (v___x_351_ == 0)
{
lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_372_; 
lean_inc_ref(v_buckets_336_);
lean_inc(v_size_335_);
v_isSharedCheck_372_ = !lean_is_exclusive(v_m_332_);
if (v_isSharedCheck_372_ == 0)
{
lean_object* v_unused_373_; lean_object* v_unused_374_; 
v_unused_373_ = lean_ctor_get(v_m_332_, 1);
lean_dec(v_unused_373_);
v_unused_374_ = lean_ctor_get(v_m_332_, 0);
lean_dec(v_unused_374_);
v___x_353_ = v_m_332_;
v_isShared_354_ = v_isSharedCheck_372_;
goto v_resetjp_352_;
}
else
{
lean_dec(v_m_332_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_372_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v_size_x27_356_; lean_object* v___x_357_; lean_object* v_buckets_x27_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; uint8_t v___x_364_; 
v___x_355_ = lean_unsigned_to_nat(1u);
v_size_x27_356_ = lean_nat_add(v_size_335_, v___x_355_);
lean_dec(v_size_335_);
lean_inc(v_bkt_350_);
v___x_357_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_357_, 0, v_a_333_);
lean_ctor_set(v___x_357_, 1, v_b_334_);
lean_ctor_set(v___x_357_, 2, v_bkt_350_);
v_buckets_x27_358_ = lean_array_uset(v_buckets_336_, v___x_349_, v___x_357_);
v___x_359_ = lean_unsigned_to_nat(4u);
v___x_360_ = lean_nat_mul(v_size_x27_356_, v___x_359_);
v___x_361_ = lean_unsigned_to_nat(3u);
v___x_362_ = lean_nat_div(v___x_360_, v___x_361_);
lean_dec(v___x_360_);
v___x_363_ = lean_array_get_size(v_buckets_x27_358_);
v___x_364_ = lean_nat_dec_le(v___x_362_, v___x_363_);
lean_dec(v___x_362_);
if (v___x_364_ == 0)
{
lean_object* v_val_365_; lean_object* v___x_367_; 
v_val_365_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8___redArg(v_buckets_x27_358_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 1, v_val_365_);
lean_ctor_set(v___x_353_, 0, v_size_x27_356_);
v___x_367_ = v___x_353_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v_size_x27_356_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v_val_365_);
v___x_367_ = v_reuseFailAlloc_368_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
return v___x_367_;
}
}
else
{
lean_object* v___x_370_; 
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 1, v_buckets_x27_358_);
lean_ctor_set(v___x_353_, 0, v_size_x27_356_);
v___x_370_ = v___x_353_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v_size_x27_356_);
lean_ctor_set(v_reuseFailAlloc_371_, 1, v_buckets_x27_358_);
v___x_370_ = v_reuseFailAlloc_371_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
return v___x_370_;
}
}
}
}
else
{
lean_dec(v_b_334_);
lean_dec(v_a_333_);
return v_m_332_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16(lean_object* v_as_382_, size_t v_sz_383_, size_t v_i_384_, lean_object* v_b_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_){
_start:
{
uint8_t v___x_393_; 
v___x_393_ = lean_usize_dec_lt(v_i_384_, v_sz_383_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; 
v___x_394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_394_, 0, v_b_385_);
return v___x_394_;
}
else
{
lean_object* v_snd_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_565_; 
v_snd_395_ = lean_ctor_get(v_b_385_, 1);
v_isSharedCheck_565_ = !lean_is_exclusive(v_b_385_);
if (v_isSharedCheck_565_ == 0)
{
lean_object* v_unused_566_; 
v_unused_566_ = lean_ctor_get(v_b_385_, 0);
lean_dec(v_unused_566_);
v___x_397_ = v_b_385_;
v_isShared_398_ = v_isSharedCheck_565_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_snd_395_);
lean_dec(v_b_385_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_565_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___x_399_; lean_object* v_a_401_; lean_object* v_a_408_; 
v___x_399_ = lean_box(0);
v_a_408_ = lean_array_uget_borrowed(v_as_382_, v_i_384_);
if (!lean_is_scalar(v_a_408_))
{
lean_object* v_val_409_; uint8_t v___x_410_; 
v_val_409_ = lean_ctor_get(v_a_408_, 0);
v___x_410_ = l_Lean_LocalDecl_isImplementationDetail(v_val_409_);
if (v___x_410_ == 0)
{
uint8_t v___x_411_; 
v___x_411_ = l_Lean_LocalDecl_isLet(v_val_409_, v___x_410_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_412_ = l_Lean_LocalDecl_type(v_val_409_);
v___x_413_ = l_Lean_Meta_Sym_instantiateMVarsS(v___x_412_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_413_) == 0)
{
lean_object* v_a_414_; lean_object* v___y_416_; lean_object* v___y_417_; lean_object* v___y_418_; lean_object* v___y_419_; lean_object* v___y_420_; lean_object* v___y_421_; 
v_a_414_ = lean_ctor_get(v___x_413_, 0);
lean_inc(v_a_414_);
lean_dec_ref_known(v___x_413_, 1);
if (lean_obj_tag(v_a_414_) == 3)
{
lean_object* v_u_509_; 
v_u_509_ = lean_ctor_get(v_a_414_, 0);
if (lean_obj_tag(v_u_509_) == 1)
{
lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
lean_inc_ref(v_u_509_);
lean_dec_ref_known(v_a_414_, 1);
v___x_510_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_511_ = lean_box(0);
v___x_512_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_512_, 0, v_u_509_);
lean_ctor_set(v___x_512_, 1, v___x_511_);
v___x_513_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_510_, v___x_512_, v___y_387_);
if (lean_ptr_tag(v___x_513_) == 0)
{
lean_object* v_a_514_; lean_object* v___x_515_; lean_object* v___x_516_; 
v_a_514_ = lean_ctor_get(v___x_513_, 0);
lean_inc(v_a_514_);
lean_dec_ref_known(v___x_513_, 1);
lean_inc(v_val_409_);
v___x_515_ = l_Lean_LocalDecl_toExpr(v_val_409_);
v___x_516_ = l_Lean_Meta_Sym_shareCommonInc(v___x_515_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_516_) == 0)
{
lean_object* v_a_517_; lean_object* v___x_518_; 
v_a_517_ = lean_ctor_get(v___x_516_, 0);
lean_inc(v_a_517_);
lean_dec_ref_known(v___x_516_, 1);
v___x_518_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_514_, v_a_517_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_518_) == 0)
{
lean_object* v_a_519_; lean_object* v___x_520_; 
v_a_519_ = lean_ctor_get(v___x_518_, 0);
lean_inc(v_a_519_);
lean_dec_ref_known(v___x_518_, 1);
v___x_520_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_519_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_520_) == 0)
{
lean_object* v_a_521_; 
v_a_521_ = lean_ctor_get(v___x_520_, 0);
lean_inc(v_a_521_);
lean_dec_ref_known(v___x_520_, 1);
if (!lean_is_scalar(v_a_521_))
{
lean_dec_ref_known(v_a_521_, 1);
v_a_401_ = v_snd_395_;
goto v___jp_400_;
}
else
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_522_ = l_Lean_LocalDecl_fvarId(v_val_409_);
v___x_523_ = lean_box(0);
v___x_524_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_395_, v___x_522_, v___x_523_);
v_a_401_ = v___x_524_;
goto v___jp_400_;
}
}
else
{
lean_object* v_a_525_; lean_object* v___x_527_; uint8_t v_isShared_528_; uint8_t v_isSharedCheck_532_; 
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_525_ = lean_ctor_get(v___x_520_, 0);
v_isSharedCheck_532_ = !lean_is_exclusive(v___x_520_);
if (v_isSharedCheck_532_ == 0)
{
v___x_527_ = v___x_520_;
v_isShared_528_ = v_isSharedCheck_532_;
goto v_resetjp_526_;
}
else
{
lean_inc(v_a_525_);
lean_dec(v___x_520_);
v___x_527_ = lean_box(0);
v_isShared_528_ = v_isSharedCheck_532_;
goto v_resetjp_526_;
}
v_resetjp_526_:
{
lean_object* v___x_530_; 
if (v_isShared_528_ == 0)
{
v___x_530_ = v___x_527_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v_a_525_);
v___x_530_ = v_reuseFailAlloc_531_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
return v___x_530_;
}
}
}
}
else
{
lean_object* v_a_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_540_; 
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_533_ = lean_ctor_get(v___x_518_, 0);
v_isSharedCheck_540_ = !lean_is_exclusive(v___x_518_);
if (v_isSharedCheck_540_ == 0)
{
v___x_535_ = v___x_518_;
v_isShared_536_ = v_isSharedCheck_540_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_a_533_);
lean_dec(v___x_518_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_540_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___x_538_; 
if (v_isShared_536_ == 0)
{
v___x_538_ = v___x_535_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v_a_533_);
v___x_538_ = v_reuseFailAlloc_539_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
return v___x_538_;
}
}
}
}
else
{
lean_object* v_a_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_548_; 
lean_dec(v_a_514_);
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_541_ = lean_ctor_get(v___x_516_, 0);
v_isSharedCheck_548_ = !lean_is_exclusive(v___x_516_);
if (v_isSharedCheck_548_ == 0)
{
v___x_543_ = v___x_516_;
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_a_541_);
lean_dec(v___x_516_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_546_; 
if (v_isShared_544_ == 0)
{
v___x_546_ = v___x_543_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_a_541_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
return v___x_546_;
}
}
}
}
else
{
lean_object* v_a_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_556_; 
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_549_ = lean_ctor_get(v___x_513_, 0);
v_isSharedCheck_556_ = !lean_is_exclusive(v___x_513_);
if (v_isSharedCheck_556_ == 0)
{
v___x_551_ = v___x_513_;
v_isShared_552_ = v_isSharedCheck_556_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_a_549_);
lean_dec(v___x_513_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_556_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v___x_554_; 
if (v_isShared_552_ == 0)
{
v___x_554_ = v___x_551_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v_a_549_);
v___x_554_ = v_reuseFailAlloc_555_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
return v___x_554_;
}
}
}
}
else
{
v___y_416_ = v___y_386_;
v___y_417_ = v___y_387_;
v___y_418_ = v___y_388_;
v___y_419_ = v___y_389_;
v___y_420_ = v___y_390_;
v___y_421_ = v___y_391_;
goto v___jp_415_;
}
}
else
{
v___y_416_ = v___y_386_;
v___y_417_ = v___y_387_;
v___y_418_ = v___y_388_;
v___y_419_ = v___y_389_;
v___y_420_ = v___y_390_;
v___y_421_ = v___y_391_;
goto v___jp_415_;
}
v___jp_415_:
{
if (lean_obj_tag(v_a_414_) == 1)
{
lean_object* v_fvarId_422_; uint8_t v___x_423_; 
v_fvarId_422_ = lean_ctor_get(v_a_414_, 0);
lean_inc(v_fvarId_422_);
lean_dec_ref_known(v_a_414_, 1);
v___x_423_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_395_, v_fvarId_422_);
if (v___x_423_ == 0)
{
lean_dec(v_fvarId_422_);
v_a_401_ = v_snd_395_;
goto v___jp_400_;
}
else
{
lean_object* v___x_424_; 
lean_inc(v_fvarId_422_);
v___x_424_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_422_, v___y_417_);
if (lean_ptr_tag(v___x_424_) == 0)
{
lean_object* v_a_425_; lean_object* v___x_426_; 
v_a_425_ = lean_ctor_get(v___x_424_, 0);
lean_inc_n(v_a_425_, 2);
lean_dec_ref_known(v___x_424_, 1);
v___x_426_ = l_Lean_Meta_Sym_getLevel___redArg(v_a_425_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_);
if (lean_ptr_tag(v___x_426_) == 0)
{
lean_object* v_a_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v_a_427_ = lean_ctor_get(v___x_426_, 0);
lean_inc(v_a_427_);
lean_dec_ref_known(v___x_426_, 1);
v___x_428_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_429_ = lean_box(0);
v___x_430_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_430_, 0, v_a_427_);
lean_ctor_set(v___x_430_, 1, v___x_429_);
lean_inc_ref(v___x_430_);
v___x_431_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_428_, v___x_430_, v___y_417_);
if (lean_ptr_tag(v___x_431_) == 0)
{
lean_object* v_a_432_; lean_object* v___x_433_; 
v_a_432_ = lean_ctor_get(v___x_431_, 0);
lean_inc(v_a_432_);
lean_dec_ref_known(v___x_431_, 1);
lean_inc(v_a_425_);
v___x_433_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_432_, v_a_425_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_);
if (lean_ptr_tag(v___x_433_) == 0)
{
lean_object* v_a_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
v_a_434_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_a_434_);
lean_dec_ref_known(v___x_433_, 1);
v___x_435_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
v___x_436_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_435_, v___x_430_, v___y_417_);
if (lean_ptr_tag(v___x_436_) == 0)
{
lean_object* v_a_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v_a_437_ = lean_ctor_get(v___x_436_, 0);
lean_inc(v_a_437_);
lean_dec_ref_known(v___x_436_, 1);
lean_inc(v_val_409_);
v___x_438_ = l_Lean_LocalDecl_toExpr(v_val_409_);
v___x_439_ = l_Lean_Meta_Sym_shareCommonInc(v___x_438_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_);
if (lean_ptr_tag(v___x_439_) == 0)
{
lean_object* v_a_440_; lean_object* v___x_441_; 
v_a_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc(v_a_440_);
lean_dec_ref_known(v___x_439_, 1);
v___x_441_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v_a_437_, v_a_425_, v_a_440_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_);
if (lean_ptr_tag(v___x_441_) == 0)
{
lean_object* v_a_442_; lean_object* v___x_443_; 
v_a_442_ = lean_ctor_get(v___x_441_, 0);
lean_inc(v_a_442_);
lean_dec_ref_known(v___x_441_, 1);
v___x_443_ = l_Lean_Meta_Sym_registerInstance___redArg(v_a_434_, v_a_442_, v___y_417_);
if (lean_ptr_tag(v___x_443_) == 0)
{
lean_object* v___x_444_; 
lean_dec_ref_known(v___x_443_, 1);
v___x_444_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_395_, v_fvarId_422_);
lean_dec(v_fvarId_422_);
v_a_401_ = v___x_444_;
goto v___jp_400_;
}
else
{
lean_object* v_a_445_; lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_452_; 
lean_dec(v_fvarId_422_);
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_445_ = lean_ctor_get(v___x_443_, 0);
v_isSharedCheck_452_ = !lean_is_exclusive(v___x_443_);
if (v_isSharedCheck_452_ == 0)
{
v___x_447_ = v___x_443_;
v_isShared_448_ = v_isSharedCheck_452_;
goto v_resetjp_446_;
}
else
{
lean_inc(v_a_445_);
lean_dec(v___x_443_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_452_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v___x_450_; 
if (v_isShared_448_ == 0)
{
v___x_450_ = v___x_447_;
goto v_reusejp_449_;
}
else
{
lean_object* v_reuseFailAlloc_451_; 
v_reuseFailAlloc_451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_451_, 0, v_a_445_);
v___x_450_ = v_reuseFailAlloc_451_;
goto v_reusejp_449_;
}
v_reusejp_449_:
{
return v___x_450_;
}
}
}
}
else
{
lean_object* v_a_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_460_; 
lean_dec(v_a_434_);
lean_dec(v_fvarId_422_);
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_453_ = lean_ctor_get(v___x_441_, 0);
v_isSharedCheck_460_ = !lean_is_exclusive(v___x_441_);
if (v_isSharedCheck_460_ == 0)
{
v___x_455_ = v___x_441_;
v_isShared_456_ = v_isSharedCheck_460_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_a_453_);
lean_dec(v___x_441_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_460_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
lean_object* v___x_458_; 
if (v_isShared_456_ == 0)
{
v___x_458_ = v___x_455_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v_a_453_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
return v___x_458_;
}
}
}
}
else
{
lean_object* v_a_461_; lean_object* v___x_463_; uint8_t v_isShared_464_; uint8_t v_isSharedCheck_468_; 
lean_dec(v_a_437_);
lean_dec(v_a_434_);
lean_dec(v_a_425_);
lean_dec(v_fvarId_422_);
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_461_ = lean_ctor_get(v___x_439_, 0);
v_isSharedCheck_468_ = !lean_is_exclusive(v___x_439_);
if (v_isSharedCheck_468_ == 0)
{
v___x_463_ = v___x_439_;
v_isShared_464_ = v_isSharedCheck_468_;
goto v_resetjp_462_;
}
else
{
lean_inc(v_a_461_);
lean_dec(v___x_439_);
v___x_463_ = lean_box(0);
v_isShared_464_ = v_isSharedCheck_468_;
goto v_resetjp_462_;
}
v_resetjp_462_:
{
lean_object* v___x_466_; 
if (v_isShared_464_ == 0)
{
v___x_466_ = v___x_463_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v_a_461_);
v___x_466_ = v_reuseFailAlloc_467_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
return v___x_466_;
}
}
}
}
else
{
lean_object* v_a_469_; lean_object* v___x_471_; uint8_t v_isShared_472_; uint8_t v_isSharedCheck_476_; 
lean_dec(v_a_434_);
lean_dec(v_a_425_);
lean_dec(v_fvarId_422_);
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_469_ = lean_ctor_get(v___x_436_, 0);
v_isSharedCheck_476_ = !lean_is_exclusive(v___x_436_);
if (v_isSharedCheck_476_ == 0)
{
v___x_471_ = v___x_436_;
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
else
{
lean_inc(v_a_469_);
lean_dec(v___x_436_);
v___x_471_ = lean_box(0);
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
v_resetjp_470_:
{
lean_object* v___x_474_; 
if (v_isShared_472_ == 0)
{
v___x_474_ = v___x_471_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_a_469_);
v___x_474_ = v_reuseFailAlloc_475_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
return v___x_474_;
}
}
}
}
else
{
lean_object* v_a_477_; lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_484_; 
lean_dec_ref_known(v___x_430_, 2);
lean_dec(v_a_425_);
lean_dec(v_fvarId_422_);
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_477_ = lean_ctor_get(v___x_433_, 0);
v_isSharedCheck_484_ = !lean_is_exclusive(v___x_433_);
if (v_isSharedCheck_484_ == 0)
{
v___x_479_ = v___x_433_;
v_isShared_480_ = v_isSharedCheck_484_;
goto v_resetjp_478_;
}
else
{
lean_inc(v_a_477_);
lean_dec(v___x_433_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_484_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
lean_object* v___x_482_; 
if (v_isShared_480_ == 0)
{
v___x_482_ = v___x_479_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v_a_477_);
v___x_482_ = v_reuseFailAlloc_483_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
return v___x_482_;
}
}
}
}
else
{
lean_object* v_a_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_492_; 
lean_dec_ref_known(v___x_430_, 2);
lean_dec(v_a_425_);
lean_dec(v_fvarId_422_);
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_485_ = lean_ctor_get(v___x_431_, 0);
v_isSharedCheck_492_ = !lean_is_exclusive(v___x_431_);
if (v_isSharedCheck_492_ == 0)
{
v___x_487_ = v___x_431_;
v_isShared_488_ = v_isSharedCheck_492_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_a_485_);
lean_dec(v___x_431_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_492_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___x_490_; 
if (v_isShared_488_ == 0)
{
v___x_490_ = v___x_487_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v_a_485_);
v___x_490_ = v_reuseFailAlloc_491_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
return v___x_490_;
}
}
}
}
else
{
lean_object* v_a_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_500_; 
lean_dec(v_a_425_);
lean_dec(v_fvarId_422_);
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_493_ = lean_ctor_get(v___x_426_, 0);
v_isSharedCheck_500_ = !lean_is_exclusive(v___x_426_);
if (v_isSharedCheck_500_ == 0)
{
v___x_495_ = v___x_426_;
v_isShared_496_ = v_isSharedCheck_500_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_a_493_);
lean_dec(v___x_426_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_500_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v___x_498_; 
if (v_isShared_496_ == 0)
{
v___x_498_ = v___x_495_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v_a_493_);
v___x_498_ = v_reuseFailAlloc_499_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
return v___x_498_;
}
}
}
}
else
{
lean_object* v_a_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_508_; 
lean_dec(v_fvarId_422_);
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_501_ = lean_ctor_get(v___x_424_, 0);
v_isSharedCheck_508_ = !lean_is_exclusive(v___x_424_);
if (v_isSharedCheck_508_ == 0)
{
v___x_503_ = v___x_424_;
v_isShared_504_ = v_isSharedCheck_508_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_a_501_);
lean_dec(v___x_424_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_508_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_506_; 
if (v_isShared_504_ == 0)
{
v___x_506_ = v___x_503_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v_a_501_);
v___x_506_ = v_reuseFailAlloc_507_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
return v___x_506_;
}
}
}
}
}
else
{
lean_dec(v_a_414_);
v_a_401_ = v_snd_395_;
goto v___jp_400_;
}
}
}
else
{
lean_object* v_a_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_564_; 
lean_del_object(v___x_397_);
lean_dec(v_snd_395_);
v_a_557_ = lean_ctor_get(v___x_413_, 0);
v_isSharedCheck_564_ = !lean_is_exclusive(v___x_413_);
if (v_isSharedCheck_564_ == 0)
{
v___x_559_ = v___x_413_;
v_isShared_560_ = v_isSharedCheck_564_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_a_557_);
lean_dec(v___x_413_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_564_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
lean_object* v___x_562_; 
if (v_isShared_560_ == 0)
{
v___x_562_ = v___x_559_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v_a_557_);
v___x_562_ = v_reuseFailAlloc_563_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
return v___x_562_;
}
}
}
}
else
{
v_a_401_ = v_snd_395_;
goto v___jp_400_;
}
}
else
{
v_a_401_ = v_snd_395_;
goto v___jp_400_;
}
}
else
{
v_a_401_ = v_snd_395_;
goto v___jp_400_;
}
v___jp_400_:
{
lean_object* v___x_403_; 
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 1, v_a_401_);
lean_ctor_set(v___x_397_, 0, v___x_399_);
v___x_403_ = v___x_397_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v___x_399_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v_a_401_);
v___x_403_ = v_reuseFailAlloc_407_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
size_t v___x_404_; size_t v___x_405_; 
v___x_404_ = ((size_t)1ULL);
v___x_405_ = lean_usize_add(v_i_384_, v___x_404_);
v_i_384_ = v___x_405_;
v_b_385_ = v___x_403_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___boxed(lean_object* v_as_567_, lean_object* v_sz_568_, lean_object* v_i_569_, lean_object* v_b_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_){
_start:
{
size_t v_sz_boxed_578_; size_t v_i_boxed_579_; lean_object* v_res_580_; 
v_sz_boxed_578_ = lean_unbox_usize(v_sz_568_);
lean_dec(v_sz_568_);
v_i_boxed_579_ = lean_unbox_usize(v_i_569_);
lean_dec(v_i_569_);
v_res_580_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16(v_as_567_, v_sz_boxed_578_, v_i_boxed_579_, v_b_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
lean_dec(v___y_576_);
lean_dec_ref(v___y_575_);
lean_dec(v___y_574_);
lean_dec_ref(v___y_573_);
lean_dec(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec_ref(v_as_567_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11(lean_object* v_as_581_, size_t v_sz_582_, size_t v_i_583_, lean_object* v_b_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
uint8_t v___x_592_; 
v___x_592_ = lean_usize_dec_lt(v_i_583_, v_sz_582_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; 
v___x_593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_593_, 0, v_b_584_);
return v___x_593_;
}
else
{
lean_object* v_snd_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_764_; 
v_snd_594_ = lean_ctor_get(v_b_584_, 1);
v_isSharedCheck_764_ = !lean_is_exclusive(v_b_584_);
if (v_isSharedCheck_764_ == 0)
{
lean_object* v_unused_765_; 
v_unused_765_ = lean_ctor_get(v_b_584_, 0);
lean_dec(v_unused_765_);
v___x_596_ = v_b_584_;
v_isShared_597_ = v_isSharedCheck_764_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_snd_594_);
lean_dec(v_b_584_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_764_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; lean_object* v_a_600_; lean_object* v_a_607_; 
v___x_598_ = lean_box(0);
v_a_607_ = lean_array_uget_borrowed(v_as_581_, v_i_583_);
if (!lean_is_scalar(v_a_607_))
{
lean_object* v_val_608_; uint8_t v___x_609_; 
v_val_608_ = lean_ctor_get(v_a_607_, 0);
v___x_609_ = l_Lean_LocalDecl_isImplementationDetail(v_val_608_);
if (v___x_609_ == 0)
{
uint8_t v___x_610_; 
v___x_610_ = l_Lean_LocalDecl_isLet(v_val_608_, v___x_609_);
if (v___x_610_ == 0)
{
lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_611_ = l_Lean_LocalDecl_type(v_val_608_);
v___x_612_ = l_Lean_Meta_Sym_instantiateMVarsS(v___x_611_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
if (lean_ptr_tag(v___x_612_) == 0)
{
lean_object* v_a_613_; lean_object* v___y_615_; lean_object* v___y_616_; lean_object* v___y_617_; lean_object* v___y_618_; lean_object* v___y_619_; lean_object* v___y_620_; 
v_a_613_ = lean_ctor_get(v___x_612_, 0);
lean_inc(v_a_613_);
lean_dec_ref_known(v___x_612_, 1);
if (lean_obj_tag(v_a_613_) == 3)
{
lean_object* v_u_708_; 
v_u_708_ = lean_ctor_get(v_a_613_, 0);
if (lean_obj_tag(v_u_708_) == 1)
{
lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; 
lean_inc_ref(v_u_708_);
lean_dec_ref_known(v_a_613_, 1);
v___x_709_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_710_ = lean_box(0);
v___x_711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_711_, 0, v_u_708_);
lean_ctor_set(v___x_711_, 1, v___x_710_);
v___x_712_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_709_, v___x_711_, v___y_586_);
if (lean_ptr_tag(v___x_712_) == 0)
{
lean_object* v_a_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
v_a_713_ = lean_ctor_get(v___x_712_, 0);
lean_inc(v_a_713_);
lean_dec_ref_known(v___x_712_, 1);
lean_inc(v_val_608_);
v___x_714_ = l_Lean_LocalDecl_toExpr(v_val_608_);
v___x_715_ = l_Lean_Meta_Sym_shareCommonInc(v___x_714_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
if (lean_ptr_tag(v___x_715_) == 0)
{
lean_object* v_a_716_; lean_object* v___x_717_; 
v_a_716_ = lean_ctor_get(v___x_715_, 0);
lean_inc(v_a_716_);
lean_dec_ref_known(v___x_715_, 1);
v___x_717_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_713_, v_a_716_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
if (lean_ptr_tag(v___x_717_) == 0)
{
lean_object* v_a_718_; lean_object* v___x_719_; 
v_a_718_ = lean_ctor_get(v___x_717_, 0);
lean_inc(v_a_718_);
lean_dec_ref_known(v___x_717_, 1);
v___x_719_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_718_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
if (lean_ptr_tag(v___x_719_) == 0)
{
lean_object* v_a_720_; 
v_a_720_ = lean_ctor_get(v___x_719_, 0);
lean_inc(v_a_720_);
lean_dec_ref_known(v___x_719_, 1);
if (!lean_is_scalar(v_a_720_))
{
lean_dec_ref_known(v_a_720_, 1);
v_a_600_ = v_snd_594_;
goto v___jp_599_;
}
else
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_721_ = l_Lean_LocalDecl_fvarId(v_val_608_);
v___x_722_ = lean_box(0);
v___x_723_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_594_, v___x_721_, v___x_722_);
v_a_600_ = v___x_723_;
goto v___jp_599_;
}
}
else
{
lean_object* v_a_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_731_; 
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_724_ = lean_ctor_get(v___x_719_, 0);
v_isSharedCheck_731_ = !lean_is_exclusive(v___x_719_);
if (v_isSharedCheck_731_ == 0)
{
v___x_726_ = v___x_719_;
v_isShared_727_ = v_isSharedCheck_731_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_a_724_);
lean_dec(v___x_719_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_731_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
lean_object* v___x_729_; 
if (v_isShared_727_ == 0)
{
v___x_729_ = v___x_726_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v_a_724_);
v___x_729_ = v_reuseFailAlloc_730_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
return v___x_729_;
}
}
}
}
else
{
lean_object* v_a_732_; lean_object* v___x_734_; uint8_t v_isShared_735_; uint8_t v_isSharedCheck_739_; 
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_732_ = lean_ctor_get(v___x_717_, 0);
v_isSharedCheck_739_ = !lean_is_exclusive(v___x_717_);
if (v_isSharedCheck_739_ == 0)
{
v___x_734_ = v___x_717_;
v_isShared_735_ = v_isSharedCheck_739_;
goto v_resetjp_733_;
}
else
{
lean_inc(v_a_732_);
lean_dec(v___x_717_);
v___x_734_ = lean_box(0);
v_isShared_735_ = v_isSharedCheck_739_;
goto v_resetjp_733_;
}
v_resetjp_733_:
{
lean_object* v___x_737_; 
if (v_isShared_735_ == 0)
{
v___x_737_ = v___x_734_;
goto v_reusejp_736_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v_a_732_);
v___x_737_ = v_reuseFailAlloc_738_;
goto v_reusejp_736_;
}
v_reusejp_736_:
{
return v___x_737_;
}
}
}
}
else
{
lean_object* v_a_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_747_; 
lean_dec(v_a_713_);
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_740_ = lean_ctor_get(v___x_715_, 0);
v_isSharedCheck_747_ = !lean_is_exclusive(v___x_715_);
if (v_isSharedCheck_747_ == 0)
{
v___x_742_ = v___x_715_;
v_isShared_743_ = v_isSharedCheck_747_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_a_740_);
lean_dec(v___x_715_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_747_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v___x_745_; 
if (v_isShared_743_ == 0)
{
v___x_745_ = v___x_742_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v_a_740_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
}
}
else
{
lean_object* v_a_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_755_; 
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_748_ = lean_ctor_get(v___x_712_, 0);
v_isSharedCheck_755_ = !lean_is_exclusive(v___x_712_);
if (v_isSharedCheck_755_ == 0)
{
v___x_750_ = v___x_712_;
v_isShared_751_ = v_isSharedCheck_755_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_a_748_);
lean_dec(v___x_712_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_755_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v___x_753_; 
if (v_isShared_751_ == 0)
{
v___x_753_ = v___x_750_;
goto v_reusejp_752_;
}
else
{
lean_object* v_reuseFailAlloc_754_; 
v_reuseFailAlloc_754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_754_, 0, v_a_748_);
v___x_753_ = v_reuseFailAlloc_754_;
goto v_reusejp_752_;
}
v_reusejp_752_:
{
return v___x_753_;
}
}
}
}
else
{
v___y_615_ = v___y_585_;
v___y_616_ = v___y_586_;
v___y_617_ = v___y_587_;
v___y_618_ = v___y_588_;
v___y_619_ = v___y_589_;
v___y_620_ = v___y_590_;
goto v___jp_614_;
}
}
else
{
v___y_615_ = v___y_585_;
v___y_616_ = v___y_586_;
v___y_617_ = v___y_587_;
v___y_618_ = v___y_588_;
v___y_619_ = v___y_589_;
v___y_620_ = v___y_590_;
goto v___jp_614_;
}
v___jp_614_:
{
if (lean_obj_tag(v_a_613_) == 1)
{
lean_object* v_fvarId_621_; uint8_t v___x_622_; 
v_fvarId_621_ = lean_ctor_get(v_a_613_, 0);
lean_inc(v_fvarId_621_);
lean_dec_ref_known(v_a_613_, 1);
v___x_622_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_594_, v_fvarId_621_);
if (v___x_622_ == 0)
{
lean_dec(v_fvarId_621_);
v_a_600_ = v_snd_594_;
goto v___jp_599_;
}
else
{
lean_object* v___x_623_; 
lean_inc(v_fvarId_621_);
v___x_623_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_621_, v___y_616_);
if (lean_ptr_tag(v___x_623_) == 0)
{
lean_object* v_a_624_; lean_object* v___x_625_; 
v_a_624_ = lean_ctor_get(v___x_623_, 0);
lean_inc_n(v_a_624_, 2);
lean_dec_ref_known(v___x_623_, 1);
v___x_625_ = l_Lean_Meta_Sym_getLevel___redArg(v_a_624_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
if (lean_ptr_tag(v___x_625_) == 0)
{
lean_object* v_a_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v_a_626_ = lean_ctor_get(v___x_625_, 0);
lean_inc(v_a_626_);
lean_dec_ref_known(v___x_625_, 1);
v___x_627_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_628_ = lean_box(0);
v___x_629_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_629_, 0, v_a_626_);
lean_ctor_set(v___x_629_, 1, v___x_628_);
lean_inc_ref(v___x_629_);
v___x_630_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_627_, v___x_629_, v___y_616_);
if (lean_ptr_tag(v___x_630_) == 0)
{
lean_object* v_a_631_; lean_object* v___x_632_; 
v_a_631_ = lean_ctor_get(v___x_630_, 0);
lean_inc(v_a_631_);
lean_dec_ref_known(v___x_630_, 1);
lean_inc(v_a_624_);
v___x_632_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_631_, v_a_624_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
if (lean_ptr_tag(v___x_632_) == 0)
{
lean_object* v_a_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v_a_633_ = lean_ctor_get(v___x_632_, 0);
lean_inc(v_a_633_);
lean_dec_ref_known(v___x_632_, 1);
v___x_634_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
v___x_635_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_634_, v___x_629_, v___y_616_);
if (lean_ptr_tag(v___x_635_) == 0)
{
lean_object* v_a_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v_a_636_ = lean_ctor_get(v___x_635_, 0);
lean_inc(v_a_636_);
lean_dec_ref_known(v___x_635_, 1);
lean_inc(v_val_608_);
v___x_637_ = l_Lean_LocalDecl_toExpr(v_val_608_);
v___x_638_ = l_Lean_Meta_Sym_shareCommonInc(v___x_637_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
if (lean_ptr_tag(v___x_638_) == 0)
{
lean_object* v_a_639_; lean_object* v___x_640_; 
v_a_639_ = lean_ctor_get(v___x_638_, 0);
lean_inc(v_a_639_);
lean_dec_ref_known(v___x_638_, 1);
v___x_640_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v_a_636_, v_a_624_, v_a_639_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
if (lean_ptr_tag(v___x_640_) == 0)
{
lean_object* v_a_641_; lean_object* v___x_642_; 
v_a_641_ = lean_ctor_get(v___x_640_, 0);
lean_inc(v_a_641_);
lean_dec_ref_known(v___x_640_, 1);
v___x_642_ = l_Lean_Meta_Sym_registerInstance___redArg(v_a_633_, v_a_641_, v___y_616_);
if (lean_ptr_tag(v___x_642_) == 0)
{
lean_object* v___x_643_; 
lean_dec_ref_known(v___x_642_, 1);
v___x_643_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_594_, v_fvarId_621_);
lean_dec(v_fvarId_621_);
v_a_600_ = v___x_643_;
goto v___jp_599_;
}
else
{
lean_object* v_a_644_; lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_651_; 
lean_dec(v_fvarId_621_);
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_644_ = lean_ctor_get(v___x_642_, 0);
v_isSharedCheck_651_ = !lean_is_exclusive(v___x_642_);
if (v_isSharedCheck_651_ == 0)
{
v___x_646_ = v___x_642_;
v_isShared_647_ = v_isSharedCheck_651_;
goto v_resetjp_645_;
}
else
{
lean_inc(v_a_644_);
lean_dec(v___x_642_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_651_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
lean_object* v___x_649_; 
if (v_isShared_647_ == 0)
{
v___x_649_ = v___x_646_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v_a_644_);
v___x_649_ = v_reuseFailAlloc_650_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
return v___x_649_;
}
}
}
}
else
{
lean_object* v_a_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_659_; 
lean_dec(v_a_633_);
lean_dec(v_fvarId_621_);
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_652_ = lean_ctor_get(v___x_640_, 0);
v_isSharedCheck_659_ = !lean_is_exclusive(v___x_640_);
if (v_isSharedCheck_659_ == 0)
{
v___x_654_ = v___x_640_;
v_isShared_655_ = v_isSharedCheck_659_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_a_652_);
lean_dec(v___x_640_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_659_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_657_; 
if (v_isShared_655_ == 0)
{
v___x_657_ = v___x_654_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v_a_652_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
return v___x_657_;
}
}
}
}
else
{
lean_object* v_a_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_667_; 
lean_dec(v_a_636_);
lean_dec(v_a_633_);
lean_dec(v_a_624_);
lean_dec(v_fvarId_621_);
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_660_ = lean_ctor_get(v___x_638_, 0);
v_isSharedCheck_667_ = !lean_is_exclusive(v___x_638_);
if (v_isSharedCheck_667_ == 0)
{
v___x_662_ = v___x_638_;
v_isShared_663_ = v_isSharedCheck_667_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_a_660_);
lean_dec(v___x_638_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_667_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v___x_665_; 
if (v_isShared_663_ == 0)
{
v___x_665_ = v___x_662_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_a_660_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
return v___x_665_;
}
}
}
}
else
{
lean_object* v_a_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_675_; 
lean_dec(v_a_633_);
lean_dec(v_a_624_);
lean_dec(v_fvarId_621_);
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_668_ = lean_ctor_get(v___x_635_, 0);
v_isSharedCheck_675_ = !lean_is_exclusive(v___x_635_);
if (v_isSharedCheck_675_ == 0)
{
v___x_670_ = v___x_635_;
v_isShared_671_ = v_isSharedCheck_675_;
goto v_resetjp_669_;
}
else
{
lean_inc(v_a_668_);
lean_dec(v___x_635_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_675_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
lean_object* v___x_673_; 
if (v_isShared_671_ == 0)
{
v___x_673_ = v___x_670_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_a_668_);
v___x_673_ = v_reuseFailAlloc_674_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
return v___x_673_;
}
}
}
}
else
{
lean_object* v_a_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_683_; 
lean_dec_ref_known(v___x_629_, 2);
lean_dec(v_a_624_);
lean_dec(v_fvarId_621_);
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_676_ = lean_ctor_get(v___x_632_, 0);
v_isSharedCheck_683_ = !lean_is_exclusive(v___x_632_);
if (v_isSharedCheck_683_ == 0)
{
v___x_678_ = v___x_632_;
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_a_676_);
lean_dec(v___x_632_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v___x_681_; 
if (v_isShared_679_ == 0)
{
v___x_681_ = v___x_678_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v_a_676_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
}
}
else
{
lean_object* v_a_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_691_; 
lean_dec_ref_known(v___x_629_, 2);
lean_dec(v_a_624_);
lean_dec(v_fvarId_621_);
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_684_ = lean_ctor_get(v___x_630_, 0);
v_isSharedCheck_691_ = !lean_is_exclusive(v___x_630_);
if (v_isSharedCheck_691_ == 0)
{
v___x_686_ = v___x_630_;
v_isShared_687_ = v_isSharedCheck_691_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_a_684_);
lean_dec(v___x_630_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_691_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_689_; 
if (v_isShared_687_ == 0)
{
v___x_689_ = v___x_686_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_a_684_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
}
}
else
{
lean_object* v_a_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_699_; 
lean_dec(v_a_624_);
lean_dec(v_fvarId_621_);
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_692_ = lean_ctor_get(v___x_625_, 0);
v_isSharedCheck_699_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_699_ == 0)
{
v___x_694_ = v___x_625_;
v_isShared_695_ = v_isSharedCheck_699_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_a_692_);
lean_dec(v___x_625_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_699_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v___x_697_; 
if (v_isShared_695_ == 0)
{
v___x_697_ = v___x_694_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v_a_692_);
v___x_697_ = v_reuseFailAlloc_698_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
return v___x_697_;
}
}
}
}
else
{
lean_object* v_a_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_707_; 
lean_dec(v_fvarId_621_);
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_700_ = lean_ctor_get(v___x_623_, 0);
v_isSharedCheck_707_ = !lean_is_exclusive(v___x_623_);
if (v_isSharedCheck_707_ == 0)
{
v___x_702_ = v___x_623_;
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_a_700_);
lean_dec(v___x_623_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___x_705_; 
if (v_isShared_703_ == 0)
{
v___x_705_ = v___x_702_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v_a_700_);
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
}
else
{
lean_dec(v_a_613_);
v_a_600_ = v_snd_594_;
goto v___jp_599_;
}
}
}
else
{
lean_object* v_a_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_763_; 
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_a_756_ = lean_ctor_get(v___x_612_, 0);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_612_);
if (v_isSharedCheck_763_ == 0)
{
v___x_758_ = v___x_612_;
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_a_756_);
lean_dec(v___x_612_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_761_; 
if (v_isShared_759_ == 0)
{
v___x_761_ = v___x_758_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_a_756_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
}
}
else
{
v_a_600_ = v_snd_594_;
goto v___jp_599_;
}
}
else
{
v_a_600_ = v_snd_594_;
goto v___jp_599_;
}
}
else
{
v_a_600_ = v_snd_594_;
goto v___jp_599_;
}
v___jp_599_:
{
lean_object* v___x_602_; 
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 1, v_a_600_);
lean_ctor_set(v___x_596_, 0, v___x_598_);
v___x_602_ = v___x_596_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_606_; 
v_reuseFailAlloc_606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_606_, 0, v___x_598_);
lean_ctor_set(v_reuseFailAlloc_606_, 1, v_a_600_);
v___x_602_ = v_reuseFailAlloc_606_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
size_t v___x_603_; size_t v___x_604_; lean_object* v___x_605_; 
v___x_603_ = ((size_t)1ULL);
v___x_604_ = lean_usize_add(v_i_583_, v___x_603_);
v___x_605_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16(v_as_581_, v_sz_582_, v___x_604_, v___x_602_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
return v___x_605_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11___boxed(lean_object* v_as_766_, lean_object* v_sz_767_, lean_object* v_i_768_, lean_object* v_b_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
size_t v_sz_boxed_777_; size_t v_i_boxed_778_; lean_object* v_res_779_; 
v_sz_boxed_777_ = lean_unbox_usize(v_sz_767_);
lean_dec(v_sz_767_);
v_i_boxed_778_ = lean_unbox_usize(v_i_768_);
lean_dec(v_i_768_);
v_res_779_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11(v_as_766_, v_sz_boxed_777_, v_i_boxed_778_, v_b_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_, v___y_775_);
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec_ref(v_as_766_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16(lean_object* v_as_780_, size_t v_sz_781_, size_t v_i_782_, lean_object* v_b_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_){
_start:
{
uint8_t v___x_791_; 
v___x_791_ = lean_usize_dec_lt(v_i_782_, v_sz_781_);
if (v___x_791_ == 0)
{
lean_object* v___x_792_; 
v___x_792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_792_, 0, v_b_783_);
return v___x_792_;
}
else
{
lean_object* v_snd_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_963_; 
v_snd_793_ = lean_ctor_get(v_b_783_, 1);
v_isSharedCheck_963_ = !lean_is_exclusive(v_b_783_);
if (v_isSharedCheck_963_ == 0)
{
lean_object* v_unused_964_; 
v_unused_964_ = lean_ctor_get(v_b_783_, 0);
lean_dec(v_unused_964_);
v___x_795_ = v_b_783_;
v_isShared_796_ = v_isSharedCheck_963_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_snd_793_);
lean_dec(v_b_783_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_963_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_797_; lean_object* v_a_799_; lean_object* v_a_806_; 
v___x_797_ = lean_box(0);
v_a_806_ = lean_array_uget_borrowed(v_as_780_, v_i_782_);
if (!lean_is_scalar(v_a_806_))
{
lean_object* v_val_807_; uint8_t v___x_808_; 
v_val_807_ = lean_ctor_get(v_a_806_, 0);
v___x_808_ = l_Lean_LocalDecl_isImplementationDetail(v_val_807_);
if (v___x_808_ == 0)
{
uint8_t v___x_809_; 
v___x_809_ = l_Lean_LocalDecl_isLet(v_val_807_, v___x_808_);
if (v___x_809_ == 0)
{
lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_810_ = l_Lean_LocalDecl_type(v_val_807_);
v___x_811_ = l_Lean_Meta_Sym_instantiateMVarsS(v___x_810_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
if (lean_ptr_tag(v___x_811_) == 0)
{
lean_object* v_a_812_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; lean_object* v___y_819_; 
v_a_812_ = lean_ctor_get(v___x_811_, 0);
lean_inc(v_a_812_);
lean_dec_ref_known(v___x_811_, 1);
if (lean_obj_tag(v_a_812_) == 3)
{
lean_object* v_u_907_; 
v_u_907_ = lean_ctor_get(v_a_812_, 0);
if (lean_obj_tag(v_u_907_) == 1)
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; 
lean_inc_ref(v_u_907_);
lean_dec_ref_known(v_a_812_, 1);
v___x_908_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_909_ = lean_box(0);
v___x_910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_910_, 0, v_u_907_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
v___x_911_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_908_, v___x_910_, v___y_785_);
if (lean_ptr_tag(v___x_911_) == 0)
{
lean_object* v_a_912_; lean_object* v___x_913_; lean_object* v___x_914_; 
v_a_912_ = lean_ctor_get(v___x_911_, 0);
lean_inc(v_a_912_);
lean_dec_ref_known(v___x_911_, 1);
lean_inc(v_val_807_);
v___x_913_ = l_Lean_LocalDecl_toExpr(v_val_807_);
v___x_914_ = l_Lean_Meta_Sym_shareCommonInc(v___x_913_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
if (lean_ptr_tag(v___x_914_) == 0)
{
lean_object* v_a_915_; lean_object* v___x_916_; 
v_a_915_ = lean_ctor_get(v___x_914_, 0);
lean_inc(v_a_915_);
lean_dec_ref_known(v___x_914_, 1);
v___x_916_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_912_, v_a_915_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
if (lean_ptr_tag(v___x_916_) == 0)
{
lean_object* v_a_917_; lean_object* v___x_918_; 
v_a_917_ = lean_ctor_get(v___x_916_, 0);
lean_inc(v_a_917_);
lean_dec_ref_known(v___x_916_, 1);
v___x_918_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_917_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
if (lean_ptr_tag(v___x_918_) == 0)
{
lean_object* v_a_919_; 
v_a_919_ = lean_ctor_get(v___x_918_, 0);
lean_inc(v_a_919_);
lean_dec_ref_known(v___x_918_, 1);
if (!lean_is_scalar(v_a_919_))
{
lean_dec_ref_known(v_a_919_, 1);
v_a_799_ = v_snd_793_;
goto v___jp_798_;
}
else
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; 
v___x_920_ = l_Lean_LocalDecl_fvarId(v_val_807_);
v___x_921_ = lean_box(0);
v___x_922_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_793_, v___x_920_, v___x_921_);
v_a_799_ = v___x_922_;
goto v___jp_798_;
}
}
else
{
lean_object* v_a_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_930_; 
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_923_ = lean_ctor_get(v___x_918_, 0);
v_isSharedCheck_930_ = !lean_is_exclusive(v___x_918_);
if (v_isSharedCheck_930_ == 0)
{
v___x_925_ = v___x_918_;
v_isShared_926_ = v_isSharedCheck_930_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_a_923_);
lean_dec(v___x_918_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_930_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_928_; 
if (v_isShared_926_ == 0)
{
v___x_928_ = v___x_925_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v_a_923_);
v___x_928_ = v_reuseFailAlloc_929_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
return v___x_928_;
}
}
}
}
else
{
lean_object* v_a_931_; lean_object* v___x_933_; uint8_t v_isShared_934_; uint8_t v_isSharedCheck_938_; 
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_931_ = lean_ctor_get(v___x_916_, 0);
v_isSharedCheck_938_ = !lean_is_exclusive(v___x_916_);
if (v_isSharedCheck_938_ == 0)
{
v___x_933_ = v___x_916_;
v_isShared_934_ = v_isSharedCheck_938_;
goto v_resetjp_932_;
}
else
{
lean_inc(v_a_931_);
lean_dec(v___x_916_);
v___x_933_ = lean_box(0);
v_isShared_934_ = v_isSharedCheck_938_;
goto v_resetjp_932_;
}
v_resetjp_932_:
{
lean_object* v___x_936_; 
if (v_isShared_934_ == 0)
{
v___x_936_ = v___x_933_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_937_; 
v_reuseFailAlloc_937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_937_, 0, v_a_931_);
v___x_936_ = v_reuseFailAlloc_937_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
return v___x_936_;
}
}
}
}
else
{
lean_object* v_a_939_; lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_946_; 
lean_dec(v_a_912_);
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_939_ = lean_ctor_get(v___x_914_, 0);
v_isSharedCheck_946_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_946_ == 0)
{
v___x_941_ = v___x_914_;
v_isShared_942_ = v_isSharedCheck_946_;
goto v_resetjp_940_;
}
else
{
lean_inc(v_a_939_);
lean_dec(v___x_914_);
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
v_reuseFailAlloc_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v_a_939_);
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
lean_object* v_a_947_; lean_object* v___x_949_; uint8_t v_isShared_950_; uint8_t v_isSharedCheck_954_; 
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_947_ = lean_ctor_get(v___x_911_, 0);
v_isSharedCheck_954_ = !lean_is_exclusive(v___x_911_);
if (v_isSharedCheck_954_ == 0)
{
v___x_949_ = v___x_911_;
v_isShared_950_ = v_isSharedCheck_954_;
goto v_resetjp_948_;
}
else
{
lean_inc(v_a_947_);
lean_dec(v___x_911_);
v___x_949_ = lean_box(0);
v_isShared_950_ = v_isSharedCheck_954_;
goto v_resetjp_948_;
}
v_resetjp_948_:
{
lean_object* v___x_952_; 
if (v_isShared_950_ == 0)
{
v___x_952_ = v___x_949_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v_a_947_);
v___x_952_ = v_reuseFailAlloc_953_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
return v___x_952_;
}
}
}
}
else
{
v___y_814_ = v___y_784_;
v___y_815_ = v___y_785_;
v___y_816_ = v___y_786_;
v___y_817_ = v___y_787_;
v___y_818_ = v___y_788_;
v___y_819_ = v___y_789_;
goto v___jp_813_;
}
}
else
{
v___y_814_ = v___y_784_;
v___y_815_ = v___y_785_;
v___y_816_ = v___y_786_;
v___y_817_ = v___y_787_;
v___y_818_ = v___y_788_;
v___y_819_ = v___y_789_;
goto v___jp_813_;
}
v___jp_813_:
{
if (lean_obj_tag(v_a_812_) == 1)
{
lean_object* v_fvarId_820_; uint8_t v___x_821_; 
v_fvarId_820_ = lean_ctor_get(v_a_812_, 0);
lean_inc(v_fvarId_820_);
lean_dec_ref_known(v_a_812_, 1);
v___x_821_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_793_, v_fvarId_820_);
if (v___x_821_ == 0)
{
lean_dec(v_fvarId_820_);
v_a_799_ = v_snd_793_;
goto v___jp_798_;
}
else
{
lean_object* v___x_822_; 
lean_inc(v_fvarId_820_);
v___x_822_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_820_, v___y_815_);
if (lean_ptr_tag(v___x_822_) == 0)
{
lean_object* v_a_823_; lean_object* v___x_824_; 
v_a_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc_n(v_a_823_, 2);
lean_dec_ref_known(v___x_822_, 1);
v___x_824_ = l_Lean_Meta_Sym_getLevel___redArg(v_a_823_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
if (lean_ptr_tag(v___x_824_) == 0)
{
lean_object* v_a_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
v_a_825_ = lean_ctor_get(v___x_824_, 0);
lean_inc(v_a_825_);
lean_dec_ref_known(v___x_824_, 1);
v___x_826_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_827_ = lean_box(0);
v___x_828_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_828_, 0, v_a_825_);
lean_ctor_set(v___x_828_, 1, v___x_827_);
lean_inc_ref(v___x_828_);
v___x_829_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_826_, v___x_828_, v___y_815_);
if (lean_ptr_tag(v___x_829_) == 0)
{
lean_object* v_a_830_; lean_object* v___x_831_; 
v_a_830_ = lean_ctor_get(v___x_829_, 0);
lean_inc(v_a_830_);
lean_dec_ref_known(v___x_829_, 1);
lean_inc(v_a_823_);
v___x_831_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_830_, v_a_823_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
if (lean_ptr_tag(v___x_831_) == 0)
{
lean_object* v_a_832_; lean_object* v___x_833_; lean_object* v___x_834_; 
v_a_832_ = lean_ctor_get(v___x_831_, 0);
lean_inc(v_a_832_);
lean_dec_ref_known(v___x_831_, 1);
v___x_833_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
v___x_834_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_833_, v___x_828_, v___y_815_);
if (lean_ptr_tag(v___x_834_) == 0)
{
lean_object* v_a_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
v_a_835_ = lean_ctor_get(v___x_834_, 0);
lean_inc(v_a_835_);
lean_dec_ref_known(v___x_834_, 1);
lean_inc(v_val_807_);
v___x_836_ = l_Lean_LocalDecl_toExpr(v_val_807_);
v___x_837_ = l_Lean_Meta_Sym_shareCommonInc(v___x_836_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
if (lean_ptr_tag(v___x_837_) == 0)
{
lean_object* v_a_838_; lean_object* v___x_839_; 
v_a_838_ = lean_ctor_get(v___x_837_, 0);
lean_inc(v_a_838_);
lean_dec_ref_known(v___x_837_, 1);
v___x_839_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v_a_835_, v_a_823_, v_a_838_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
if (lean_ptr_tag(v___x_839_) == 0)
{
lean_object* v_a_840_; lean_object* v___x_841_; 
v_a_840_ = lean_ctor_get(v___x_839_, 0);
lean_inc(v_a_840_);
lean_dec_ref_known(v___x_839_, 1);
v___x_841_ = l_Lean_Meta_Sym_registerInstance___redArg(v_a_832_, v_a_840_, v___y_815_);
if (lean_ptr_tag(v___x_841_) == 0)
{
lean_object* v___x_842_; 
lean_dec_ref_known(v___x_841_, 1);
v___x_842_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_793_, v_fvarId_820_);
lean_dec(v_fvarId_820_);
v_a_799_ = v___x_842_;
goto v___jp_798_;
}
else
{
lean_object* v_a_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_850_; 
lean_dec(v_fvarId_820_);
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_843_ = lean_ctor_get(v___x_841_, 0);
v_isSharedCheck_850_ = !lean_is_exclusive(v___x_841_);
if (v_isSharedCheck_850_ == 0)
{
v___x_845_ = v___x_841_;
v_isShared_846_ = v_isSharedCheck_850_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_a_843_);
lean_dec(v___x_841_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_850_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_848_; 
if (v_isShared_846_ == 0)
{
v___x_848_ = v___x_845_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v_a_843_);
v___x_848_ = v_reuseFailAlloc_849_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
return v___x_848_;
}
}
}
}
else
{
lean_object* v_a_851_; lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_858_; 
lean_dec(v_a_832_);
lean_dec(v_fvarId_820_);
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_851_ = lean_ctor_get(v___x_839_, 0);
v_isSharedCheck_858_ = !lean_is_exclusive(v___x_839_);
if (v_isSharedCheck_858_ == 0)
{
v___x_853_ = v___x_839_;
v_isShared_854_ = v_isSharedCheck_858_;
goto v_resetjp_852_;
}
else
{
lean_inc(v_a_851_);
lean_dec(v___x_839_);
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
else
{
lean_object* v_a_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_866_; 
lean_dec(v_a_835_);
lean_dec(v_a_832_);
lean_dec(v_a_823_);
lean_dec(v_fvarId_820_);
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_859_ = lean_ctor_get(v___x_837_, 0);
v_isSharedCheck_866_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_866_ == 0)
{
v___x_861_ = v___x_837_;
v_isShared_862_ = v_isSharedCheck_866_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_a_859_);
lean_dec(v___x_837_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_866_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_864_; 
if (v_isShared_862_ == 0)
{
v___x_864_ = v___x_861_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v_a_859_);
v___x_864_ = v_reuseFailAlloc_865_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
return v___x_864_;
}
}
}
}
else
{
lean_object* v_a_867_; lean_object* v___x_869_; uint8_t v_isShared_870_; uint8_t v_isSharedCheck_874_; 
lean_dec(v_a_832_);
lean_dec(v_a_823_);
lean_dec(v_fvarId_820_);
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_867_ = lean_ctor_get(v___x_834_, 0);
v_isSharedCheck_874_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_874_ == 0)
{
v___x_869_ = v___x_834_;
v_isShared_870_ = v_isSharedCheck_874_;
goto v_resetjp_868_;
}
else
{
lean_inc(v_a_867_);
lean_dec(v___x_834_);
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
lean_object* v_a_875_; lean_object* v___x_877_; uint8_t v_isShared_878_; uint8_t v_isSharedCheck_882_; 
lean_dec_ref_known(v___x_828_, 2);
lean_dec(v_a_823_);
lean_dec(v_fvarId_820_);
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_875_ = lean_ctor_get(v___x_831_, 0);
v_isSharedCheck_882_ = !lean_is_exclusive(v___x_831_);
if (v_isSharedCheck_882_ == 0)
{
v___x_877_ = v___x_831_;
v_isShared_878_ = v_isSharedCheck_882_;
goto v_resetjp_876_;
}
else
{
lean_inc(v_a_875_);
lean_dec(v___x_831_);
v___x_877_ = lean_box(0);
v_isShared_878_ = v_isSharedCheck_882_;
goto v_resetjp_876_;
}
v_resetjp_876_:
{
lean_object* v___x_880_; 
if (v_isShared_878_ == 0)
{
v___x_880_ = v___x_877_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v_a_875_);
v___x_880_ = v_reuseFailAlloc_881_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
return v___x_880_;
}
}
}
}
else
{
lean_object* v_a_883_; lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_890_; 
lean_dec_ref_known(v___x_828_, 2);
lean_dec(v_a_823_);
lean_dec(v_fvarId_820_);
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_883_ = lean_ctor_get(v___x_829_, 0);
v_isSharedCheck_890_ = !lean_is_exclusive(v___x_829_);
if (v_isSharedCheck_890_ == 0)
{
v___x_885_ = v___x_829_;
v_isShared_886_ = v_isSharedCheck_890_;
goto v_resetjp_884_;
}
else
{
lean_inc(v_a_883_);
lean_dec(v___x_829_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_890_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v___x_888_; 
if (v_isShared_886_ == 0)
{
v___x_888_ = v___x_885_;
goto v_reusejp_887_;
}
else
{
lean_object* v_reuseFailAlloc_889_; 
v_reuseFailAlloc_889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_889_, 0, v_a_883_);
v___x_888_ = v_reuseFailAlloc_889_;
goto v_reusejp_887_;
}
v_reusejp_887_:
{
return v___x_888_;
}
}
}
}
else
{
lean_object* v_a_891_; lean_object* v___x_893_; uint8_t v_isShared_894_; uint8_t v_isSharedCheck_898_; 
lean_dec(v_a_823_);
lean_dec(v_fvarId_820_);
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_891_ = lean_ctor_get(v___x_824_, 0);
v_isSharedCheck_898_ = !lean_is_exclusive(v___x_824_);
if (v_isSharedCheck_898_ == 0)
{
v___x_893_ = v___x_824_;
v_isShared_894_ = v_isSharedCheck_898_;
goto v_resetjp_892_;
}
else
{
lean_inc(v_a_891_);
lean_dec(v___x_824_);
v___x_893_ = lean_box(0);
v_isShared_894_ = v_isSharedCheck_898_;
goto v_resetjp_892_;
}
v_resetjp_892_:
{
lean_object* v___x_896_; 
if (v_isShared_894_ == 0)
{
v___x_896_ = v___x_893_;
goto v_reusejp_895_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v_a_891_);
v___x_896_ = v_reuseFailAlloc_897_;
goto v_reusejp_895_;
}
v_reusejp_895_:
{
return v___x_896_;
}
}
}
}
else
{
lean_object* v_a_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_906_; 
lean_dec(v_fvarId_820_);
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_899_ = lean_ctor_get(v___x_822_, 0);
v_isSharedCheck_906_ = !lean_is_exclusive(v___x_822_);
if (v_isSharedCheck_906_ == 0)
{
v___x_901_ = v___x_822_;
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_a_899_);
lean_dec(v___x_822_);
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
else
{
lean_dec(v_a_812_);
v_a_799_ = v_snd_793_;
goto v___jp_798_;
}
}
}
else
{
lean_object* v_a_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_962_; 
lean_del_object(v___x_795_);
lean_dec(v_snd_793_);
v_a_955_ = lean_ctor_get(v___x_811_, 0);
v_isSharedCheck_962_ = !lean_is_exclusive(v___x_811_);
if (v_isSharedCheck_962_ == 0)
{
v___x_957_ = v___x_811_;
v_isShared_958_ = v_isSharedCheck_962_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_a_955_);
lean_dec(v___x_811_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_962_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v___x_960_; 
if (v_isShared_958_ == 0)
{
v___x_960_ = v___x_957_;
goto v_reusejp_959_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_a_955_);
v___x_960_ = v_reuseFailAlloc_961_;
goto v_reusejp_959_;
}
v_reusejp_959_:
{
return v___x_960_;
}
}
}
}
else
{
v_a_799_ = v_snd_793_;
goto v___jp_798_;
}
}
else
{
v_a_799_ = v_snd_793_;
goto v___jp_798_;
}
}
else
{
v_a_799_ = v_snd_793_;
goto v___jp_798_;
}
v___jp_798_:
{
lean_object* v___x_801_; 
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 1, v_a_799_);
lean_ctor_set(v___x_795_, 0, v___x_797_);
v___x_801_ = v___x_795_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v___x_797_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v_a_799_);
v___x_801_ = v_reuseFailAlloc_805_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
size_t v___x_802_; size_t v___x_803_; 
v___x_802_ = ((size_t)1ULL);
v___x_803_ = lean_usize_add(v_i_782_, v___x_802_);
v_i_782_ = v___x_803_;
v_b_783_ = v___x_801_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16___boxed(lean_object* v_as_965_, lean_object* v_sz_966_, lean_object* v_i_967_, lean_object* v_b_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_){
_start:
{
size_t v_sz_boxed_976_; size_t v_i_boxed_977_; lean_object* v_res_978_; 
v_sz_boxed_976_ = lean_unbox_usize(v_sz_966_);
lean_dec(v_sz_966_);
v_i_boxed_977_ = lean_unbox_usize(v_i_967_);
lean_dec(v_i_967_);
v_res_978_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16(v_as_965_, v_sz_boxed_976_, v_i_boxed_977_, v_b_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_);
lean_dec(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec(v___y_972_);
lean_dec_ref(v___y_971_);
lean_dec(v___y_970_);
lean_dec_ref(v___y_969_);
lean_dec_ref(v_as_965_);
return v_res_978_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14(lean_object* v_as_979_, size_t v_sz_980_, size_t v_i_981_, lean_object* v_b_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_){
_start:
{
uint8_t v___x_990_; 
v___x_990_ = lean_usize_dec_lt(v_i_981_, v_sz_980_);
if (v___x_990_ == 0)
{
lean_object* v___x_991_; 
v___x_991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_991_, 0, v_b_982_);
return v___x_991_;
}
else
{
lean_object* v_snd_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_1162_; 
v_snd_992_ = lean_ctor_get(v_b_982_, 1);
v_isSharedCheck_1162_ = !lean_is_exclusive(v_b_982_);
if (v_isSharedCheck_1162_ == 0)
{
lean_object* v_unused_1163_; 
v_unused_1163_ = lean_ctor_get(v_b_982_, 0);
lean_dec(v_unused_1163_);
v___x_994_ = v_b_982_;
v_isShared_995_ = v_isSharedCheck_1162_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_snd_992_);
lean_dec(v_b_982_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_1162_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
lean_object* v___x_996_; lean_object* v_a_998_; lean_object* v_a_1005_; 
v___x_996_ = lean_box(0);
v_a_1005_ = lean_array_uget_borrowed(v_as_979_, v_i_981_);
if (!lean_is_scalar(v_a_1005_))
{
lean_object* v_val_1006_; uint8_t v___x_1007_; 
v_val_1006_ = lean_ctor_get(v_a_1005_, 0);
v___x_1007_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1006_);
if (v___x_1007_ == 0)
{
uint8_t v___x_1008_; 
v___x_1008_ = l_Lean_LocalDecl_isLet(v_val_1006_, v___x_1007_);
if (v___x_1008_ == 0)
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = l_Lean_LocalDecl_type(v_val_1006_);
v___x_1010_ = l_Lean_Meta_Sym_instantiateMVarsS(v___x_1009_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
if (lean_ptr_tag(v___x_1010_) == 0)
{
lean_object* v_a_1011_; lean_object* v___y_1013_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; 
v_a_1011_ = lean_ctor_get(v___x_1010_, 0);
lean_inc(v_a_1011_);
lean_dec_ref_known(v___x_1010_, 1);
if (lean_obj_tag(v_a_1011_) == 3)
{
lean_object* v_u_1106_; 
v_u_1106_ = lean_ctor_get(v_a_1011_, 0);
if (lean_obj_tag(v_u_1106_) == 1)
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; 
lean_inc_ref(v_u_1106_);
lean_dec_ref_known(v_a_1011_, 1);
v___x_1107_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_1108_ = lean_box(0);
v___x_1109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1109_, 0, v_u_1106_);
lean_ctor_set(v___x_1109_, 1, v___x_1108_);
v___x_1110_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_1107_, v___x_1109_, v___y_984_);
if (lean_ptr_tag(v___x_1110_) == 0)
{
lean_object* v_a_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v_a_1111_ = lean_ctor_get(v___x_1110_, 0);
lean_inc(v_a_1111_);
lean_dec_ref_known(v___x_1110_, 1);
lean_inc(v_val_1006_);
v___x_1112_ = l_Lean_LocalDecl_toExpr(v_val_1006_);
v___x_1113_ = l_Lean_Meta_Sym_shareCommonInc(v___x_1112_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
if (lean_ptr_tag(v___x_1113_) == 0)
{
lean_object* v_a_1114_; lean_object* v___x_1115_; 
v_a_1114_ = lean_ctor_get(v___x_1113_, 0);
lean_inc(v_a_1114_);
lean_dec_ref_known(v___x_1113_, 1);
v___x_1115_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_1111_, v_a_1114_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
if (lean_ptr_tag(v___x_1115_) == 0)
{
lean_object* v_a_1116_; lean_object* v___x_1117_; 
v_a_1116_ = lean_ctor_get(v___x_1115_, 0);
lean_inc(v_a_1116_);
lean_dec_ref_known(v___x_1115_, 1);
v___x_1117_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_1116_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
if (lean_ptr_tag(v___x_1117_) == 0)
{
lean_object* v_a_1118_; 
v_a_1118_ = lean_ctor_get(v___x_1117_, 0);
lean_inc(v_a_1118_);
lean_dec_ref_known(v___x_1117_, 1);
if (!lean_is_scalar(v_a_1118_))
{
lean_dec_ref_known(v_a_1118_, 1);
v_a_998_ = v_snd_992_;
goto v___jp_997_;
}
else
{
lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; 
v___x_1119_ = l_Lean_LocalDecl_fvarId(v_val_1006_);
v___x_1120_ = lean_box(0);
v___x_1121_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_992_, v___x_1119_, v___x_1120_);
v_a_998_ = v___x_1121_;
goto v___jp_997_;
}
}
else
{
lean_object* v_a_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1129_; 
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1122_ = lean_ctor_get(v___x_1117_, 0);
v_isSharedCheck_1129_ = !lean_is_exclusive(v___x_1117_);
if (v_isSharedCheck_1129_ == 0)
{
v___x_1124_ = v___x_1117_;
v_isShared_1125_ = v_isSharedCheck_1129_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_a_1122_);
lean_dec(v___x_1117_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1129_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v___x_1127_; 
if (v_isShared_1125_ == 0)
{
v___x_1127_ = v___x_1124_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1128_; 
v_reuseFailAlloc_1128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1128_, 0, v_a_1122_);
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
else
{
lean_object* v_a_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1137_; 
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1130_ = lean_ctor_get(v___x_1115_, 0);
v_isSharedCheck_1137_ = !lean_is_exclusive(v___x_1115_);
if (v_isSharedCheck_1137_ == 0)
{
v___x_1132_ = v___x_1115_;
v_isShared_1133_ = v_isSharedCheck_1137_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_a_1130_);
lean_dec(v___x_1115_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1137_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v___x_1135_; 
if (v_isShared_1133_ == 0)
{
v___x_1135_ = v___x_1132_;
goto v_reusejp_1134_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v_a_1130_);
v___x_1135_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1134_;
}
v_reusejp_1134_:
{
return v___x_1135_;
}
}
}
}
else
{
lean_object* v_a_1138_; lean_object* v___x_1140_; uint8_t v_isShared_1141_; uint8_t v_isSharedCheck_1145_; 
lean_dec(v_a_1111_);
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1138_ = lean_ctor_get(v___x_1113_, 0);
v_isSharedCheck_1145_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1145_ == 0)
{
v___x_1140_ = v___x_1113_;
v_isShared_1141_ = v_isSharedCheck_1145_;
goto v_resetjp_1139_;
}
else
{
lean_inc(v_a_1138_);
lean_dec(v___x_1113_);
v___x_1140_ = lean_box(0);
v_isShared_1141_ = v_isSharedCheck_1145_;
goto v_resetjp_1139_;
}
v_resetjp_1139_:
{
lean_object* v___x_1143_; 
if (v_isShared_1141_ == 0)
{
v___x_1143_ = v___x_1140_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v_a_1138_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
return v___x_1143_;
}
}
}
}
else
{
lean_object* v_a_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1153_; 
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1146_ = lean_ctor_get(v___x_1110_, 0);
v_isSharedCheck_1153_ = !lean_is_exclusive(v___x_1110_);
if (v_isSharedCheck_1153_ == 0)
{
v___x_1148_ = v___x_1110_;
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_a_1146_);
lean_dec(v___x_1110_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v___x_1151_; 
if (v_isShared_1149_ == 0)
{
v___x_1151_ = v___x_1148_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v_a_1146_);
v___x_1151_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
return v___x_1151_;
}
}
}
}
else
{
v___y_1013_ = v___y_983_;
v___y_1014_ = v___y_984_;
v___y_1015_ = v___y_985_;
v___y_1016_ = v___y_986_;
v___y_1017_ = v___y_987_;
v___y_1018_ = v___y_988_;
goto v___jp_1012_;
}
}
else
{
v___y_1013_ = v___y_983_;
v___y_1014_ = v___y_984_;
v___y_1015_ = v___y_985_;
v___y_1016_ = v___y_986_;
v___y_1017_ = v___y_987_;
v___y_1018_ = v___y_988_;
goto v___jp_1012_;
}
v___jp_1012_:
{
if (lean_obj_tag(v_a_1011_) == 1)
{
lean_object* v_fvarId_1019_; uint8_t v___x_1020_; 
v_fvarId_1019_ = lean_ctor_get(v_a_1011_, 0);
lean_inc(v_fvarId_1019_);
lean_dec_ref_known(v_a_1011_, 1);
v___x_1020_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_992_, v_fvarId_1019_);
if (v___x_1020_ == 0)
{
lean_dec(v_fvarId_1019_);
v_a_998_ = v_snd_992_;
goto v___jp_997_;
}
else
{
lean_object* v___x_1021_; 
lean_inc(v_fvarId_1019_);
v___x_1021_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_1019_, v___y_1014_);
if (lean_ptr_tag(v___x_1021_) == 0)
{
lean_object* v_a_1022_; lean_object* v___x_1023_; 
v_a_1022_ = lean_ctor_get(v___x_1021_, 0);
lean_inc_n(v_a_1022_, 2);
lean_dec_ref_known(v___x_1021_, 1);
v___x_1023_ = l_Lean_Meta_Sym_getLevel___redArg(v_a_1022_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
if (lean_ptr_tag(v___x_1023_) == 0)
{
lean_object* v_a_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; 
v_a_1024_ = lean_ctor_get(v___x_1023_, 0);
lean_inc(v_a_1024_);
lean_dec_ref_known(v___x_1023_, 1);
v___x_1025_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_1026_ = lean_box(0);
v___x_1027_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1027_, 0, v_a_1024_);
lean_ctor_set(v___x_1027_, 1, v___x_1026_);
lean_inc_ref(v___x_1027_);
v___x_1028_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_1025_, v___x_1027_, v___y_1014_);
if (lean_ptr_tag(v___x_1028_) == 0)
{
lean_object* v_a_1029_; lean_object* v___x_1030_; 
v_a_1029_ = lean_ctor_get(v___x_1028_, 0);
lean_inc(v_a_1029_);
lean_dec_ref_known(v___x_1028_, 1);
lean_inc(v_a_1022_);
v___x_1030_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_1029_, v_a_1022_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
if (lean_ptr_tag(v___x_1030_) == 0)
{
lean_object* v_a_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; 
v_a_1031_ = lean_ctor_get(v___x_1030_, 0);
lean_inc(v_a_1031_);
lean_dec_ref_known(v___x_1030_, 1);
v___x_1032_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
v___x_1033_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_1032_, v___x_1027_, v___y_1014_);
if (lean_ptr_tag(v___x_1033_) == 0)
{
lean_object* v_a_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; 
v_a_1034_ = lean_ctor_get(v___x_1033_, 0);
lean_inc(v_a_1034_);
lean_dec_ref_known(v___x_1033_, 1);
lean_inc(v_val_1006_);
v___x_1035_ = l_Lean_LocalDecl_toExpr(v_val_1006_);
v___x_1036_ = l_Lean_Meta_Sym_shareCommonInc(v___x_1035_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
if (lean_ptr_tag(v___x_1036_) == 0)
{
lean_object* v_a_1037_; lean_object* v___x_1038_; 
v_a_1037_ = lean_ctor_get(v___x_1036_, 0);
lean_inc(v_a_1037_);
lean_dec_ref_known(v___x_1036_, 1);
v___x_1038_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v_a_1034_, v_a_1022_, v_a_1037_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
if (lean_ptr_tag(v___x_1038_) == 0)
{
lean_object* v_a_1039_; lean_object* v___x_1040_; 
v_a_1039_ = lean_ctor_get(v___x_1038_, 0);
lean_inc(v_a_1039_);
lean_dec_ref_known(v___x_1038_, 1);
v___x_1040_ = l_Lean_Meta_Sym_registerInstance___redArg(v_a_1031_, v_a_1039_, v___y_1014_);
if (lean_ptr_tag(v___x_1040_) == 0)
{
lean_object* v___x_1041_; 
lean_dec_ref_known(v___x_1040_, 1);
v___x_1041_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_992_, v_fvarId_1019_);
lean_dec(v_fvarId_1019_);
v_a_998_ = v___x_1041_;
goto v___jp_997_;
}
else
{
lean_object* v_a_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1049_; 
lean_dec(v_fvarId_1019_);
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1042_ = lean_ctor_get(v___x_1040_, 0);
v_isSharedCheck_1049_ = !lean_is_exclusive(v___x_1040_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_1044_ = v___x_1040_;
v_isShared_1045_ = v_isSharedCheck_1049_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_a_1042_);
lean_dec(v___x_1040_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1049_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v___x_1047_; 
if (v_isShared_1045_ == 0)
{
v___x_1047_ = v___x_1044_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v_a_1042_);
v___x_1047_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
return v___x_1047_;
}
}
}
}
else
{
lean_object* v_a_1050_; lean_object* v___x_1052_; uint8_t v_isShared_1053_; uint8_t v_isSharedCheck_1057_; 
lean_dec(v_a_1031_);
lean_dec(v_fvarId_1019_);
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1050_ = lean_ctor_get(v___x_1038_, 0);
v_isSharedCheck_1057_ = !lean_is_exclusive(v___x_1038_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1052_ = v___x_1038_;
v_isShared_1053_ = v_isSharedCheck_1057_;
goto v_resetjp_1051_;
}
else
{
lean_inc(v_a_1050_);
lean_dec(v___x_1038_);
v___x_1052_ = lean_box(0);
v_isShared_1053_ = v_isSharedCheck_1057_;
goto v_resetjp_1051_;
}
v_resetjp_1051_:
{
lean_object* v___x_1055_; 
if (v_isShared_1053_ == 0)
{
v___x_1055_ = v___x_1052_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_a_1050_);
v___x_1055_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
return v___x_1055_;
}
}
}
}
else
{
lean_object* v_a_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1065_; 
lean_dec(v_a_1034_);
lean_dec(v_a_1031_);
lean_dec(v_a_1022_);
lean_dec(v_fvarId_1019_);
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1058_ = lean_ctor_get(v___x_1036_, 0);
v_isSharedCheck_1065_ = !lean_is_exclusive(v___x_1036_);
if (v_isSharedCheck_1065_ == 0)
{
v___x_1060_ = v___x_1036_;
v_isShared_1061_ = v_isSharedCheck_1065_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_a_1058_);
lean_dec(v___x_1036_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1065_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
lean_object* v___x_1063_; 
if (v_isShared_1061_ == 0)
{
v___x_1063_ = v___x_1060_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1064_; 
v_reuseFailAlloc_1064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1064_, 0, v_a_1058_);
v___x_1063_ = v_reuseFailAlloc_1064_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
return v___x_1063_;
}
}
}
}
else
{
lean_object* v_a_1066_; lean_object* v___x_1068_; uint8_t v_isShared_1069_; uint8_t v_isSharedCheck_1073_; 
lean_dec(v_a_1031_);
lean_dec(v_a_1022_);
lean_dec(v_fvarId_1019_);
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1066_ = lean_ctor_get(v___x_1033_, 0);
v_isSharedCheck_1073_ = !lean_is_exclusive(v___x_1033_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1068_ = v___x_1033_;
v_isShared_1069_ = v_isSharedCheck_1073_;
goto v_resetjp_1067_;
}
else
{
lean_inc(v_a_1066_);
lean_dec(v___x_1033_);
v___x_1068_ = lean_box(0);
v_isShared_1069_ = v_isSharedCheck_1073_;
goto v_resetjp_1067_;
}
v_resetjp_1067_:
{
lean_object* v___x_1071_; 
if (v_isShared_1069_ == 0)
{
v___x_1071_ = v___x_1068_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v_a_1066_);
v___x_1071_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
return v___x_1071_;
}
}
}
}
else
{
lean_object* v_a_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1081_; 
lean_dec_ref_known(v___x_1027_, 2);
lean_dec(v_a_1022_);
lean_dec(v_fvarId_1019_);
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1074_ = lean_ctor_get(v___x_1030_, 0);
v_isSharedCheck_1081_ = !lean_is_exclusive(v___x_1030_);
if (v_isSharedCheck_1081_ == 0)
{
v___x_1076_ = v___x_1030_;
v_isShared_1077_ = v_isSharedCheck_1081_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_a_1074_);
lean_dec(v___x_1030_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1081_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___x_1079_; 
if (v_isShared_1077_ == 0)
{
v___x_1079_ = v___x_1076_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v_a_1074_);
v___x_1079_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
return v___x_1079_;
}
}
}
}
else
{
lean_object* v_a_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1089_; 
lean_dec_ref_known(v___x_1027_, 2);
lean_dec(v_a_1022_);
lean_dec(v_fvarId_1019_);
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1082_ = lean_ctor_get(v___x_1028_, 0);
v_isSharedCheck_1089_ = !lean_is_exclusive(v___x_1028_);
if (v_isSharedCheck_1089_ == 0)
{
v___x_1084_ = v___x_1028_;
v_isShared_1085_ = v_isSharedCheck_1089_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_a_1082_);
lean_dec(v___x_1028_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1089_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
lean_object* v___x_1087_; 
if (v_isShared_1085_ == 0)
{
v___x_1087_ = v___x_1084_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v_a_1082_);
v___x_1087_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
return v___x_1087_;
}
}
}
}
else
{
lean_object* v_a_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1097_; 
lean_dec(v_a_1022_);
lean_dec(v_fvarId_1019_);
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1090_ = lean_ctor_get(v___x_1023_, 0);
v_isSharedCheck_1097_ = !lean_is_exclusive(v___x_1023_);
if (v_isSharedCheck_1097_ == 0)
{
v___x_1092_ = v___x_1023_;
v_isShared_1093_ = v_isSharedCheck_1097_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_a_1090_);
lean_dec(v___x_1023_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1097_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
lean_object* v___x_1095_; 
if (v_isShared_1093_ == 0)
{
v___x_1095_ = v___x_1092_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v_a_1090_);
v___x_1095_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
return v___x_1095_;
}
}
}
}
else
{
lean_object* v_a_1098_; lean_object* v___x_1100_; uint8_t v_isShared_1101_; uint8_t v_isSharedCheck_1105_; 
lean_dec(v_fvarId_1019_);
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1098_ = lean_ctor_get(v___x_1021_, 0);
v_isSharedCheck_1105_ = !lean_is_exclusive(v___x_1021_);
if (v_isSharedCheck_1105_ == 0)
{
v___x_1100_ = v___x_1021_;
v_isShared_1101_ = v_isSharedCheck_1105_;
goto v_resetjp_1099_;
}
else
{
lean_inc(v_a_1098_);
lean_dec(v___x_1021_);
v___x_1100_ = lean_box(0);
v_isShared_1101_ = v_isSharedCheck_1105_;
goto v_resetjp_1099_;
}
v_resetjp_1099_:
{
lean_object* v___x_1103_; 
if (v_isShared_1101_ == 0)
{
v___x_1103_ = v___x_1100_;
goto v_reusejp_1102_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v_a_1098_);
v___x_1103_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1102_;
}
v_reusejp_1102_:
{
return v___x_1103_;
}
}
}
}
}
else
{
lean_dec(v_a_1011_);
v_a_998_ = v_snd_992_;
goto v___jp_997_;
}
}
}
else
{
lean_object* v_a_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1161_; 
lean_del_object(v___x_994_);
lean_dec(v_snd_992_);
v_a_1154_ = lean_ctor_get(v___x_1010_, 0);
v_isSharedCheck_1161_ = !lean_is_exclusive(v___x_1010_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1156_ = v___x_1010_;
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_a_1154_);
lean_dec(v___x_1010_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1159_; 
if (v_isShared_1157_ == 0)
{
v___x_1159_ = v___x_1156_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v_a_1154_);
v___x_1159_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
return v___x_1159_;
}
}
}
}
else
{
v_a_998_ = v_snd_992_;
goto v___jp_997_;
}
}
else
{
v_a_998_ = v_snd_992_;
goto v___jp_997_;
}
}
else
{
v_a_998_ = v_snd_992_;
goto v___jp_997_;
}
v___jp_997_:
{
lean_object* v___x_1000_; 
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v_a_998_);
lean_ctor_set(v___x_994_, 0, v___x_996_);
v___x_1000_ = v___x_994_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v___x_996_);
lean_ctor_set(v_reuseFailAlloc_1004_, 1, v_a_998_);
v___x_1000_ = v_reuseFailAlloc_1004_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
size_t v___x_1001_; size_t v___x_1002_; lean_object* v___x_1003_; 
v___x_1001_ = ((size_t)1ULL);
v___x_1002_ = lean_usize_add(v_i_981_, v___x_1001_);
v___x_1003_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16(v_as_979_, v_sz_980_, v___x_1002_, v___x_1000_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
return v___x_1003_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14___boxed(lean_object* v_as_1164_, lean_object* v_sz_1165_, lean_object* v_i_1166_, lean_object* v_b_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_){
_start:
{
size_t v_sz_boxed_1175_; size_t v_i_boxed_1176_; lean_object* v_res_1177_; 
v_sz_boxed_1175_ = lean_unbox_usize(v_sz_1165_);
lean_dec(v_sz_1165_);
v_i_boxed_1176_ = lean_unbox_usize(v_i_1166_);
lean_dec(v_i_1166_);
v_res_1177_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14(v_as_1164_, v_sz_boxed_1175_, v_i_boxed_1176_, v_b_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
lean_dec(v___y_1173_);
lean_dec_ref(v___y_1172_);
lean_dec(v___y_1171_);
lean_dec_ref(v___y_1170_);
lean_dec(v___y_1169_);
lean_dec_ref(v___y_1168_);
lean_dec_ref(v_as_1164_);
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(lean_object* v_init_1178_, lean_object* v_n_1179_, lean_object* v_b_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_){
_start:
{
if (lean_ptr_tag(v_n_1179_) == 0)
{
lean_object* v_cs_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; size_t v_sz_1191_; size_t v___x_1192_; lean_object* v___x_1193_; 
v_cs_1188_ = lean_ctor_get(v_n_1179_, 0);
v___x_1189_ = lean_box(0);
v___x_1190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1190_, 0, v___x_1189_);
lean_ctor_set(v___x_1190_, 1, v_b_1180_);
v_sz_1191_ = lean_array_size(v_cs_1188_);
v___x_1192_ = ((size_t)0ULL);
v___x_1193_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13(v_init_1178_, v_cs_1188_, v_sz_1191_, v___x_1192_, v___x_1190_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_);
if (lean_ptr_tag(v___x_1193_) == 0)
{
lean_object* v_a_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1208_; 
v_a_1194_ = lean_ctor_get(v___x_1193_, 0);
v_isSharedCheck_1208_ = !lean_is_exclusive(v___x_1193_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1196_ = v___x_1193_;
v_isShared_1197_ = v_isSharedCheck_1208_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_a_1194_);
lean_dec(v___x_1193_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1208_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v_fst_1198_; 
v_fst_1198_ = lean_ctor_get(v_a_1194_, 0);
if (!lean_is_scalar(v_fst_1198_))
{
lean_object* v_val_1204_; lean_object* v___x_1206_; 
lean_inc_ref(v_fst_1198_);
lean_dec(v_a_1194_);
v_val_1204_ = lean_ctor_get(v_fst_1198_, 0);
lean_inc(v_val_1204_);
lean_dec_ref_known(v_fst_1198_, 1);
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 0, v_val_1204_);
v___x_1206_ = v___x_1196_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_val_1204_);
v___x_1206_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
return v___x_1206_;
}
}
else
{
lean_object* v_snd_1199_; lean_object* v___x_1200_; lean_object* v___x_1202_; 
v_snd_1199_ = lean_ctor_get(v_a_1194_, 1);
lean_inc(v_snd_1199_);
lean_dec(v_a_1194_);
v___x_1200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1200_, 0, v_snd_1199_);
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 0, v___x_1200_);
v___x_1202_ = v___x_1196_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1203_; 
v_reuseFailAlloc_1203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1203_, 0, v___x_1200_);
v___x_1202_ = v_reuseFailAlloc_1203_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
return v___x_1202_;
}
}
}
}
else
{
lean_object* v_a_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1216_; 
v_a_1209_ = lean_ctor_get(v___x_1193_, 0);
v_isSharedCheck_1216_ = !lean_is_exclusive(v___x_1193_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1211_ = v___x_1193_;
v_isShared_1212_ = v_isSharedCheck_1216_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_a_1209_);
lean_dec(v___x_1193_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1216_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1214_; 
if (v_isShared_1212_ == 0)
{
v___x_1214_ = v___x_1211_;
goto v_reusejp_1213_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v_a_1209_);
v___x_1214_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1213_;
}
v_reusejp_1213_:
{
return v___x_1214_;
}
}
}
}
else
{
lean_object* v_vs_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; size_t v_sz_1220_; size_t v___x_1221_; lean_object* v___x_1222_; 
v_vs_1217_ = lean_ctor_get(v_n_1179_, 0);
v___x_1218_ = lean_box(0);
v___x_1219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1219_, 0, v___x_1218_);
lean_ctor_set(v___x_1219_, 1, v_b_1180_);
v_sz_1220_ = lean_array_size(v_vs_1217_);
v___x_1221_ = ((size_t)0ULL);
v___x_1222_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14(v_vs_1217_, v_sz_1220_, v___x_1221_, v___x_1219_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_);
if (lean_ptr_tag(v___x_1222_) == 0)
{
lean_object* v_a_1223_; lean_object* v___x_1225_; uint8_t v_isShared_1226_; uint8_t v_isSharedCheck_1237_; 
v_a_1223_ = lean_ctor_get(v___x_1222_, 0);
v_isSharedCheck_1237_ = !lean_is_exclusive(v___x_1222_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1225_ = v___x_1222_;
v_isShared_1226_ = v_isSharedCheck_1237_;
goto v_resetjp_1224_;
}
else
{
lean_inc(v_a_1223_);
lean_dec(v___x_1222_);
v___x_1225_ = lean_box(0);
v_isShared_1226_ = v_isSharedCheck_1237_;
goto v_resetjp_1224_;
}
v_resetjp_1224_:
{
lean_object* v_fst_1227_; 
v_fst_1227_ = lean_ctor_get(v_a_1223_, 0);
if (!lean_is_scalar(v_fst_1227_))
{
lean_object* v_val_1233_; lean_object* v___x_1235_; 
lean_inc_ref(v_fst_1227_);
lean_dec(v_a_1223_);
v_val_1233_ = lean_ctor_get(v_fst_1227_, 0);
lean_inc(v_val_1233_);
lean_dec_ref_known(v_fst_1227_, 1);
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 0, v_val_1233_);
v___x_1235_ = v___x_1225_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_val_1233_);
v___x_1235_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
return v___x_1235_;
}
}
else
{
lean_object* v_snd_1228_; lean_object* v___x_1229_; lean_object* v___x_1231_; 
v_snd_1228_ = lean_ctor_get(v_a_1223_, 1);
lean_inc(v_snd_1228_);
lean_dec(v_a_1223_);
v___x_1229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1229_, 0, v_snd_1228_);
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 0, v___x_1229_);
v___x_1231_ = v___x_1225_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v___x_1229_);
v___x_1231_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
return v___x_1231_;
}
}
}
}
else
{
lean_object* v_a_1238_; lean_object* v___x_1240_; uint8_t v_isShared_1241_; uint8_t v_isSharedCheck_1245_; 
v_a_1238_ = lean_ctor_get(v___x_1222_, 0);
v_isSharedCheck_1245_ = !lean_is_exclusive(v___x_1222_);
if (v_isSharedCheck_1245_ == 0)
{
v___x_1240_ = v___x_1222_;
v_isShared_1241_ = v_isSharedCheck_1245_;
goto v_resetjp_1239_;
}
else
{
lean_inc(v_a_1238_);
lean_dec(v___x_1222_);
v___x_1240_ = lean_box(0);
v_isShared_1241_ = v_isSharedCheck_1245_;
goto v_resetjp_1239_;
}
v_resetjp_1239_:
{
lean_object* v___x_1243_; 
if (v_isShared_1241_ == 0)
{
v___x_1243_ = v___x_1240_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v_a_1238_);
v___x_1243_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
return v___x_1243_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13(lean_object* v_init_1246_, lean_object* v_as_1247_, size_t v_sz_1248_, size_t v_i_1249_, lean_object* v_b_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_){
_start:
{
uint8_t v___x_1258_; 
v___x_1258_ = lean_usize_dec_lt(v_i_1249_, v_sz_1248_);
if (v___x_1258_ == 0)
{
lean_object* v___x_1259_; 
v___x_1259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1259_, 0, v_b_1250_);
return v___x_1259_;
}
else
{
lean_object* v_snd_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1294_; 
v_snd_1260_ = lean_ctor_get(v_b_1250_, 1);
v_isSharedCheck_1294_ = !lean_is_exclusive(v_b_1250_);
if (v_isSharedCheck_1294_ == 0)
{
lean_object* v_unused_1295_; 
v_unused_1295_ = lean_ctor_get(v_b_1250_, 0);
lean_dec(v_unused_1295_);
v___x_1262_ = v_b_1250_;
v_isShared_1263_ = v_isSharedCheck_1294_;
goto v_resetjp_1261_;
}
else
{
lean_inc(v_snd_1260_);
lean_dec(v_b_1250_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1294_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v___x_1264_; lean_object* v_a_1265_; lean_object* v___x_1266_; 
v___x_1264_ = lean_box(0);
v_a_1265_ = lean_array_uget_borrowed(v_as_1247_, v_i_1249_);
lean_inc(v_snd_1260_);
v___x_1266_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(v_init_1246_, v_a_1265_, v_snd_1260_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_, v___y_1256_);
if (lean_ptr_tag(v___x_1266_) == 0)
{
lean_object* v_a_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1285_; 
v_a_1267_ = lean_ctor_get(v___x_1266_, 0);
v_isSharedCheck_1285_ = !lean_is_exclusive(v___x_1266_);
if (v_isSharedCheck_1285_ == 0)
{
v___x_1269_ = v___x_1266_;
v_isShared_1270_ = v_isSharedCheck_1285_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_a_1267_);
lean_dec(v___x_1266_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1285_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
if (lean_obj_tag(v_a_1267_) == 0)
{
lean_object* v___x_1271_; lean_object* v___x_1273_; 
v___x_1271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1271_, 0, v_a_1267_);
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 0, v___x_1271_);
v___x_1273_ = v___x_1262_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v___x_1271_);
lean_ctor_set(v_reuseFailAlloc_1277_, 1, v_snd_1260_);
v___x_1273_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
lean_object* v___x_1275_; 
if (v_isShared_1270_ == 0)
{
lean_ctor_set(v___x_1269_, 0, v___x_1273_);
v___x_1275_ = v___x_1269_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v___x_1273_);
v___x_1275_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
return v___x_1275_;
}
}
}
else
{
lean_object* v_a_1278_; lean_object* v___x_1280_; 
lean_del_object(v___x_1269_);
lean_dec(v_snd_1260_);
v_a_1278_ = lean_ctor_get(v_a_1267_, 0);
lean_inc(v_a_1278_);
lean_dec_ref_known(v_a_1267_, 1);
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 1, v_a_1278_);
lean_ctor_set(v___x_1262_, 0, v___x_1264_);
v___x_1280_ = v___x_1262_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1264_);
lean_ctor_set(v_reuseFailAlloc_1284_, 1, v_a_1278_);
v___x_1280_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
size_t v___x_1281_; size_t v___x_1282_; 
v___x_1281_ = ((size_t)1ULL);
v___x_1282_ = lean_usize_add(v_i_1249_, v___x_1281_);
v_i_1249_ = v___x_1282_;
v_b_1250_ = v___x_1280_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1293_; 
lean_del_object(v___x_1262_);
lean_dec(v_snd_1260_);
v_a_1286_ = lean_ctor_get(v___x_1266_, 0);
v_isSharedCheck_1293_ = !lean_is_exclusive(v___x_1266_);
if (v_isSharedCheck_1293_ == 0)
{
v___x_1288_ = v___x_1266_;
v_isShared_1289_ = v_isSharedCheck_1293_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_a_1286_);
lean_dec(v___x_1266_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1293_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
lean_object* v___x_1291_; 
if (v_isShared_1289_ == 0)
{
v___x_1291_ = v___x_1288_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v_a_1286_);
v___x_1291_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
return v___x_1291_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13___boxed(lean_object* v_init_1296_, lean_object* v_as_1297_, lean_object* v_sz_1298_, lean_object* v_i_1299_, lean_object* v_b_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
size_t v_sz_boxed_1308_; size_t v_i_boxed_1309_; lean_object* v_res_1310_; 
v_sz_boxed_1308_ = lean_unbox_usize(v_sz_1298_);
lean_dec(v_sz_1298_);
v_i_boxed_1309_ = lean_unbox_usize(v_i_1299_);
lean_dec(v_i_1299_);
v_res_1310_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13(v_init_1296_, v_as_1297_, v_sz_boxed_1308_, v_i_boxed_1309_, v_b_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_);
lean_dec(v___y_1306_);
lean_dec_ref(v___y_1305_);
lean_dec(v___y_1304_);
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1301_);
lean_dec_ref(v_as_1297_);
lean_dec_ref(v_init_1296_);
return v_res_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10___boxed(lean_object* v_init_1311_, lean_object* v_n_1312_, lean_object* v_b_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_){
_start:
{
lean_object* v_res_1321_; 
v_res_1321_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(v_init_1311_, v_n_1312_, v_b_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec(v___y_1317_);
lean_dec_ref(v___y_1316_);
lean_dec(v___y_1315_);
lean_dec_ref(v___y_1314_);
lean_dec_ref(v_n_1312_);
lean_dec_ref(v_init_1311_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7(lean_object* v_t_1322_, lean_object* v_init_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
lean_object* v_root_1331_; lean_object* v_tail_1332_; lean_object* v___x_1333_; 
v_root_1331_ = lean_ctor_get(v_t_1322_, 0);
v_tail_1332_ = lean_ctor_get(v_t_1322_, 1);
lean_inc_ref(v_init_1323_);
v___x_1333_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(v_init_1323_, v_root_1331_, v_init_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
lean_dec_ref(v_init_1323_);
if (lean_ptr_tag(v___x_1333_) == 0)
{
lean_object* v_a_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1370_; 
v_a_1334_ = lean_ctor_get(v___x_1333_, 0);
v_isSharedCheck_1370_ = !lean_is_exclusive(v___x_1333_);
if (v_isSharedCheck_1370_ == 0)
{
v___x_1336_ = v___x_1333_;
v_isShared_1337_ = v_isSharedCheck_1370_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_a_1334_);
lean_dec(v___x_1333_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1370_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
if (lean_obj_tag(v_a_1334_) == 0)
{
lean_object* v_a_1338_; lean_object* v___x_1340_; 
v_a_1338_ = lean_ctor_get(v_a_1334_, 0);
lean_inc(v_a_1338_);
lean_dec_ref_known(v_a_1334_, 1);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 0, v_a_1338_);
v___x_1340_ = v___x_1336_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v_a_1338_);
v___x_1340_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
return v___x_1340_;
}
}
else
{
lean_object* v_a_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; size_t v_sz_1345_; size_t v___x_1346_; lean_object* v___x_1347_; 
lean_del_object(v___x_1336_);
v_a_1342_ = lean_ctor_get(v_a_1334_, 0);
lean_inc(v_a_1342_);
lean_dec_ref_known(v_a_1334_, 1);
v___x_1343_ = lean_box(0);
v___x_1344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1344_, 0, v___x_1343_);
lean_ctor_set(v___x_1344_, 1, v_a_1342_);
v_sz_1345_ = lean_array_size(v_tail_1332_);
v___x_1346_ = ((size_t)0ULL);
v___x_1347_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11(v_tail_1332_, v_sz_1345_, v___x_1346_, v___x_1344_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
if (lean_ptr_tag(v___x_1347_) == 0)
{
lean_object* v_a_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1361_; 
v_a_1348_ = lean_ctor_get(v___x_1347_, 0);
v_isSharedCheck_1361_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1350_ = v___x_1347_;
v_isShared_1351_ = v_isSharedCheck_1361_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_a_1348_);
lean_dec(v___x_1347_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1361_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v_fst_1352_; 
v_fst_1352_ = lean_ctor_get(v_a_1348_, 0);
if (!lean_is_scalar(v_fst_1352_))
{
lean_object* v_val_1357_; lean_object* v___x_1359_; 
lean_inc_ref(v_fst_1352_);
lean_dec(v_a_1348_);
v_val_1357_ = lean_ctor_get(v_fst_1352_, 0);
lean_inc(v_val_1357_);
lean_dec_ref_known(v_fst_1352_, 1);
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 0, v_val_1357_);
v___x_1359_ = v___x_1350_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v_val_1357_);
v___x_1359_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
return v___x_1359_;
}
}
else
{
lean_object* v_snd_1353_; lean_object* v___x_1355_; 
v_snd_1353_ = lean_ctor_get(v_a_1348_, 1);
lean_inc(v_snd_1353_);
lean_dec(v_a_1348_);
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 0, v_snd_1353_);
v___x_1355_ = v___x_1350_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_snd_1353_);
v___x_1355_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
return v___x_1355_;
}
}
}
}
else
{
lean_object* v_a_1362_; lean_object* v___x_1364_; uint8_t v_isShared_1365_; uint8_t v_isSharedCheck_1369_; 
v_a_1362_ = lean_ctor_get(v___x_1347_, 0);
v_isSharedCheck_1369_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1364_ = v___x_1347_;
v_isShared_1365_ = v_isSharedCheck_1369_;
goto v_resetjp_1363_;
}
else
{
lean_inc(v_a_1362_);
lean_dec(v___x_1347_);
v___x_1364_ = lean_box(0);
v_isShared_1365_ = v_isSharedCheck_1369_;
goto v_resetjp_1363_;
}
v_resetjp_1363_:
{
lean_object* v___x_1367_; 
if (v_isShared_1365_ == 0)
{
v___x_1367_ = v___x_1364_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v_a_1362_);
v___x_1367_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
return v___x_1367_;
}
}
}
}
}
}
else
{
lean_object* v_a_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1378_; 
v_a_1371_ = lean_ctor_get(v___x_1333_, 0);
v_isSharedCheck_1378_ = !lean_is_exclusive(v___x_1333_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1373_ = v___x_1333_;
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_a_1371_);
lean_dec(v___x_1333_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1376_; 
if (v_isShared_1374_ == 0)
{
v___x_1376_ = v___x_1373_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v_a_1371_);
v___x_1376_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
return v___x_1376_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7___boxed(lean_object* v_t_1379_, lean_object* v_init_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
lean_object* v_res_1388_; 
v_res_1388_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7(v_t_1379_, v_init_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_);
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
lean_dec(v___y_1384_);
lean_dec_ref(v___y_1383_);
lean_dec(v___y_1382_);
lean_dec_ref(v___y_1381_);
lean_dec_ref(v_t_1379_);
return v_res_1388_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0(lean_object* v_todo_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
lean_object* v_lctx_1397_; lean_object* v_decls_1398_; lean_object* v___x_1399_; 
v_lctx_1397_ = lean_ctor_get(v___y_1392_, 2);
v_decls_1398_ = lean_ctor_get(v_lctx_1397_, 1);
v___x_1399_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7(v_decls_1398_, v_todo_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_);
if (lean_ptr_tag(v___x_1399_) == 0)
{
lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1407_; 
v_isSharedCheck_1407_ = !lean_is_exclusive(v___x_1399_);
if (v_isSharedCheck_1407_ == 0)
{
lean_object* v_unused_1408_; 
v_unused_1408_ = lean_ctor_get(v___x_1399_, 0);
lean_dec(v_unused_1408_);
v___x_1401_ = v___x_1399_;
v_isShared_1402_ = v_isSharedCheck_1407_;
goto v_resetjp_1400_;
}
else
{
lean_dec(v___x_1399_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1407_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v___x_1403_; lean_object* v___x_1405_; 
v___x_1403_ = lean_box(0);
if (v_isShared_1402_ == 0)
{
lean_ctor_set(v___x_1401_, 0, v___x_1403_);
v___x_1405_ = v___x_1401_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1406_; 
v_reuseFailAlloc_1406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1406_, 0, v___x_1403_);
v___x_1405_ = v_reuseFailAlloc_1406_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
return v___x_1405_;
}
}
}
else
{
lean_object* v_a_1409_; lean_object* v___x_1411_; uint8_t v_isShared_1412_; uint8_t v_isSharedCheck_1416_; 
v_a_1409_ = lean_ctor_get(v___x_1399_, 0);
v_isSharedCheck_1416_ = !lean_is_exclusive(v___x_1399_);
if (v_isSharedCheck_1416_ == 0)
{
v___x_1411_ = v___x_1399_;
v_isShared_1412_ = v_isSharedCheck_1416_;
goto v_resetjp_1410_;
}
else
{
lean_inc(v_a_1409_);
lean_dec(v___x_1399_);
v___x_1411_ = lean_box(0);
v_isShared_1412_ = v_isSharedCheck_1416_;
goto v_resetjp_1410_;
}
v_resetjp_1410_:
{
lean_object* v___x_1414_; 
if (v_isShared_1412_ == 0)
{
v___x_1414_ = v___x_1411_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_a_1409_);
v___x_1414_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
return v___x_1414_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0___boxed(lean_object* v_todo_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
lean_object* v_res_1425_; 
v_res_1425_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0(v_todo_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
lean_dec(v___y_1423_);
lean_dec_ref(v___y_1422_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
return v_res_1425_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0(void){
_start:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1426_ = lean_box(0);
v___x_1427_ = lean_unsigned_to_nat(16u);
v___x_1428_ = lean_mk_array(v___x_1427_, v___x_1426_);
return v___x_1428_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1(void){
_start:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v_todo_1431_; 
v___x_1429_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0);
v___x_1430_ = lean_unsigned_to_nat(0u);
v_todo_1431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_todo_1431_, 0, v___x_1430_);
lean_ctor_set(v_todo_1431_, 1, v___x_1429_);
return v_todo_1431_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2(void){
_start:
{
lean_object* v_todo_1432_; lean_object* v___f_1433_; 
v_todo_1432_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1);
v___f_1433_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1433_, 0, v_todo_1432_);
return v___f_1433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty(lean_object* v_g_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_){
_start:
{
lean_object* v___f_1442_; lean_object* v___x_1443_; 
v___f_1442_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2);
v___x_1443_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_g_1434_, v___f_1442_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___boxed(lean_object* v_g_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_){
_start:
{
lean_object* v_res_1452_; 
v_res_1452_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty(v_g_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
lean_dec(v_a_1450_);
lean_dec_ref(v_a_1449_);
lean_dec(v_a_1448_);
lean_dec_ref(v_a_1447_);
lean_dec(v_a_1446_);
lean_dec_ref(v_a_1445_);
return v_res_1452_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0(lean_object* v_00_u03b2_1453_, lean_object* v_m_1454_, lean_object* v_a_1455_){
_start:
{
uint8_t v___x_1456_; 
v___x_1456_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_m_1454_, v_a_1455_);
return v___x_1456_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___boxed(lean_object* v_00_u03b2_1457_, lean_object* v_m_1458_, lean_object* v_a_1459_){
_start:
{
uint8_t v_res_1460_; lean_object* v_r_1461_; 
v_res_1460_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0(v_00_u03b2_1457_, v_m_1458_, v_a_1459_);
lean_dec(v_a_1459_);
lean_dec_ref(v_m_1458_);
v_r_1461_ = lean_box(v_res_1460_);
return v_r_1461_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5(lean_object* v_00_u03b2_1462_, lean_object* v_m_1463_, lean_object* v_a_1464_){
_start:
{
lean_object* v___x_1465_; 
v___x_1465_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_m_1463_, v_a_1464_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___boxed(lean_object* v_00_u03b2_1466_, lean_object* v_m_1467_, lean_object* v_a_1468_){
_start:
{
lean_object* v_res_1469_; 
v_res_1469_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5(v_00_u03b2_1466_, v_m_1467_, v_a_1468_);
lean_dec(v_a_1468_);
return v_res_1469_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6(lean_object* v_00_u03b2_1470_, lean_object* v_m_1471_, lean_object* v_a_1472_, lean_object* v_b_1473_){
_start:
{
lean_object* v___x_1474_; 
v___x_1474_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_m_1471_, v_a_1472_, v_b_1473_);
return v___x_1474_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0(lean_object* v_00_u03b2_1475_, lean_object* v_a_1476_, lean_object* v_x_1477_){
_start:
{
uint8_t v___x_1478_; 
v___x_1478_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_1476_, v_x_1477_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1479_, lean_object* v_a_1480_, lean_object* v_x_1481_){
_start:
{
uint8_t v_res_1482_; lean_object* v_r_1483_; 
v_res_1482_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0(v_00_u03b2_1479_, v_a_1480_, v_x_1481_);
lean_dec(v_x_1481_);
lean_dec(v_a_1480_);
v_r_1483_ = lean_box(v_res_1482_);
return v_r_1483_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6(lean_object* v_00_u03b2_1484_, lean_object* v_a_1485_, lean_object* v_x_1486_){
_start:
{
lean_object* v___x_1487_; 
v___x_1487_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(v_a_1485_, v_x_1486_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___boxed(lean_object* v_00_u03b2_1488_, lean_object* v_a_1489_, lean_object* v_x_1490_){
_start:
{
lean_object* v_res_1491_; 
v_res_1491_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6(v_00_u03b2_1488_, v_a_1489_, v_x_1490_);
lean_dec(v_a_1489_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8(lean_object* v_00_u03b2_1492_, lean_object* v_data_1493_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8___redArg(v_data_1493_);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10(lean_object* v_00_u03b2_1495_, lean_object* v_i_1496_, lean_object* v_source_1497_, lean_object* v_target_1498_){
_start:
{
lean_object* v___x_1499_; 
v___x_1499_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10___redArg(v_i_1496_, v_source_1497_, v_target_1498_);
return v___x_1499_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12(lean_object* v_00_u03b2_1500_, lean_object* v_x_1501_, lean_object* v_x_1502_){
_start:
{
lean_object* v___x_1503_; 
v___x_1503_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12___redArg(v_x_1501_, v_x_1502_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0(lean_object* v_x_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1517_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___closed__0));
v___x_1518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1517_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___boxed(lean_object* v_x_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_){
_start:
{
lean_object* v_res_1530_; 
v_res_1530_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0(v_x_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_);
lean_dec(v___y_1528_);
lean_dec_ref(v___y_1527_);
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec(v___y_1524_);
lean_dec_ref(v___y_1523_);
lean_dec(v___y_1522_);
lean_dec_ref(v___y_1521_);
lean_dec(v___y_1520_);
lean_dec_ref(v_x_1519_);
return v_res_1530_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0(size_t v_sz_1531_, size_t v_i_1532_, lean_object* v_bs_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_){
_start:
{
uint8_t v___x_1544_; 
v___x_1544_ = lean_usize_dec_lt(v_i_1532_, v_sz_1531_);
if (v___x_1544_ == 0)
{
lean_object* v___x_1545_; 
v___x_1545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1545_, 0, v_bs_1533_);
return v___x_1545_;
}
else
{
lean_object* v_v_1546_; lean_object* v_type_1547_; lean_object* v___x_1548_; lean_object* v_bs_x27_1549_; lean_object* v___x_1550_; 
v_v_1546_ = lean_array_uget(v_bs_1533_, v_i_1532_);
v_type_1547_ = lean_ctor_get(v_v_1546_, 1);
v___x_1548_ = lean_unsigned_to_nat(0u);
v_bs_x27_1549_ = lean_array_uset(v_bs_1533_, v_i_1532_, v___x_1548_);
lean_inc_ref(v_type_1547_);
v___x_1550_ = lean_sym_simp(v_type_1547_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_);
if (lean_ptr_tag(v___x_1550_) == 0)
{
lean_object* v_a_1551_; lean_object* v___x_1552_; 
v_a_1551_ = lean_ctor_get(v___x_1550_, 0);
lean_inc(v_a_1551_);
lean_dec_ref_known(v___x_1550_, 1);
v___x_1552_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_v_1546_, v_a_1551_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_);
if (lean_ptr_tag(v___x_1552_) == 0)
{
lean_object* v_a_1553_; size_t v___x_1554_; size_t v___x_1555_; lean_object* v___x_1556_; 
v_a_1553_ = lean_ctor_get(v___x_1552_, 0);
lean_inc(v_a_1553_);
lean_dec_ref_known(v___x_1552_, 1);
v___x_1554_ = ((size_t)1ULL);
v___x_1555_ = lean_usize_add(v_i_1532_, v___x_1554_);
v___x_1556_ = lean_array_uset(v_bs_x27_1549_, v_i_1532_, v_a_1553_);
v_i_1532_ = v___x_1555_;
v_bs_1533_ = v___x_1556_;
goto _start;
}
else
{
lean_object* v_a_1558_; lean_object* v___x_1560_; uint8_t v_isShared_1561_; uint8_t v_isSharedCheck_1565_; 
lean_dec_ref(v_bs_x27_1549_);
v_a_1558_ = lean_ctor_get(v___x_1552_, 0);
v_isSharedCheck_1565_ = !lean_is_exclusive(v___x_1552_);
if (v_isSharedCheck_1565_ == 0)
{
v___x_1560_ = v___x_1552_;
v_isShared_1561_ = v_isSharedCheck_1565_;
goto v_resetjp_1559_;
}
else
{
lean_inc(v_a_1558_);
lean_dec(v___x_1552_);
v___x_1560_ = lean_box(0);
v_isShared_1561_ = v_isSharedCheck_1565_;
goto v_resetjp_1559_;
}
v_resetjp_1559_:
{
lean_object* v___x_1563_; 
if (v_isShared_1561_ == 0)
{
v___x_1563_ = v___x_1560_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v_a_1558_);
v___x_1563_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
return v___x_1563_;
}
}
}
}
else
{
lean_object* v_a_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1573_; 
lean_dec_ref(v_bs_x27_1549_);
lean_dec(v_v_1546_);
v_a_1566_ = lean_ctor_get(v___x_1550_, 0);
v_isSharedCheck_1573_ = !lean_is_exclusive(v___x_1550_);
if (v_isSharedCheck_1573_ == 0)
{
v___x_1568_ = v___x_1550_;
v_isShared_1569_ = v_isSharedCheck_1573_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_a_1566_);
lean_dec(v___x_1550_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1573_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1571_; 
if (v_isShared_1569_ == 0)
{
v___x_1571_ = v___x_1568_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1572_; 
v_reuseFailAlloc_1572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1572_, 0, v_a_1566_);
v___x_1571_ = v_reuseFailAlloc_1572_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
return v___x_1571_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0___boxed(lean_object* v_sz_1574_, lean_object* v_i_1575_, lean_object* v_bs_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_){
_start:
{
size_t v_sz_boxed_1587_; size_t v_i_boxed_1588_; lean_object* v_res_1589_; 
v_sz_boxed_1587_ = lean_unbox_usize(v_sz_1574_);
lean_dec(v_sz_1574_);
v_i_boxed_1588_ = lean_unbox_usize(v_i_1575_);
lean_dec(v_i_1575_);
v_res_1589_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0(v_sz_boxed_1587_, v_i_boxed_1588_, v_bs_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_);
lean_dec(v___y_1585_);
lean_dec_ref(v___y_1584_);
lean_dec(v___y_1583_);
lean_dec_ref(v___y_1582_);
lean_dec(v___y_1581_);
lean_dec_ref(v___y_1580_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
return v_res_1589_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf(lean_object* v_hyps_1597_, lean_object* v_cfg_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_){
_start:
{
lean_object* v_config_1606_; lean_object* v_maxSteps_1607_; size_t v_sz_1608_; lean_object* v_methods_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; 
v_config_1606_ = lean_ctor_get(v_cfg_1598_, 5);
v_maxSteps_1607_ = lean_ctor_get(v_config_1606_, 1);
v_sz_1608_ = lean_array_size(v_hyps_1597_);
v_methods_1609_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__2));
v___x_1610_ = lean_box_usize(v_sz_1608_);
v___x_1611_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed__const__1));
v___x_1612_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0___boxed), 13, 3);
lean_closure_set(v___x_1612_, 0, v___x_1610_);
lean_closure_set(v___x_1612_, 1, v___x_1611_);
lean_closure_set(v___x_1612_, 2, v_hyps_1597_);
v___x_1613_ = lean_unsigned_to_nat(2u);
lean_inc(v_maxSteps_1607_);
v___x_1614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1614_, 0, v_maxSteps_1607_);
lean_ctor_set(v___x_1614_, 1, v___x_1613_);
v___x_1615_ = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_1612_, v_methods_1609_, v___x_1614_, v_a_1599_, v_a_1600_, v_a_1601_, v_a_1602_, v_a_1603_, v_a_1604_);
return v___x_1615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed(lean_object* v_hyps_1616_, lean_object* v_cfg_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_){
_start:
{
lean_object* v_res_1625_; 
v_res_1625_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf(v_hyps_1616_, v_cfg_1617_, v_a_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_);
lean_dec(v_a_1623_);
lean_dec_ref(v_a_1622_);
lean_dec(v_a_1621_);
lean_dec_ref(v_a_1620_);
lean_dec(v_a_1619_);
lean_dec_ref(v_a_1618_);
lean_dec_ref(v_cfg_1617_);
return v_res_1625_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4(void){
_start:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1633_ = lean_box(0);
v___x_1634_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__3));
v___x_1635_ = l_Lean_mkConst(v___x_1634_, v___x_1633_);
return v___x_1635_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7(void){
_start:
{
lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; 
v___x_1640_ = lean_box(0);
v___x_1641_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__6));
v___x_1642_ = l_Lean_mkConst(v___x_1641_, v___x_1640_);
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne(lean_object* v_worklist_1643_, lean_object* v_acc_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_){
_start:
{
if (!lean_is_scalar(v_worklist_1643_))
{
lean_object* v_head_1653_; lean_object* v_tail_1654_; lean_object* v___x_1656_; uint8_t v_isShared_1657_; uint8_t v_isSharedCheck_1712_; 
v_head_1653_ = lean_ctor_get(v_worklist_1643_, 0);
v_tail_1654_ = lean_ctor_get(v_worklist_1643_, 1);
v_isSharedCheck_1712_ = !lean_is_exclusive(v_worklist_1643_);
if (v_isSharedCheck_1712_ == 0)
{
v___x_1656_ = v_worklist_1643_;
v_isShared_1657_ = v_isSharedCheck_1712_;
goto v_resetjp_1655_;
}
else
{
lean_inc(v_tail_1654_);
lean_inc(v_head_1653_);
lean_dec(v_worklist_1643_);
v___x_1656_ = lean_box(0);
v_isShared_1657_ = v_isSharedCheck_1712_;
goto v_resetjp_1655_;
}
v_resetjp_1655_:
{
lean_object* v___y_1659_; lean_object* v___y_1660_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v___y_1663_; lean_object* v___y_1664_; lean_object* v_name_1667_; lean_object* v_type_1668_; lean_object* v_value_1669_; lean_object* v_source_1670_; lean_object* v___x_1671_; 
v_name_1667_ = lean_ctor_get(v_head_1653_, 0);
v_type_1668_ = lean_ctor_get(v_head_1653_, 1);
v_value_1669_ = lean_ctor_get(v_head_1653_, 2);
v_source_1670_ = lean_ctor_get(v_head_1653_, 3);
lean_inc_ref(v_type_1668_);
v___x_1671_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_type_1668_, v_a_1648_);
if (lean_ptr_tag(v___x_1671_) == 0)
{
lean_object* v_a_1672_; lean_object* v___x_1673_; uint8_t v___x_1674_; 
v_a_1672_ = lean_ctor_get(v___x_1671_, 0);
lean_inc(v_a_1672_);
lean_dec_ref_known(v___x_1671_, 1);
v___x_1673_ = l_Lean_Expr_cleanupAnnotations(v_a_1672_);
lean_dec(v_a_1672_);
v___x_1674_ = l_Lean_Expr_isApp(v___x_1673_);
if (v___x_1674_ == 0)
{
lean_dec_ref(v___x_1673_);
lean_del_object(v___x_1656_);
v___y_1659_ = v_a_1645_;
v___y_1660_ = v_a_1646_;
v___y_1661_ = v_a_1647_;
v___y_1662_ = v_a_1648_;
v___y_1663_ = v_a_1649_;
v___y_1664_ = v_a_1650_;
goto v___jp_1658_;
}
else
{
lean_object* v___x_1675_; uint8_t v___x_1676_; 
v___x_1675_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1673_);
v___x_1676_ = l_Lean_Expr_isApp(v___x_1675_);
if (v___x_1676_ == 0)
{
lean_dec_ref(v___x_1675_);
lean_dec_ref(v___x_1673_);
lean_del_object(v___x_1656_);
v___y_1659_ = v_a_1645_;
v___y_1660_ = v_a_1646_;
v___y_1661_ = v_a_1647_;
v___y_1662_ = v_a_1648_;
v___y_1663_ = v_a_1649_;
v___y_1664_ = v_a_1650_;
goto v___jp_1658_;
}
else
{
lean_object* v___x_1677_; lean_object* v___x_1678_; uint8_t v___x_1679_; 
v___x_1677_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1675_);
v___x_1678_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1));
v___x_1679_ = l_Lean_Expr_isConstOf(v___x_1677_, v___x_1678_);
lean_dec_ref(v___x_1677_);
if (v___x_1679_ == 0)
{
lean_dec_ref(v___x_1675_);
lean_dec_ref(v___x_1673_);
lean_del_object(v___x_1656_);
v___y_1659_ = v_a_1645_;
v___y_1660_ = v_a_1646_;
v___y_1661_ = v_a_1647_;
v___y_1662_ = v_a_1648_;
v___y_1663_ = v_a_1649_;
v___y_1664_ = v_a_1650_;
goto v___jp_1658_;
}
else
{
lean_object* v___x_1681_; uint8_t v_isShared_1682_; uint8_t v_isSharedCheck_1699_; 
lean_inc(v_source_1670_);
lean_inc_ref(v_value_1669_);
lean_inc(v_name_1667_);
v_isSharedCheck_1699_ = !lean_is_exclusive(v_head_1653_);
if (v_isSharedCheck_1699_ == 0)
{
lean_object* v_unused_1700_; lean_object* v_unused_1701_; lean_object* v_unused_1702_; lean_object* v_unused_1703_; 
v_unused_1700_ = lean_ctor_get(v_head_1653_, 3);
lean_dec(v_unused_1700_);
v_unused_1701_ = lean_ctor_get(v_head_1653_, 2);
lean_dec(v_unused_1701_);
v_unused_1702_ = lean_ctor_get(v_head_1653_, 1);
lean_dec(v_unused_1702_);
v_unused_1703_ = lean_ctor_get(v_head_1653_, 0);
lean_dec(v_unused_1703_);
v___x_1681_ = v_head_1653_;
v_isShared_1682_ = v_isSharedCheck_1699_;
goto v_resetjp_1680_;
}
else
{
lean_dec(v_head_1653_);
v___x_1681_ = lean_box(0);
v_isShared_1682_ = v_isSharedCheck_1699_;
goto v_resetjp_1680_;
}
v_resetjp_1680_:
{
lean_object* v_arg_1683_; lean_object* v_arg_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1689_; 
v_arg_1683_ = lean_ctor_get(v___x_1673_, 1);
lean_inc_ref_n(v_arg_1683_, 2);
lean_dec_ref(v___x_1673_);
v_arg_1684_ = lean_ctor_get(v___x_1675_, 1);
lean_inc_ref_n(v_arg_1684_, 3);
lean_dec_ref(v___x_1675_);
v___x_1685_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4);
lean_inc_ref(v_value_1669_);
v___x_1686_ = l_Lean_mkApp3(v___x_1685_, v_arg_1684_, v_arg_1683_, v_value_1669_);
v___x_1687_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1687_, 0, v_source_1670_);
lean_inc_ref(v___x_1687_);
lean_inc(v_name_1667_);
if (v_isShared_1682_ == 0)
{
lean_ctor_set(v___x_1681_, 3, v___x_1687_);
lean_ctor_set(v___x_1681_, 2, v___x_1686_);
lean_ctor_set(v___x_1681_, 1, v_arg_1684_);
v___x_1689_ = v___x_1681_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_name_1667_);
lean_ctor_set(v_reuseFailAlloc_1698_, 1, v_arg_1684_);
lean_ctor_set(v_reuseFailAlloc_1698_, 2, v___x_1686_);
lean_ctor_set(v_reuseFailAlloc_1698_, 3, v___x_1687_);
v___x_1689_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1694_; 
v___x_1690_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7);
lean_inc_ref(v_arg_1683_);
v___x_1691_ = l_Lean_mkApp3(v___x_1690_, v_arg_1684_, v_arg_1683_, v_value_1669_);
v___x_1692_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1692_, 0, v_name_1667_);
lean_ctor_set(v___x_1692_, 1, v_arg_1683_);
lean_ctor_set(v___x_1692_, 2, v___x_1691_);
lean_ctor_set(v___x_1692_, 3, v___x_1687_);
if (v_isShared_1657_ == 0)
{
lean_ctor_set(v___x_1656_, 0, v___x_1692_);
v___x_1694_ = v___x_1656_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v___x_1692_);
lean_ctor_set(v_reuseFailAlloc_1697_, 1, v_tail_1654_);
v___x_1694_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
lean_object* v___x_1695_; 
v___x_1695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1689_);
lean_ctor_set(v___x_1695_, 1, v___x_1694_);
v_worklist_1643_ = v___x_1695_;
goto _start;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1704_; lean_object* v___x_1706_; uint8_t v_isShared_1707_; uint8_t v_isSharedCheck_1711_; 
lean_del_object(v___x_1656_);
lean_dec(v_tail_1654_);
lean_dec(v_head_1653_);
lean_dec_ref(v_acc_1644_);
v_a_1704_ = lean_ctor_get(v___x_1671_, 0);
v_isSharedCheck_1711_ = !lean_is_exclusive(v___x_1671_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1706_ = v___x_1671_;
v_isShared_1707_ = v_isSharedCheck_1711_;
goto v_resetjp_1705_;
}
else
{
lean_inc(v_a_1704_);
lean_dec(v___x_1671_);
v___x_1706_ = lean_box(0);
v_isShared_1707_ = v_isSharedCheck_1711_;
goto v_resetjp_1705_;
}
v_resetjp_1705_:
{
lean_object* v___x_1709_; 
if (v_isShared_1707_ == 0)
{
v___x_1709_ = v___x_1706_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v_a_1704_);
v___x_1709_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
return v___x_1709_;
}
}
}
v___jp_1658_:
{
lean_object* v___x_1665_; 
v___x_1665_ = lean_array_push(v_acc_1644_, v_head_1653_);
v_worklist_1643_ = v_tail_1654_;
v_acc_1644_ = v___x_1665_;
v_a_1645_ = v___y_1659_;
v_a_1646_ = v___y_1660_;
v_a_1647_ = v___y_1661_;
v_a_1648_ = v___y_1662_;
v_a_1649_ = v___y_1663_;
v_a_1650_ = v___y_1664_;
goto _start;
}
}
}
else
{
lean_object* v___x_1652_; 
v___x_1652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1652_, 0, v_acc_1644_);
return v___x_1652_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___boxed(lean_object* v_worklist_1713_, lean_object* v_acc_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_){
_start:
{
lean_object* v_res_1722_; 
v_res_1722_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne(v_worklist_1713_, v_acc_1714_, v_a_1715_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_);
lean_dec(v_a_1720_);
lean_dec_ref(v_a_1719_);
lean_dec(v_a_1718_);
lean_dec_ref(v_a_1717_);
lean_dec(v_a_1716_);
lean_dec_ref(v_a_1715_);
return v_res_1722_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0(lean_object* v_as_1725_, size_t v_i_1726_, size_t v_stop_1727_, lean_object* v_b_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_){
_start:
{
uint8_t v___x_1736_; 
v___x_1736_ = lean_usize_dec_eq(v_i_1726_, v_stop_1727_);
if (v___x_1736_ == 0)
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1737_ = lean_array_uget_borrowed(v_as_1725_, v_i_1726_);
v___x_1738_ = lean_box(0);
lean_inc(v___x_1737_);
v___x_1739_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1739_, 0, v___x_1737_);
lean_ctor_set(v___x_1739_, 1, v___x_1738_);
v___x_1740_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___closed__0));
v___x_1741_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne(v___x_1739_, v___x_1740_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_);
if (lean_ptr_tag(v___x_1741_) == 0)
{
lean_object* v_a_1742_; lean_object* v___x_1743_; size_t v___x_1744_; size_t v___x_1745_; 
v_a_1742_ = lean_ctor_get(v___x_1741_, 0);
lean_inc(v_a_1742_);
lean_dec_ref_known(v___x_1741_, 1);
v___x_1743_ = l_Array_append___redArg(v_b_1728_, v_a_1742_);
lean_dec(v_a_1742_);
v___x_1744_ = ((size_t)1ULL);
v___x_1745_ = lean_usize_add(v_i_1726_, v___x_1744_);
v_i_1726_ = v___x_1745_;
v_b_1728_ = v___x_1743_;
goto _start;
}
else
{
lean_dec_ref(v_b_1728_);
return v___x_1741_;
}
}
else
{
lean_object* v___x_1747_; 
v___x_1747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1747_, 0, v_b_1728_);
return v___x_1747_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___boxed(lean_object* v_as_1748_, lean_object* v_i_1749_, lean_object* v_stop_1750_, lean_object* v_b_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_){
_start:
{
size_t v_i_boxed_1759_; size_t v_stop_boxed_1760_; lean_object* v_res_1761_; 
v_i_boxed_1759_ = lean_unbox_usize(v_i_1749_);
lean_dec(v_i_1749_);
v_stop_boxed_1760_ = lean_unbox_usize(v_stop_1750_);
lean_dec(v_stop_1750_);
v_res_1761_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0(v_as_1748_, v_i_boxed_1759_, v_stop_boxed_1760_, v_b_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
lean_dec(v___y_1757_);
lean_dec_ref(v___y_1756_);
lean_dec(v___y_1755_);
lean_dec_ref(v___y_1754_);
lean_dec(v___y_1753_);
lean_dec_ref(v___y_1752_);
lean_dec_ref(v_as_1748_);
return v_res_1761_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten(lean_object* v_hyps_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_){
_start:
{
lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; uint8_t v___x_1775_; 
v___x_1772_ = lean_unsigned_to_nat(0u);
v___x_1773_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___closed__0));
v___x_1774_ = lean_array_get_size(v_hyps_1764_);
v___x_1775_ = lean_nat_dec_lt(v___x_1772_, v___x_1774_);
if (v___x_1775_ == 0)
{
lean_object* v___x_1776_; 
v___x_1776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1776_, 0, v___x_1773_);
return v___x_1776_;
}
else
{
size_t v___x_1777_; size_t v___x_1778_; lean_object* v___x_1779_; 
v___x_1777_ = ((size_t)0ULL);
v___x_1778_ = lean_usize_of_nat(v___x_1774_);
v___x_1779_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0(v_hyps_1764_, v___x_1777_, v___x_1778_, v___x_1773_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_, v_a_1769_, v_a_1770_);
return v___x_1779_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___boxed(lean_object* v_hyps_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_){
_start:
{
lean_object* v_res_1788_; 
v_res_1788_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten(v_hyps_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_1784_, v_a_1785_, v_a_1786_);
lean_dec(v_a_1786_);
lean_dec_ref(v_a_1785_);
lean_dec(v_a_1784_);
lean_dec_ref(v_a_1783_);
lean_dec(v_a_1782_);
lean_dec_ref(v_a_1781_);
lean_dec_ref(v_hyps_1780_);
return v_res_1788_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall(lean_object* v_hyp_1793_, lean_object* v_cfg_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_){
_start:
{
lean_object* v_config_1802_; lean_object* v_maxSteps_1803_; lean_object* v_type_1804_; lean_object* v___x_1805_; lean_object* v_cfg_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; 
v_config_1802_ = lean_ctor_get(v_cfg_1794_, 5);
v_maxSteps_1803_ = lean_ctor_get(v_config_1802_, 1);
v_type_1804_ = lean_ctor_get(v_hyp_1793_, 1);
v___x_1805_ = lean_unsigned_to_nat(2u);
lean_inc(v_maxSteps_1803_);
v_cfg_1806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cfg_1806_, 0, v_maxSteps_1803_);
lean_ctor_set(v_cfg_1806_, 1, v___x_1805_);
v___x_1807_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__1));
lean_inc_ref(v_type_1804_);
v___x_1808_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_1808_, 0, v_type_1804_);
v___x_1809_ = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_1808_, v___x_1807_, v_cfg_1806_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_);
if (lean_ptr_tag(v___x_1809_) == 0)
{
lean_object* v_a_1810_; lean_object* v___x_1811_; 
v_a_1810_ = lean_ctor_get(v___x_1809_, 0);
lean_inc(v_a_1810_);
lean_dec_ref_known(v___x_1809_, 1);
v___x_1811_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_1793_, v_a_1810_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_);
return v___x_1811_;
}
else
{
lean_object* v_a_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1819_; 
lean_dec_ref(v_hyp_1793_);
v_a_1812_ = lean_ctor_get(v___x_1809_, 0);
v_isSharedCheck_1819_ = !lean_is_exclusive(v___x_1809_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1814_ = v___x_1809_;
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_a_1812_);
lean_dec(v___x_1809_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___x_1817_; 
if (v_isShared_1815_ == 0)
{
v___x_1817_ = v___x_1814_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_a_1812_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___boxed(lean_object* v_hyp_1820_, lean_object* v_cfg_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_){
_start:
{
lean_object* v_res_1829_; 
v_res_1829_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall(v_hyp_1820_, v_cfg_1821_, v_a_1822_, v_a_1823_, v_a_1824_, v_a_1825_, v_a_1826_, v_a_1827_);
lean_dec(v_a_1827_);
lean_dec_ref(v_a_1826_);
lean_dec(v_a_1825_);
lean_dec_ref(v_a_1824_);
lean_dec(v_a_1823_);
lean_dec_ref(v_a_1822_);
lean_dec_ref(v_cfg_1821_);
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip(lean_object* v_sk_1830_){
_start:
{
lean_object* v_skFnDecls_1831_; lean_object* v_skFnValues_1832_; lean_object* v_skHypDecls_1833_; lean_object* v_skHypProofs_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; 
v_skFnDecls_1831_ = lean_ctor_get(v_sk_1830_, 0);
v_skFnValues_1832_ = lean_ctor_get(v_sk_1830_, 1);
v_skHypDecls_1833_ = lean_ctor_get(v_sk_1830_, 2);
v_skHypProofs_1834_ = lean_ctor_get(v_sk_1830_, 3);
v___x_1835_ = l_Array_zip___redArg(v_skHypDecls_1833_, v_skHypProofs_1834_);
v___x_1836_ = l_Array_zip___redArg(v_skFnValues_1832_, v___x_1835_);
lean_dec_ref(v___x_1835_);
v___x_1837_ = l_Array_zip___redArg(v_skFnDecls_1831_, v___x_1836_);
lean_dec_ref(v___x_1836_);
return v___x_1837_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip___boxed(lean_object* v_sk_1838_){
_start:
{
lean_object* v_res_1839_; 
v_res_1839_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip(v_sk_1838_);
lean_dec_ref(v_sk_1838_);
return v_res_1839_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg(lean_object* v_f_1841_, lean_object* v_a_1842_){
_start:
{
lean_object* v_universalFVars_1844_; lean_object* v___f_1845_; uint8_t v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; 
v_universalFVars_1844_ = lean_ctor_get(v_a_1842_, 0);
v___f_1845_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0));
lean_inc(v_universalFVars_1844_);
v___x_1846_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___f_1845_, v_f_1841_, v_universalFVars_1844_);
v___x_1847_ = lean_box(v___x_1846_);
v___x_1848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1848_, 0, v___x_1847_);
return v___x_1848_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___boxed(lean_object* v_f_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg(v_f_1849_, v_a_1850_);
lean_dec_ref(v_a_1850_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder(lean_object* v_f_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_){
_start:
{
lean_object* v_universalFVars_1863_; lean_object* v___f_1864_; uint8_t v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; 
v_universalFVars_1863_ = lean_ctor_get(v_a_1854_, 0);
v___f_1864_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0));
lean_inc(v_universalFVars_1863_);
v___x_1865_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___f_1864_, v_f_1853_, v_universalFVars_1863_);
v___x_1866_ = lean_box(v___x_1865_);
v___x_1867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1867_, 0, v___x_1866_);
return v___x_1867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___boxed(lean_object* v_f_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_){
_start:
{
lean_object* v_res_1878_; 
v_res_1878_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder(v_f_1868_, v_a_1869_, v_a_1870_, v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_, v_a_1876_);
lean_dec(v_a_1876_);
lean_dec_ref(v_a_1875_);
lean_dec(v_a_1874_);
lean_dec_ref(v_a_1873_);
lean_dec(v_a_1872_);
lean_dec_ref(v_a_1871_);
lean_dec(v_a_1870_);
lean_dec_ref(v_a_1869_);
return v_res_1878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0(lean_object* v___f_1879_, lean_object* v_a_1880_, lean_object* v_x_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_){
_start:
{
lean_object* v_fst_1892_; lean_object* v_snd_1893_; lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1905_; 
v_fst_1892_ = lean_ctor_get(v___y_1882_, 0);
v_snd_1893_ = lean_ctor_get(v___y_1882_, 1);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___y_1882_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1895_ = v___y_1882_;
v_isShared_1896_ = v_isSharedCheck_1905_;
goto v_resetjp_1894_;
}
else
{
lean_inc(v_snd_1893_);
lean_inc(v_fst_1892_);
lean_dec(v___y_1882_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1905_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1901_; 
lean_inc(v_snd_1893_);
v___x_1897_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_1879_, v_a_1880_, v_snd_1893_, v_fst_1892_);
v___x_1898_ = lean_unsigned_to_nat(1u);
v___x_1899_ = lean_nat_add(v_snd_1893_, v___x_1898_);
lean_dec(v_snd_1893_);
if (v_isShared_1896_ == 0)
{
lean_ctor_set(v___x_1895_, 1, v___x_1899_);
lean_ctor_set(v___x_1895_, 0, v___x_1897_);
v___x_1901_ = v___x_1895_;
goto v_reusejp_1900_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v___x_1897_);
lean_ctor_set(v_reuseFailAlloc_1904_, 1, v___x_1899_);
v___x_1901_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1900_;
}
v_reusejp_1900_:
{
lean_object* v___x_1902_; lean_object* v___x_1903_; 
v___x_1902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1901_);
v___x_1903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1902_);
return v___x_1903_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0___boxed(lean_object* v___f_1906_, lean_object* v_a_1907_, lean_object* v_x_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_){
_start:
{
lean_object* v_res_1919_; 
v_res_1919_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0(v___f_1906_, v_a_1907_, v_x_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_);
lean_dec(v___y_1917_);
lean_dec_ref(v___y_1916_);
lean_dec(v___y_1915_);
lean_dec_ref(v___y_1914_);
lean_dec(v___y_1913_);
lean_dec_ref(v___y_1912_);
lean_dec(v___y_1911_);
lean_dec_ref(v___y_1910_);
return v_res_1919_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0(void){
_start:
{
lean_object* v___x_1920_; 
v___x_1920_ = l_instMonadEIO___redArg();
return v___x_1920_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1(void){
_start:
{
lean_object* v___x_1921_; lean_object* v___x_1922_; 
v___x_1921_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0);
v___x_1922_ = l_StateRefT_x27_instMonad___redArg(v___x_1921_);
return v___x_1922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg(lean_object* v_es_1949_, lean_object* v_x_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_){
_start:
{
lean_object* v___x_1960_; lean_object* v_toApplicative_1961_; lean_object* v_toFunctor_1962_; lean_object* v_toSeq_1963_; lean_object* v_toSeqLeft_1964_; lean_object* v_toSeqRight_1965_; lean_object* v___f_1966_; lean_object* v___f_1967_; lean_object* v___f_1968_; lean_object* v___f_1969_; lean_object* v___x_1970_; lean_object* v___f_1971_; lean_object* v___f_1972_; lean_object* v___f_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v_toApplicative_1977_; lean_object* v___x_1979_; uint8_t v_isShared_1980_; uint8_t v_isSharedCheck_2039_; 
v___x_1960_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1);
v_toApplicative_1961_ = lean_ctor_get(v___x_1960_, 0);
v_toFunctor_1962_ = lean_ctor_get(v_toApplicative_1961_, 0);
v_toSeq_1963_ = lean_ctor_get(v_toApplicative_1961_, 2);
v_toSeqLeft_1964_ = lean_ctor_get(v_toApplicative_1961_, 3);
v_toSeqRight_1965_ = lean_ctor_get(v_toApplicative_1961_, 4);
v___f_1966_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__2));
v___f_1967_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1962_, 2);
v___f_1968_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1968_, 0, v_toFunctor_1962_);
v___f_1969_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1969_, 0, v_toFunctor_1962_);
v___x_1970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1970_, 0, v___f_1968_);
lean_ctor_set(v___x_1970_, 1, v___f_1969_);
lean_inc(v_toSeqRight_1965_);
v___f_1971_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1971_, 0, v_toSeqRight_1965_);
lean_inc(v_toSeqLeft_1964_);
v___f_1972_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1972_, 0, v_toSeqLeft_1964_);
lean_inc(v_toSeq_1963_);
v___f_1973_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1973_, 0, v_toSeq_1963_);
v___x_1974_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1974_, 0, v___x_1970_);
lean_ctor_set(v___x_1974_, 1, v___f_1966_);
lean_ctor_set(v___x_1974_, 2, v___f_1973_);
lean_ctor_set(v___x_1974_, 3, v___f_1972_);
lean_ctor_set(v___x_1974_, 4, v___f_1971_);
v___x_1975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1974_);
lean_ctor_set(v___x_1975_, 1, v___f_1967_);
v___x_1976_ = l_StateRefT_x27_instMonad___redArg(v___x_1975_);
v_toApplicative_1977_ = lean_ctor_get(v___x_1976_, 0);
v_isSharedCheck_2039_ = !lean_is_exclusive(v___x_1976_);
if (v_isSharedCheck_2039_ == 0)
{
lean_object* v_unused_2040_; 
v_unused_2040_ = lean_ctor_get(v___x_1976_, 1);
lean_dec(v_unused_2040_);
v___x_1979_ = v___x_1976_;
v_isShared_1980_ = v_isSharedCheck_2039_;
goto v_resetjp_1978_;
}
else
{
lean_inc(v_toApplicative_1977_);
lean_dec(v___x_1976_);
v___x_1979_ = lean_box(0);
v_isShared_1980_ = v_isSharedCheck_2039_;
goto v_resetjp_1978_;
}
v_resetjp_1978_:
{
lean_object* v_toFunctor_1981_; lean_object* v_toSeq_1982_; lean_object* v_toSeqLeft_1983_; lean_object* v_toSeqRight_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_2037_; 
v_toFunctor_1981_ = lean_ctor_get(v_toApplicative_1977_, 0);
v_toSeq_1982_ = lean_ctor_get(v_toApplicative_1977_, 2);
v_toSeqLeft_1983_ = lean_ctor_get(v_toApplicative_1977_, 3);
v_toSeqRight_1984_ = lean_ctor_get(v_toApplicative_1977_, 4);
v_isSharedCheck_2037_ = !lean_is_exclusive(v_toApplicative_1977_);
if (v_isSharedCheck_2037_ == 0)
{
lean_object* v_unused_2038_; 
v_unused_2038_ = lean_ctor_get(v_toApplicative_1977_, 1);
lean_dec(v_unused_2038_);
v___x_1986_ = v_toApplicative_1977_;
v_isShared_1987_ = v_isSharedCheck_2037_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_toSeqRight_1984_);
lean_inc(v_toSeqLeft_1983_);
lean_inc(v_toSeq_1982_);
lean_inc(v_toFunctor_1981_);
lean_dec(v_toApplicative_1977_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_2037_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___f_1988_; lean_object* v___f_1989_; lean_object* v___f_1990_; lean_object* v___f_1991_; lean_object* v___x_1992_; lean_object* v___f_1993_; lean_object* v___f_1994_; lean_object* v___f_1995_; lean_object* v___x_1997_; 
v___f_1988_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__4));
v___f_1989_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__5));
lean_inc_ref(v_toFunctor_1981_);
v___f_1990_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1990_, 0, v_toFunctor_1981_);
v___f_1991_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1991_, 0, v_toFunctor_1981_);
v___x_1992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1992_, 0, v___f_1990_);
lean_ctor_set(v___x_1992_, 1, v___f_1991_);
v___f_1993_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1993_, 0, v_toSeqRight_1984_);
v___f_1994_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1994_, 0, v_toSeqLeft_1983_);
v___f_1995_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1995_, 0, v_toSeq_1982_);
if (v_isShared_1987_ == 0)
{
lean_ctor_set(v___x_1986_, 4, v___f_1993_);
lean_ctor_set(v___x_1986_, 3, v___f_1994_);
lean_ctor_set(v___x_1986_, 2, v___f_1995_);
lean_ctor_set(v___x_1986_, 1, v___f_1988_);
lean_ctor_set(v___x_1986_, 0, v___x_1992_);
v___x_1997_ = v___x_1986_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_2036_; 
v_reuseFailAlloc_2036_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2036_, 0, v___x_1992_);
lean_ctor_set(v_reuseFailAlloc_2036_, 1, v___f_1988_);
lean_ctor_set(v_reuseFailAlloc_2036_, 2, v___f_1995_);
lean_ctor_set(v_reuseFailAlloc_2036_, 3, v___f_1994_);
lean_ctor_set(v_reuseFailAlloc_2036_, 4, v___f_1993_);
v___x_1997_ = v_reuseFailAlloc_2036_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
lean_object* v___x_1999_; 
if (v_isShared_1980_ == 0)
{
lean_ctor_set(v___x_1979_, 1, v___f_1989_);
lean_ctor_set(v___x_1979_, 0, v___x_1997_);
v___x_1999_ = v___x_1979_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2035_; 
v_reuseFailAlloc_2035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2035_, 0, v___x_1997_);
lean_ctor_set(v_reuseFailAlloc_2035_, 1, v___f_1989_);
v___x_1999_ = v_reuseFailAlloc_2035_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v_universalFVars_2005_; lean_object* v_depth_2006_; size_t v_sz_2007_; lean_object* v___f_2008_; lean_object* v___f_2009_; size_t v___x_2010_; lean_object* v_fvars_2011_; lean_object* v___x_2012_; size_t v_sz_2013_; lean_object* v___x_2625__overap_2014_; lean_object* v___x_2015_; 
v___x_2000_ = l_StateRefT_x27_instMonad___redArg(v___x_1999_);
v___x_2001_ = l_ReaderT_instMonad___redArg(v___x_2000_);
v___x_2002_ = l_StateRefT_x27_instMonad___redArg(v___x_2001_);
v___x_2003_ = l_ReaderT_instMonad___redArg(v___x_2002_);
v___x_2004_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__15));
v_universalFVars_2005_ = lean_ctor_get(v_a_1951_, 0);
v_depth_2006_ = lean_ctor_get(v_a_1951_, 1);
v_sz_2007_ = lean_array_size(v_es_1949_);
v___f_2008_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__16));
v___f_2009_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__17));
v___x_2010_ = ((size_t)0ULL);
v_fvars_2011_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2004_, v___f_2008_, v_sz_2007_, v___x_2010_, v_es_1949_);
lean_inc(v_depth_2006_);
lean_inc(v_universalFVars_2005_);
v___x_2012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2012_, 0, v_universalFVars_2005_);
lean_ctor_set(v___x_2012_, 1, v_depth_2006_);
v_sz_2013_ = lean_array_size(v_fvars_2011_);
v___x_2625__overap_2014_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2003_, v_fvars_2011_, v___f_2009_, v_sz_2013_, v___x_2010_, v___x_2012_);
lean_inc(v_a_1958_);
lean_inc_ref(v_a_1957_);
lean_inc(v_a_1956_);
lean_inc_ref(v_a_1955_);
lean_inc(v_a_1954_);
lean_inc_ref(v_a_1953_);
lean_inc(v_a_1952_);
lean_inc_ref(v_a_1951_);
v___x_2015_ = lean_apply_9(v___x_2625__overap_2014_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, lean_box(0));
if (lean_ptr_tag(v___x_2015_) == 0)
{
lean_object* v_a_2016_; lean_object* v_fst_2017_; lean_object* v_snd_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2026_; 
v_a_2016_ = lean_ctor_get(v___x_2015_, 0);
lean_inc(v_a_2016_);
lean_dec_ref_known(v___x_2015_, 1);
v_fst_2017_ = lean_ctor_get(v_a_2016_, 0);
v_snd_2018_ = lean_ctor_get(v_a_2016_, 1);
v_isSharedCheck_2026_ = !lean_is_exclusive(v_a_2016_);
if (v_isSharedCheck_2026_ == 0)
{
v___x_2020_ = v_a_2016_;
v_isShared_2021_ = v_isSharedCheck_2026_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_snd_2018_);
lean_inc(v_fst_2017_);
lean_dec(v_a_2016_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2026_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2023_; 
if (v_isShared_2021_ == 0)
{
v___x_2023_ = v___x_2020_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2025_; 
v_reuseFailAlloc_2025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2025_, 0, v_fst_2017_);
lean_ctor_set(v_reuseFailAlloc_2025_, 1, v_snd_2018_);
v___x_2023_ = v_reuseFailAlloc_2025_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
lean_object* v___x_2024_; 
lean_inc(v_a_1958_);
lean_inc_ref(v_a_1957_);
lean_inc(v_a_1956_);
lean_inc_ref(v_a_1955_);
lean_inc(v_a_1954_);
lean_inc_ref(v_a_1953_);
lean_inc(v_a_1952_);
v___x_2024_ = lean_apply_9(v_x_1950_, v___x_2023_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, lean_box(0));
return v___x_2024_;
}
}
}
else
{
lean_object* v_a_2027_; lean_object* v___x_2029_; uint8_t v_isShared_2030_; uint8_t v_isSharedCheck_2034_; 
lean_dec_ref(v_x_1950_);
v_a_2027_ = lean_ctor_get(v___x_2015_, 0);
v_isSharedCheck_2034_ = !lean_is_exclusive(v___x_2015_);
if (v_isSharedCheck_2034_ == 0)
{
v___x_2029_ = v___x_2015_;
v_isShared_2030_ = v_isSharedCheck_2034_;
goto v_resetjp_2028_;
}
else
{
lean_inc(v_a_2027_);
lean_dec(v___x_2015_);
v___x_2029_ = lean_box(0);
v_isShared_2030_ = v_isSharedCheck_2034_;
goto v_resetjp_2028_;
}
v_resetjp_2028_:
{
lean_object* v___x_2032_; 
if (v_isShared_2030_ == 0)
{
v___x_2032_ = v___x_2029_;
goto v_reusejp_2031_;
}
else
{
lean_object* v_reuseFailAlloc_2033_; 
v_reuseFailAlloc_2033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2033_, 0, v_a_2027_);
v___x_2032_ = v_reuseFailAlloc_2033_;
goto v_reusejp_2031_;
}
v_reusejp_2031_:
{
return v___x_2032_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___boxed(lean_object* v_es_2041_, lean_object* v_x_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_){
_start:
{
lean_object* v_res_2052_; 
v_res_2052_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg(v_es_2041_, v_x_2042_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_, v_a_2047_, v_a_2048_, v_a_2049_, v_a_2050_);
lean_dec(v_a_2050_);
lean_dec_ref(v_a_2049_);
lean_dec(v_a_2048_);
lean_dec_ref(v_a_2047_);
lean_dec(v_a_2046_);
lean_dec_ref(v_a_2045_);
lean_dec(v_a_2044_);
lean_dec_ref(v_a_2043_);
return v_res_2052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders(lean_object* v_00_u03b1_2053_, lean_object* v_es_2054_, lean_object* v_x_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_){
_start:
{
lean_object* v___x_2065_; lean_object* v_toApplicative_2066_; lean_object* v_toFunctor_2067_; lean_object* v_toSeq_2068_; lean_object* v_toSeqLeft_2069_; lean_object* v_toSeqRight_2070_; lean_object* v___f_2071_; lean_object* v___f_2072_; lean_object* v___f_2073_; lean_object* v___f_2074_; lean_object* v___x_2075_; lean_object* v___f_2076_; lean_object* v___f_2077_; lean_object* v___f_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v_toApplicative_2082_; lean_object* v___x_2084_; uint8_t v_isShared_2085_; uint8_t v_isSharedCheck_2144_; 
v___x_2065_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1);
v_toApplicative_2066_ = lean_ctor_get(v___x_2065_, 0);
v_toFunctor_2067_ = lean_ctor_get(v_toApplicative_2066_, 0);
v_toSeq_2068_ = lean_ctor_get(v_toApplicative_2066_, 2);
v_toSeqLeft_2069_ = lean_ctor_get(v_toApplicative_2066_, 3);
v_toSeqRight_2070_ = lean_ctor_get(v_toApplicative_2066_, 4);
v___f_2071_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__2));
v___f_2072_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2067_, 2);
v___f_2073_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2073_, 0, v_toFunctor_2067_);
v___f_2074_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2074_, 0, v_toFunctor_2067_);
v___x_2075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2075_, 0, v___f_2073_);
lean_ctor_set(v___x_2075_, 1, v___f_2074_);
lean_inc(v_toSeqRight_2070_);
v___f_2076_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2076_, 0, v_toSeqRight_2070_);
lean_inc(v_toSeqLeft_2069_);
v___f_2077_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2077_, 0, v_toSeqLeft_2069_);
lean_inc(v_toSeq_2068_);
v___f_2078_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2078_, 0, v_toSeq_2068_);
v___x_2079_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2079_, 0, v___x_2075_);
lean_ctor_set(v___x_2079_, 1, v___f_2071_);
lean_ctor_set(v___x_2079_, 2, v___f_2078_);
lean_ctor_set(v___x_2079_, 3, v___f_2077_);
lean_ctor_set(v___x_2079_, 4, v___f_2076_);
v___x_2080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2080_, 0, v___x_2079_);
lean_ctor_set(v___x_2080_, 1, v___f_2072_);
v___x_2081_ = l_StateRefT_x27_instMonad___redArg(v___x_2080_);
v_toApplicative_2082_ = lean_ctor_get(v___x_2081_, 0);
v_isSharedCheck_2144_ = !lean_is_exclusive(v___x_2081_);
if (v_isSharedCheck_2144_ == 0)
{
lean_object* v_unused_2145_; 
v_unused_2145_ = lean_ctor_get(v___x_2081_, 1);
lean_dec(v_unused_2145_);
v___x_2084_ = v___x_2081_;
v_isShared_2085_ = v_isSharedCheck_2144_;
goto v_resetjp_2083_;
}
else
{
lean_inc(v_toApplicative_2082_);
lean_dec(v___x_2081_);
v___x_2084_ = lean_box(0);
v_isShared_2085_ = v_isSharedCheck_2144_;
goto v_resetjp_2083_;
}
v_resetjp_2083_:
{
lean_object* v_toFunctor_2086_; lean_object* v_toSeq_2087_; lean_object* v_toSeqLeft_2088_; lean_object* v_toSeqRight_2089_; lean_object* v___x_2091_; uint8_t v_isShared_2092_; uint8_t v_isSharedCheck_2142_; 
v_toFunctor_2086_ = lean_ctor_get(v_toApplicative_2082_, 0);
v_toSeq_2087_ = lean_ctor_get(v_toApplicative_2082_, 2);
v_toSeqLeft_2088_ = lean_ctor_get(v_toApplicative_2082_, 3);
v_toSeqRight_2089_ = lean_ctor_get(v_toApplicative_2082_, 4);
v_isSharedCheck_2142_ = !lean_is_exclusive(v_toApplicative_2082_);
if (v_isSharedCheck_2142_ == 0)
{
lean_object* v_unused_2143_; 
v_unused_2143_ = lean_ctor_get(v_toApplicative_2082_, 1);
lean_dec(v_unused_2143_);
v___x_2091_ = v_toApplicative_2082_;
v_isShared_2092_ = v_isSharedCheck_2142_;
goto v_resetjp_2090_;
}
else
{
lean_inc(v_toSeqRight_2089_);
lean_inc(v_toSeqLeft_2088_);
lean_inc(v_toSeq_2087_);
lean_inc(v_toFunctor_2086_);
lean_dec(v_toApplicative_2082_);
v___x_2091_ = lean_box(0);
v_isShared_2092_ = v_isSharedCheck_2142_;
goto v_resetjp_2090_;
}
v_resetjp_2090_:
{
lean_object* v___f_2093_; lean_object* v___f_2094_; lean_object* v___f_2095_; lean_object* v___f_2096_; lean_object* v___x_2097_; lean_object* v___f_2098_; lean_object* v___f_2099_; lean_object* v___f_2100_; lean_object* v___x_2102_; 
v___f_2093_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__4));
v___f_2094_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__5));
lean_inc_ref(v_toFunctor_2086_);
v___f_2095_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2095_, 0, v_toFunctor_2086_);
v___f_2096_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2096_, 0, v_toFunctor_2086_);
v___x_2097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2097_, 0, v___f_2095_);
lean_ctor_set(v___x_2097_, 1, v___f_2096_);
v___f_2098_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2098_, 0, v_toSeqRight_2089_);
v___f_2099_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2099_, 0, v_toSeqLeft_2088_);
v___f_2100_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2100_, 0, v_toSeq_2087_);
if (v_isShared_2092_ == 0)
{
lean_ctor_set(v___x_2091_, 4, v___f_2098_);
lean_ctor_set(v___x_2091_, 3, v___f_2099_);
lean_ctor_set(v___x_2091_, 2, v___f_2100_);
lean_ctor_set(v___x_2091_, 1, v___f_2093_);
lean_ctor_set(v___x_2091_, 0, v___x_2097_);
v___x_2102_ = v___x_2091_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v___x_2097_);
lean_ctor_set(v_reuseFailAlloc_2141_, 1, v___f_2093_);
lean_ctor_set(v_reuseFailAlloc_2141_, 2, v___f_2100_);
lean_ctor_set(v_reuseFailAlloc_2141_, 3, v___f_2099_);
lean_ctor_set(v_reuseFailAlloc_2141_, 4, v___f_2098_);
v___x_2102_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
lean_object* v___x_2104_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 1, v___f_2094_);
lean_ctor_set(v___x_2084_, 0, v___x_2102_);
v___x_2104_ = v___x_2084_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v___x_2102_);
lean_ctor_set(v_reuseFailAlloc_2140_, 1, v___f_2094_);
v___x_2104_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v_universalFVars_2110_; lean_object* v_depth_2111_; size_t v_sz_2112_; lean_object* v___f_2113_; lean_object* v___f_2114_; size_t v___x_2115_; lean_object* v_fvars_2116_; lean_object* v___x_2117_; size_t v_sz_2118_; lean_object* v___x_2851__overap_2119_; lean_object* v___x_2120_; 
v___x_2105_ = l_StateRefT_x27_instMonad___redArg(v___x_2104_);
v___x_2106_ = l_ReaderT_instMonad___redArg(v___x_2105_);
v___x_2107_ = l_StateRefT_x27_instMonad___redArg(v___x_2106_);
v___x_2108_ = l_ReaderT_instMonad___redArg(v___x_2107_);
v___x_2109_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__15));
v_universalFVars_2110_ = lean_ctor_get(v_a_2056_, 0);
v_depth_2111_ = lean_ctor_get(v_a_2056_, 1);
v_sz_2112_ = lean_array_size(v_es_2054_);
v___f_2113_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__16));
v___f_2114_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__17));
v___x_2115_ = ((size_t)0ULL);
v_fvars_2116_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2109_, v___f_2113_, v_sz_2112_, v___x_2115_, v_es_2054_);
lean_inc(v_depth_2111_);
lean_inc(v_universalFVars_2110_);
v___x_2117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2117_, 0, v_universalFVars_2110_);
lean_ctor_set(v___x_2117_, 1, v_depth_2111_);
v_sz_2118_ = lean_array_size(v_fvars_2116_);
v___x_2851__overap_2119_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2108_, v_fvars_2116_, v___f_2114_, v_sz_2118_, v___x_2115_, v___x_2117_);
lean_inc(v_a_2063_);
lean_inc_ref(v_a_2062_);
lean_inc(v_a_2061_);
lean_inc_ref(v_a_2060_);
lean_inc(v_a_2059_);
lean_inc_ref(v_a_2058_);
lean_inc(v_a_2057_);
lean_inc_ref(v_a_2056_);
v___x_2120_ = lean_apply_9(v___x_2851__overap_2119_, v_a_2056_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_, v_a_2063_, lean_box(0));
if (lean_ptr_tag(v___x_2120_) == 0)
{
lean_object* v_a_2121_; lean_object* v_fst_2122_; lean_object* v_snd_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2131_; 
v_a_2121_ = lean_ctor_get(v___x_2120_, 0);
lean_inc(v_a_2121_);
lean_dec_ref_known(v___x_2120_, 1);
v_fst_2122_ = lean_ctor_get(v_a_2121_, 0);
v_snd_2123_ = lean_ctor_get(v_a_2121_, 1);
v_isSharedCheck_2131_ = !lean_is_exclusive(v_a_2121_);
if (v_isSharedCheck_2131_ == 0)
{
v___x_2125_ = v_a_2121_;
v_isShared_2126_ = v_isSharedCheck_2131_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_snd_2123_);
lean_inc(v_fst_2122_);
lean_dec(v_a_2121_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2131_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___x_2128_; 
if (v_isShared_2126_ == 0)
{
v___x_2128_ = v___x_2125_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2130_; 
v_reuseFailAlloc_2130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2130_, 0, v_fst_2122_);
lean_ctor_set(v_reuseFailAlloc_2130_, 1, v_snd_2123_);
v___x_2128_ = v_reuseFailAlloc_2130_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
lean_object* v___x_2129_; 
lean_inc(v_a_2063_);
lean_inc_ref(v_a_2062_);
lean_inc(v_a_2061_);
lean_inc_ref(v_a_2060_);
lean_inc(v_a_2059_);
lean_inc_ref(v_a_2058_);
lean_inc(v_a_2057_);
v___x_2129_ = lean_apply_9(v_x_2055_, v___x_2128_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_, v_a_2063_, lean_box(0));
return v___x_2129_;
}
}
}
else
{
lean_object* v_a_2132_; lean_object* v___x_2134_; uint8_t v_isShared_2135_; uint8_t v_isSharedCheck_2139_; 
lean_dec_ref(v_x_2055_);
v_a_2132_ = lean_ctor_get(v___x_2120_, 0);
v_isSharedCheck_2139_ = !lean_is_exclusive(v___x_2120_);
if (v_isSharedCheck_2139_ == 0)
{
v___x_2134_ = v___x_2120_;
v_isShared_2135_ = v_isSharedCheck_2139_;
goto v_resetjp_2133_;
}
else
{
lean_inc(v_a_2132_);
lean_dec(v___x_2120_);
v___x_2134_ = lean_box(0);
v_isShared_2135_ = v_isSharedCheck_2139_;
goto v_resetjp_2133_;
}
v_resetjp_2133_:
{
lean_object* v___x_2137_; 
if (v_isShared_2135_ == 0)
{
v___x_2137_ = v___x_2134_;
goto v_reusejp_2136_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v_a_2132_);
v___x_2137_ = v_reuseFailAlloc_2138_;
goto v_reusejp_2136_;
}
v_reusejp_2136_:
{
return v___x_2137_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___boxed(lean_object* v_00_u03b1_2146_, lean_object* v_es_2147_, lean_object* v_x_2148_, lean_object* v_a_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_, lean_object* v_a_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_){
_start:
{
lean_object* v_res_2158_; 
v_res_2158_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders(v_00_u03b1_2146_, v_es_2147_, v_x_2148_, v_a_2149_, v_a_2150_, v_a_2151_, v_a_2152_, v_a_2153_, v_a_2154_, v_a_2155_, v_a_2156_);
lean_dec(v_a_2156_);
lean_dec_ref(v_a_2155_);
lean_dec(v_a_2154_);
lean_dec_ref(v_a_2153_);
lean_dec(v_a_2152_);
lean_dec_ref(v_a_2151_);
lean_dec(v_a_2150_);
lean_dec_ref(v_a_2149_);
return v_res_2158_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3_spec__4(lean_object* v_msg_2159_){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2160_ = lean_unsigned_to_nat(0u);
v___x_2161_ = lean_panic_fn_borrowed(v___x_2160_, v_msg_2159_);
return v___x_2161_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3(void){
_start:
{
lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2165_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__2));
v___x_2166_ = lean_unsigned_to_nat(13u);
v___x_2167_ = lean_unsigned_to_nat(227u);
v___x_2168_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__1));
v___x_2169_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__0));
v___x_2170_ = l_mkPanicMessageWithDecl(v___x_2169_, v___x_2168_, v___x_2167_, v___x_2166_, v___x_2165_);
return v___x_2170_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(lean_object* v_t_2171_, lean_object* v_k_2172_){
_start:
{
if (!lean_is_scalar(v_t_2171_))
{
lean_object* v_k_2173_; lean_object* v_v_2174_; lean_object* v_l_2175_; lean_object* v_r_2176_; uint8_t v___x_2177_; 
v_k_2173_ = lean_ctor_get(v_t_2171_, 1);
v_v_2174_ = lean_ctor_get(v_t_2171_, 2);
v_l_2175_ = lean_ctor_get(v_t_2171_, 3);
v_r_2176_ = lean_ctor_get(v_t_2171_, 4);
v___x_2177_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2172_, v_k_2173_);
switch(v___x_2177_)
{
case 0:
{
v_t_2171_ = v_l_2175_;
goto _start;
}
case 1:
{
lean_inc(v_v_2174_);
return v_v_2174_;
}
case 2:
{
v_t_2171_ = v_r_2176_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2180_; lean_object* v___x_2181_; 
v___x_2180_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3);
v___x_2181_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3_spec__4(v___x_2180_);
return v___x_2181_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___boxed(lean_object* v_t_2182_, lean_object* v_k_2183_){
_start:
{
lean_object* v_res_2184_; 
v_res_2184_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v_t_2182_, v_k_2183_);
lean_dec(v_k_2183_);
lean_dec(v_t_2182_);
return v_res_2184_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___lam__0(lean_object* v_universalFVars_2185_, lean_object* v_l_2186_, lean_object* v_r_2187_){
_start:
{
lean_object* v___x_2188_; lean_object* v___x_2189_; uint8_t v___x_2190_; 
v___x_2188_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v_universalFVars_2185_, v_l_2186_);
v___x_2189_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v_universalFVars_2185_, v_r_2187_);
v___x_2190_ = lean_nat_dec_lt(v___x_2188_, v___x_2189_);
lean_dec(v___x_2189_);
lean_dec(v___x_2188_);
return v___x_2190_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___lam__0___boxed(lean_object* v_universalFVars_2191_, lean_object* v_l_2192_, lean_object* v_r_2193_){
_start:
{
uint8_t v_res_2194_; lean_object* v_r_2195_; 
v_res_2194_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___lam__0(v_universalFVars_2191_, v_l_2192_, v_r_2193_);
lean_dec(v_r_2193_);
lean_dec(v_l_2192_);
lean_dec(v_universalFVars_2191_);
v_r_2195_ = lean_box(v_res_2194_);
return v_r_2195_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1(size_t v_sz_2196_, size_t v_i_2197_, lean_object* v_bs_2198_){
_start:
{
uint8_t v___x_2199_; 
v___x_2199_ = lean_usize_dec_lt(v_i_2197_, v_sz_2196_);
if (v___x_2199_ == 0)
{
return v_bs_2198_;
}
else
{
lean_object* v_v_2200_; lean_object* v___x_2201_; lean_object* v_bs_x27_2202_; lean_object* v___x_2203_; size_t v___x_2204_; size_t v___x_2205_; lean_object* v___x_2206_; 
v_v_2200_ = lean_array_uget(v_bs_2198_, v_i_2197_);
v___x_2201_ = lean_unsigned_to_nat(0u);
v_bs_x27_2202_ = lean_array_uset(v_bs_2198_, v_i_2197_, v___x_2201_);
v___x_2203_ = l_Lean_mkFVar(v_v_2200_);
v___x_2204_ = ((size_t)1ULL);
v___x_2205_ = lean_usize_add(v_i_2197_, v___x_2204_);
v___x_2206_ = lean_array_uset(v_bs_x27_2202_, v_i_2197_, v___x_2203_);
v_i_2197_ = v___x_2205_;
v_bs_2198_ = v___x_2206_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1___boxed(lean_object* v_sz_2208_, lean_object* v_i_2209_, lean_object* v_bs_2210_){
_start:
{
size_t v_sz_boxed_2211_; size_t v_i_boxed_2212_; lean_object* v_res_2213_; 
v_sz_boxed_2211_ = lean_unbox_usize(v_sz_2208_);
lean_dec(v_sz_2208_);
v_i_boxed_2212_ = lean_unbox_usize(v_i_2209_);
lean_dec(v_i_2209_);
v_res_2213_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1(v_sz_boxed_2211_, v_i_boxed_2212_, v_bs_2210_);
return v_res_2213_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(lean_object* v_k_2214_, lean_object* v_t_2215_){
_start:
{
if (!lean_is_scalar(v_t_2215_))
{
lean_object* v_k_2216_; lean_object* v_l_2217_; lean_object* v_r_2218_; uint8_t v___x_2219_; 
v_k_2216_ = lean_ctor_get(v_t_2215_, 1);
v_l_2217_ = lean_ctor_get(v_t_2215_, 3);
v_r_2218_ = lean_ctor_get(v_t_2215_, 4);
v___x_2219_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2214_, v_k_2216_);
switch(v___x_2219_)
{
case 0:
{
v_t_2215_ = v_l_2217_;
goto _start;
}
case 1:
{
uint8_t v___x_2221_; 
v___x_2221_ = 1;
return v___x_2221_;
}
case 2:
{
v_t_2215_ = v_r_2218_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_2223_; 
v___x_2223_ = 0;
return v___x_2223_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg___boxed(lean_object* v_k_2224_, lean_object* v_t_2225_){
_start:
{
uint8_t v_res_2226_; lean_object* v_r_2227_; 
v_res_2226_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(v_k_2224_, v_t_2225_);
lean_dec(v_t_2225_);
lean_dec(v_k_2224_);
v_r_2227_ = lean_box(v_res_2226_);
return v_r_2227_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(lean_object* v_as_2228_, size_t v_i_2229_, size_t v_stop_2230_, lean_object* v_b_2231_, lean_object* v___y_2232_){
_start:
{
lean_object* v_a_2235_; uint8_t v___x_2239_; 
v___x_2239_ = lean_usize_dec_eq(v_i_2229_, v_stop_2230_);
if (v___x_2239_ == 0)
{
lean_object* v_universalFVars_2240_; lean_object* v___x_2241_; uint8_t v___x_2242_; 
v_universalFVars_2240_ = lean_ctor_get(v___y_2232_, 0);
v___x_2241_ = lean_array_uget_borrowed(v_as_2228_, v_i_2229_);
v___x_2242_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(v___x_2241_, v_universalFVars_2240_);
if (v___x_2242_ == 0)
{
v_a_2235_ = v_b_2231_;
goto v___jp_2234_;
}
else
{
lean_object* v___x_2243_; 
lean_inc(v___x_2241_);
v___x_2243_ = lean_array_push(v_b_2231_, v___x_2241_);
v_a_2235_ = v___x_2243_;
goto v___jp_2234_;
}
}
else
{
lean_object* v___x_2244_; 
v___x_2244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2244_, 0, v_b_2231_);
return v___x_2244_;
}
v___jp_2234_:
{
size_t v___x_2236_; size_t v___x_2237_; 
v___x_2236_ = ((size_t)1ULL);
v___x_2237_ = lean_usize_add(v_i_2229_, v___x_2236_);
v_i_2229_ = v___x_2237_;
v_b_2231_ = v_a_2235_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg___boxed(lean_object* v_as_2245_, lean_object* v_i_2246_, lean_object* v_stop_2247_, lean_object* v_b_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_){
_start:
{
size_t v_i_boxed_2251_; size_t v_stop_boxed_2252_; lean_object* v_res_2253_; 
v_i_boxed_2251_ = lean_unbox_usize(v_i_2246_);
lean_dec(v_i_2246_);
v_stop_boxed_2252_ = lean_unbox_usize(v_stop_2247_);
lean_dec(v_stop_2247_);
v_res_2253_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(v_as_2245_, v_i_boxed_2251_, v_stop_boxed_2252_, v_b_2248_, v___y_2249_);
lean_dec_ref(v___y_2249_);
lean_dec_ref(v_as_2245_);
return v_res_2253_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(lean_object* v___x_2254_, lean_object* v_l_2255_, lean_object* v_r_2256_){
_start:
{
lean_object* v___x_2257_; lean_object* v___x_2258_; uint8_t v___x_2259_; 
v___x_2257_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v___x_2254_, v_l_2255_);
v___x_2258_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v___x_2254_, v_r_2256_);
v___x_2259_ = lean_nat_dec_lt(v___x_2257_, v___x_2258_);
lean_dec(v___x_2258_);
lean_dec(v___x_2257_);
return v___x_2259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0___boxed(lean_object* v___x_2260_, lean_object* v_l_2261_, lean_object* v_r_2262_){
_start:
{
uint8_t v_res_2263_; lean_object* v_r_2264_; 
v_res_2263_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_2260_, v_l_2261_, v_r_2262_);
lean_dec(v_r_2262_);
lean_dec(v_l_2261_);
lean_dec(v___x_2260_);
v_r_2264_ = lean_box(v_res_2263_);
return v_r_2264_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(lean_object* v___x_2265_, lean_object* v_as_2266_, size_t v_lo_2267_, size_t v_hi_2268_, size_t v_i_2269_, size_t v_k_2270_){
_start:
{
uint8_t v___x_2271_; 
v___x_2271_ = lean_usize_dec_lt(v_k_2270_, v_hi_2268_);
if (v___x_2271_ == 0)
{
uint8_t v___x_2272_; 
v___x_2272_ = lean_usize_dec_eq(v_lo_2267_, v_hi_2268_);
if (v___x_2272_ == 0)
{
lean_object* v_as_2273_; uint8_t v___x_2274_; 
v_as_2273_ = lean_array_uswap(v_as_2266_, v_i_2269_, v_hi_2268_);
v___x_2274_ = lean_usize_dec_le(v_hi_2268_, v_i_2269_);
if (v___x_2274_ == 0)
{
lean_object* v___x_2275_; size_t v___x_2276_; size_t v___x_2277_; 
v___x_2275_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___x_2265_, v_as_2273_, v_lo_2267_, v_i_2269_, v_lo_2267_, v_lo_2267_);
v___x_2276_ = ((size_t)1ULL);
v___x_2277_ = lean_usize_add(v_i_2269_, v___x_2276_);
v_as_2266_ = v___x_2275_;
v_lo_2267_ = v___x_2277_;
v_i_2269_ = v___x_2277_;
v_k_2270_ = v___x_2277_;
goto _start;
}
else
{
return v_as_2273_;
}
}
else
{
return v_as_2266_;
}
}
else
{
lean_object* v___y_2280_; uint8_t v___x_2292_; 
v___x_2292_ = lean_usize_dec_eq(v_k_2270_, v_lo_2267_);
if (v___x_2292_ == 0)
{
v___y_2280_ = v_as_2266_;
goto v___jp_2279_;
}
else
{
size_t v___x_2293_; size_t v___x_2294_; size_t v___x_2295_; size_t v_mid_2296_; lean_object* v___y_2298_; lean_object* v___y_2304_; lean_object* v___x_2309_; lean_object* v___x_2310_; uint8_t v___x_2311_; 
v___x_2293_ = lean_usize_sub(v_hi_2268_, v_lo_2267_);
v___x_2294_ = ((size_t)1ULL);
v___x_2295_ = lean_usize_shift_right(v___x_2293_, v___x_2294_);
v_mid_2296_ = lean_usize_add(v_lo_2267_, v___x_2295_);
v___x_2309_ = lean_array_uget_borrowed(v_as_2266_, v_mid_2296_);
v___x_2310_ = lean_array_uget_borrowed(v_as_2266_, v_lo_2267_);
v___x_2311_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_2265_, v___x_2309_, v___x_2310_);
if (v___x_2311_ == 0)
{
v___y_2304_ = v_as_2266_;
goto v___jp_2303_;
}
else
{
lean_object* v___x_2312_; 
v___x_2312_ = lean_array_uswap(v_as_2266_, v_lo_2267_, v_mid_2296_);
v___y_2304_ = v___x_2312_;
goto v___jp_2303_;
}
v___jp_2297_:
{
lean_object* v___x_2299_; lean_object* v___x_2300_; uint8_t v___x_2301_; 
v___x_2299_ = lean_array_uget_borrowed(v___y_2298_, v_mid_2296_);
v___x_2300_ = lean_array_uget_borrowed(v___y_2298_, v_hi_2268_);
v___x_2301_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_2265_, v___x_2299_, v___x_2300_);
if (v___x_2301_ == 0)
{
v___y_2280_ = v___y_2298_;
goto v___jp_2279_;
}
else
{
lean_object* v___x_2302_; 
v___x_2302_ = lean_array_uswap(v___y_2298_, v_mid_2296_, v_hi_2268_);
v___y_2280_ = v___x_2302_;
goto v___jp_2279_;
}
}
v___jp_2303_:
{
lean_object* v___x_2305_; lean_object* v___x_2306_; uint8_t v___x_2307_; 
v___x_2305_ = lean_array_uget_borrowed(v___y_2304_, v_hi_2268_);
v___x_2306_ = lean_array_uget_borrowed(v___y_2304_, v_lo_2267_);
v___x_2307_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_2265_, v___x_2305_, v___x_2306_);
if (v___x_2307_ == 0)
{
v___y_2298_ = v___y_2304_;
goto v___jp_2297_;
}
else
{
lean_object* v___x_2308_; 
v___x_2308_ = lean_array_uswap(v___y_2304_, v_lo_2267_, v_hi_2268_);
v___y_2298_ = v___x_2308_;
goto v___jp_2297_;
}
}
}
v___jp_2279_:
{
lean_object* v___x_2281_; lean_object* v___x_2282_; uint8_t v___x_2283_; 
v___x_2281_ = lean_array_uget_borrowed(v___y_2280_, v_k_2270_);
v___x_2282_ = lean_array_uget_borrowed(v___y_2280_, v_hi_2268_);
v___x_2283_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_2265_, v___x_2281_, v___x_2282_);
if (v___x_2283_ == 0)
{
size_t v___x_2284_; size_t v___x_2285_; 
v___x_2284_ = ((size_t)1ULL);
v___x_2285_ = lean_usize_add(v_k_2270_, v___x_2284_);
v_as_2266_ = v___y_2280_;
v_k_2270_ = v___x_2285_;
goto _start;
}
else
{
lean_object* v___x_2287_; size_t v___x_2288_; size_t v___x_2289_; size_t v___x_2290_; 
v___x_2287_ = lean_array_uswap(v___y_2280_, v_i_2269_, v_k_2270_);
v___x_2288_ = ((size_t)1ULL);
v___x_2289_ = lean_usize_add(v_i_2269_, v___x_2288_);
v___x_2290_ = lean_usize_add(v_k_2270_, v___x_2288_);
v_as_2266_ = v___x_2287_;
v_i_2269_ = v___x_2289_;
v_k_2270_ = v___x_2290_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___boxed(lean_object* v___x_2313_, lean_object* v_as_2314_, lean_object* v_lo_2315_, lean_object* v_hi_2316_, lean_object* v_i_2317_, lean_object* v_k_2318_){
_start:
{
size_t v_lo_boxed_2319_; size_t v_hi_boxed_2320_; size_t v_i_boxed_2321_; size_t v_k_boxed_2322_; lean_object* v_res_2323_; 
v_lo_boxed_2319_ = lean_unbox_usize(v_lo_2315_);
lean_dec(v_lo_2315_);
v_hi_boxed_2320_ = lean_unbox_usize(v_hi_2316_);
lean_dec(v_hi_2316_);
v_i_boxed_2321_ = lean_unbox_usize(v_i_2317_);
lean_dec(v_i_2317_);
v_k_boxed_2322_ = lean_unbox_usize(v_k_2318_);
lean_dec(v_k_2318_);
v_res_2323_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___x_2313_, v_as_2314_, v_lo_boxed_2319_, v_hi_boxed_2320_, v_i_boxed_2321_, v_k_boxed_2322_);
lean_dec(v___x_2313_);
return v_res_2323_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(lean_object* v___y_2324_){
_start:
{
lean_object* v___x_2326_; lean_object* v_ngen_2327_; lean_object* v_namePrefix_2328_; lean_object* v_idx_2329_; lean_object* v___x_2331_; uint8_t v_isShared_2332_; uint8_t v_isSharedCheck_2359_; 
v___x_2326_ = lean_st_ref_get(v___y_2324_);
v_ngen_2327_ = lean_ctor_get(v___x_2326_, 2);
lean_inc_ref(v_ngen_2327_);
lean_dec(v___x_2326_);
v_namePrefix_2328_ = lean_ctor_get(v_ngen_2327_, 0);
v_idx_2329_ = lean_ctor_get(v_ngen_2327_, 1);
v_isSharedCheck_2359_ = !lean_is_exclusive(v_ngen_2327_);
if (v_isSharedCheck_2359_ == 0)
{
v___x_2331_ = v_ngen_2327_;
v_isShared_2332_ = v_isSharedCheck_2359_;
goto v_resetjp_2330_;
}
else
{
lean_inc(v_idx_2329_);
lean_inc(v_namePrefix_2328_);
lean_dec(v_ngen_2327_);
v___x_2331_ = lean_box(0);
v_isShared_2332_ = v_isSharedCheck_2359_;
goto v_resetjp_2330_;
}
v_resetjp_2330_:
{
lean_object* v_r_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2337_; 
lean_inc(v_idx_2329_);
lean_inc(v_namePrefix_2328_);
v_r_2333_ = l_Lean_Name_num___override(v_namePrefix_2328_, v_idx_2329_);
v___x_2334_ = lean_unsigned_to_nat(1u);
v___x_2335_ = lean_nat_add(v_idx_2329_, v___x_2334_);
lean_dec(v_idx_2329_);
if (v_isShared_2332_ == 0)
{
lean_ctor_set(v___x_2331_, 1, v___x_2335_);
v___x_2337_ = v___x_2331_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2358_; 
v_reuseFailAlloc_2358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2358_, 0, v_namePrefix_2328_);
lean_ctor_set(v_reuseFailAlloc_2358_, 1, v___x_2335_);
v___x_2337_ = v_reuseFailAlloc_2358_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
lean_object* v___x_2338_; lean_object* v_env_2339_; lean_object* v_nextMacroScope_2340_; lean_object* v_auxDeclNGen_2341_; lean_object* v_traceState_2342_; lean_object* v_cache_2343_; lean_object* v_recordedDeps_2344_; lean_object* v_messages_2345_; lean_object* v_infoState_2346_; lean_object* v_snapshotTasks_2347_; lean_object* v___x_2349_; uint8_t v_isShared_2350_; uint8_t v_isSharedCheck_2356_; 
v___x_2338_ = lean_st_ref_take(v___y_2324_);
v_env_2339_ = lean_ctor_get(v___x_2338_, 0);
v_nextMacroScope_2340_ = lean_ctor_get(v___x_2338_, 1);
v_auxDeclNGen_2341_ = lean_ctor_get(v___x_2338_, 3);
v_traceState_2342_ = lean_ctor_get(v___x_2338_, 4);
v_cache_2343_ = lean_ctor_get(v___x_2338_, 5);
v_recordedDeps_2344_ = lean_ctor_get(v___x_2338_, 6);
v_messages_2345_ = lean_ctor_get(v___x_2338_, 7);
v_infoState_2346_ = lean_ctor_get(v___x_2338_, 8);
v_snapshotTasks_2347_ = lean_ctor_get(v___x_2338_, 9);
v_isSharedCheck_2356_ = !lean_is_exclusive(v___x_2338_);
if (v_isSharedCheck_2356_ == 0)
{
lean_object* v_unused_2357_; 
v_unused_2357_ = lean_ctor_get(v___x_2338_, 2);
lean_dec(v_unused_2357_);
v___x_2349_ = v___x_2338_;
v_isShared_2350_ = v_isSharedCheck_2356_;
goto v_resetjp_2348_;
}
else
{
lean_inc(v_snapshotTasks_2347_);
lean_inc(v_infoState_2346_);
lean_inc(v_messages_2345_);
lean_inc(v_recordedDeps_2344_);
lean_inc(v_cache_2343_);
lean_inc(v_traceState_2342_);
lean_inc(v_auxDeclNGen_2341_);
lean_inc(v_nextMacroScope_2340_);
lean_inc(v_env_2339_);
lean_dec(v___x_2338_);
v___x_2349_ = lean_box(0);
v_isShared_2350_ = v_isSharedCheck_2356_;
goto v_resetjp_2348_;
}
v_resetjp_2348_:
{
lean_object* v___x_2352_; 
if (v_isShared_2350_ == 0)
{
lean_ctor_set(v___x_2349_, 2, v___x_2337_);
v___x_2352_ = v___x_2349_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2355_; 
v_reuseFailAlloc_2355_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2355_, 0, v_env_2339_);
lean_ctor_set(v_reuseFailAlloc_2355_, 1, v_nextMacroScope_2340_);
lean_ctor_set(v_reuseFailAlloc_2355_, 2, v___x_2337_);
lean_ctor_set(v_reuseFailAlloc_2355_, 3, v_auxDeclNGen_2341_);
lean_ctor_set(v_reuseFailAlloc_2355_, 4, v_traceState_2342_);
lean_ctor_set(v_reuseFailAlloc_2355_, 5, v_cache_2343_);
lean_ctor_set(v_reuseFailAlloc_2355_, 6, v_recordedDeps_2344_);
lean_ctor_set(v_reuseFailAlloc_2355_, 7, v_messages_2345_);
lean_ctor_set(v_reuseFailAlloc_2355_, 8, v_infoState_2346_);
lean_ctor_set(v_reuseFailAlloc_2355_, 9, v_snapshotTasks_2347_);
v___x_2352_ = v_reuseFailAlloc_2355_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
lean_object* v___x_2353_; lean_object* v___x_2354_; 
v___x_2353_ = lean_st_ref_put(v___y_2324_, v___x_2352_);
v___x_2354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2354_, 0, v_r_2333_);
return v___x_2354_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg___boxed(lean_object* v___y_2360_, lean_object* v___y_2361_){
_start:
{
lean_object* v_res_2362_; 
v_res_2362_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(v___y_2360_);
lean_dec(v___y_2360_);
return v_res_2362_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_){
_start:
{
lean_object* v___x_2372_; lean_object* v_a_2373_; lean_object* v___x_2375_; uint8_t v_isShared_2376_; uint8_t v_isSharedCheck_2380_; 
v___x_2372_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(v___y_2370_);
v_a_2373_ = lean_ctor_get(v___x_2372_, 0);
v_isSharedCheck_2380_ = !lean_is_exclusive(v___x_2372_);
if (v_isSharedCheck_2380_ == 0)
{
v___x_2375_ = v___x_2372_;
v_isShared_2376_ = v_isSharedCheck_2380_;
goto v_resetjp_2374_;
}
else
{
lean_inc(v_a_2373_);
lean_dec(v___x_2372_);
v___x_2375_ = lean_box(0);
v_isShared_2376_ = v_isSharedCheck_2380_;
goto v_resetjp_2374_;
}
v_resetjp_2374_:
{
lean_object* v___x_2378_; 
if (v_isShared_2376_ == 0)
{
v___x_2378_ = v___x_2375_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v_a_2373_);
v___x_2378_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
return v___x_2378_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2___boxed(lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_){
_start:
{
lean_object* v_res_2390_; 
v_res_2390_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(v___y_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_);
lean_dec(v___y_2388_);
lean_dec_ref(v___y_2387_);
lean_dec(v___y_2386_);
lean_dec_ref(v___y_2385_);
lean_dec(v___y_2384_);
lean_dec_ref(v___y_2383_);
lean_dec(v___y_2382_);
lean_dec_ref(v___y_2381_);
return v_res_2390_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7(void){
_start:
{
lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; 
v___x_2403_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__6));
v___x_2404_ = lean_box(1);
v___x_2405_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_2404_, v___x_2403_);
return v___x_2405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn(lean_object* v_lvl_2406_, lean_object* v_exType_2407_, lean_object* v_binderName_x3f_2408_, lean_object* v_eps_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_){
_start:
{
lean_object* v___x_2419_; lean_object* v___y_2421_; lean_object* v___y_2422_; uint8_t v___y_2423_; lean_object* v___y_2424_; lean_object* v___y_2425_; lean_object* v___y_2426_; uint8_t v___y_2427_; uint8_t v___y_2428_; lean_object* v___y_2429_; lean_object* v___y_2503_; lean_object* v___y_2504_; lean_object* v___y_2545_; lean_object* v___y_2546_; lean_object* v___y_2547_; lean_object* v___y_2548_; lean_object* v___y_2549_; lean_object* v___y_2550_; lean_object* v___y_2551_; lean_object* v___y_2560_; lean_object* v___y_2561_; lean_object* v___y_2562_; lean_object* v___y_2563_; lean_object* v___y_2564_; lean_object* v___y_2565_; lean_object* v___y_2566_; lean_object* v_a_2569_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2419_ = lean_unsigned_to_nat(0u);
v___x_2577_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__6));
v___x_2578_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7);
v___x_2579_ = lean_st_mk_ref(v___x_2578_);
lean_inc_ref(v_eps_2409_);
v___x_2580_ = l_Lean_Expr_collectFVars(v_eps_2409_, v___x_2579_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_);
if (lean_ptr_tag(v___x_2580_) == 0)
{
lean_object* v___x_2581_; lean_object* v_fvarIds_2582_; lean_object* v___x_2583_; uint8_t v___x_2584_; 
lean_dec_ref_known(v___x_2580_, 1);
v___x_2581_ = lean_st_ref_get(v___x_2579_);
lean_dec(v___x_2579_);
v_fvarIds_2582_ = lean_ctor_get(v___x_2581_, 2);
lean_inc_ref(v_fvarIds_2582_);
lean_dec(v___x_2581_);
v___x_2583_ = lean_array_get_size(v_fvarIds_2582_);
v___x_2584_ = lean_nat_dec_lt(v___x_2419_, v___x_2583_);
if (v___x_2584_ == 0)
{
lean_dec_ref(v_fvarIds_2582_);
v_a_2569_ = v___x_2577_;
goto v___jp_2568_;
}
else
{
size_t v___x_2585_; size_t v___x_2586_; lean_object* v___x_2587_; 
v___x_2585_ = ((size_t)0ULL);
v___x_2586_ = lean_usize_of_nat(v___x_2583_);
v___x_2587_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(v_fvarIds_2582_, v___x_2585_, v___x_2586_, v___x_2577_, v_a_2410_);
lean_dec_ref(v_fvarIds_2582_);
if (lean_ptr_tag(v___x_2587_) == 0)
{
lean_object* v_a_2588_; 
v_a_2588_ = lean_ctor_get(v___x_2587_, 0);
lean_inc(v_a_2588_);
lean_dec_ref_known(v___x_2587_, 1);
v_a_2569_ = v_a_2588_;
goto v___jp_2568_;
}
else
{
lean_object* v_a_2589_; lean_object* v___x_2591_; uint8_t v_isShared_2592_; uint8_t v_isSharedCheck_2596_; 
lean_dec_ref(v_eps_2409_);
lean_dec(v_binderName_x3f_2408_);
lean_dec_ref(v_exType_2407_);
lean_dec(v_lvl_2406_);
v_a_2589_ = lean_ctor_get(v___x_2587_, 0);
v_isSharedCheck_2596_ = !lean_is_exclusive(v___x_2587_);
if (v_isSharedCheck_2596_ == 0)
{
v___x_2591_ = v___x_2587_;
v_isShared_2592_ = v_isSharedCheck_2596_;
goto v_resetjp_2590_;
}
else
{
lean_inc(v_a_2589_);
lean_dec(v___x_2587_);
v___x_2591_ = lean_box(0);
v_isShared_2592_ = v_isSharedCheck_2596_;
goto v_resetjp_2590_;
}
v_resetjp_2590_:
{
lean_object* v___x_2594_; 
if (v_isShared_2592_ == 0)
{
v___x_2594_ = v___x_2591_;
goto v_reusejp_2593_;
}
else
{
lean_object* v_reuseFailAlloc_2595_; 
v_reuseFailAlloc_2595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2595_, 0, v_a_2589_);
v___x_2594_ = v_reuseFailAlloc_2595_;
goto v_reusejp_2593_;
}
v_reusejp_2593_:
{
return v___x_2594_;
}
}
}
}
}
else
{
lean_object* v_a_2597_; lean_object* v___x_2599_; uint8_t v_isShared_2600_; uint8_t v_isSharedCheck_2604_; 
lean_dec(v___x_2579_);
lean_dec_ref(v_eps_2409_);
lean_dec(v_binderName_x3f_2408_);
lean_dec_ref(v_exType_2407_);
lean_dec(v_lvl_2406_);
v_a_2597_ = lean_ctor_get(v___x_2580_, 0);
v_isSharedCheck_2604_ = !lean_is_exclusive(v___x_2580_);
if (v_isSharedCheck_2604_ == 0)
{
v___x_2599_ = v___x_2580_;
v_isShared_2600_ = v_isSharedCheck_2604_;
goto v_resetjp_2598_;
}
else
{
lean_inc(v_a_2597_);
lean_dec(v___x_2580_);
v___x_2599_ = lean_box(0);
v_isShared_2600_ = v_isSharedCheck_2604_;
goto v_resetjp_2598_;
}
v_resetjp_2598_:
{
lean_object* v___x_2602_; 
if (v_isShared_2600_ == 0)
{
v___x_2602_ = v___x_2599_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v_a_2597_);
v___x_2602_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
return v___x_2602_;
}
}
}
v___jp_2420_:
{
uint8_t v___x_2430_; uint8_t v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; 
v___x_2430_ = 0;
v___x_2431_ = 0;
lean_inc(v___y_2425_);
v___x_2432_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2432_, 0, v___x_2419_);
lean_ctor_set(v___x_2432_, 1, v___y_2425_);
lean_ctor_set(v___x_2432_, 2, v___y_2429_);
lean_ctor_set(v___x_2432_, 3, v___y_2424_);
lean_ctor_set_uint8(v___x_2432_, sizeof(void*)*4, v___x_2430_);
lean_ctor_set_uint8(v___x_2432_, sizeof(void*)*4 + 1, v___x_2431_);
v___x_2433_ = l_Lean_mkFVar(v___y_2425_);
v___x_2434_ = l_Lean_mkAppN(v___x_2433_, v___y_2421_);
v___x_2435_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(v_a_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_);
if (lean_ptr_tag(v___x_2435_) == 0)
{
lean_object* v_a_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; 
v_a_2436_ = lean_ctor_get(v___x_2435_, 0);
lean_inc(v_a_2436_);
lean_dec_ref_known(v___x_2435_, 1);
v___x_2437_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__1));
v___x_2438_ = lean_box(0);
v___x_2439_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2439_, 0, v_lvl_2406_);
lean_ctor_set(v___x_2439_, 1, v___x_2438_);
lean_inc_ref(v___x_2439_);
v___x_2440_ = l_Lean_mkConst(v___x_2437_, v___x_2439_);
lean_inc_ref(v___x_2434_);
lean_inc_ref(v_eps_2409_);
lean_inc_ref(v_exType_2407_);
v___x_2441_ = l_Lean_mkApp3(v___x_2440_, v_exType_2407_, v_eps_2409_, v___x_2434_);
v___x_2442_ = l_Lean_Meta_mkForallFVars(v___y_2421_, v___x_2441_, v___y_2427_, v___y_2428_, v___y_2428_, v___y_2423_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_);
if (lean_ptr_tag(v___x_2442_) == 0)
{
lean_object* v_a_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; 
v_a_2443_ = lean_ctor_get(v___x_2442_, 0);
lean_inc(v_a_2443_);
lean_dec_ref_known(v___x_2442_, 1);
v___x_2444_ = lean_box(0);
lean_inc(v_a_2436_);
v___x_2445_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2445_, 0, v___y_2426_);
lean_ctor_set(v___x_2445_, 1, v_a_2436_);
lean_ctor_set(v___x_2445_, 2, v___x_2444_);
lean_ctor_set(v___x_2445_, 3, v_a_2443_);
lean_ctor_set_uint8(v___x_2445_, sizeof(void*)*4, v___x_2430_);
lean_ctor_set_uint8(v___x_2445_, sizeof(void*)*4 + 1, v___x_2431_);
v___x_2446_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__3));
v___x_2447_ = l_Lean_mkConst(v___x_2446_, v___x_2439_);
v___x_2448_ = l_Lean_mkAppB(v___x_2447_, v_exType_2407_, v_eps_2409_);
v___x_2449_ = l_Lean_Meta_mkLambdaFVars(v___y_2421_, v___x_2448_, v___y_2427_, v___y_2428_, v___y_2427_, v___y_2428_, v___y_2423_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_);
if (lean_ptr_tag(v___x_2449_) == 0)
{
lean_object* v_a_2450_; lean_object* v___x_2452_; uint8_t v_isShared_2453_; uint8_t v_isSharedCheck_2477_; 
v_a_2450_ = lean_ctor_get(v___x_2449_, 0);
v_isSharedCheck_2477_ = !lean_is_exclusive(v___x_2449_);
if (v_isSharedCheck_2477_ == 0)
{
v___x_2452_ = v___x_2449_;
v_isShared_2453_ = v_isSharedCheck_2477_;
goto v_resetjp_2451_;
}
else
{
lean_inc(v_a_2450_);
lean_dec(v___x_2449_);
v___x_2452_ = lean_box(0);
v_isShared_2453_ = v_isSharedCheck_2477_;
goto v_resetjp_2451_;
}
v_resetjp_2451_:
{
lean_object* v___x_2454_; lean_object* v_skFnDecls_2455_; lean_object* v_skFnValues_2456_; lean_object* v_skHypDecls_2457_; lean_object* v_skHypProofs_2458_; lean_object* v___x_2460_; uint8_t v_isShared_2461_; uint8_t v_isSharedCheck_2476_; 
v___x_2454_ = lean_st_ref_take(v_a_2411_);
v_skFnDecls_2455_ = lean_ctor_get(v___x_2454_, 0);
v_skFnValues_2456_ = lean_ctor_get(v___x_2454_, 1);
v_skHypDecls_2457_ = lean_ctor_get(v___x_2454_, 2);
v_skHypProofs_2458_ = lean_ctor_get(v___x_2454_, 3);
v_isSharedCheck_2476_ = !lean_is_exclusive(v___x_2454_);
if (v_isSharedCheck_2476_ == 0)
{
v___x_2460_ = v___x_2454_;
v_isShared_2461_ = v_isSharedCheck_2476_;
goto v_resetjp_2459_;
}
else
{
lean_inc(v_skHypProofs_2458_);
lean_inc(v_skHypDecls_2457_);
lean_inc(v_skFnValues_2456_);
lean_inc(v_skFnDecls_2455_);
lean_dec(v___x_2454_);
v___x_2460_ = lean_box(0);
v_isShared_2461_ = v_isSharedCheck_2476_;
goto v_resetjp_2459_;
}
v_resetjp_2459_:
{
lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2467_; 
v___x_2462_ = lean_array_push(v_skFnDecls_2455_, v___x_2432_);
v___x_2463_ = lean_array_push(v_skFnValues_2456_, v___y_2422_);
v___x_2464_ = lean_array_push(v_skHypDecls_2457_, v___x_2445_);
v___x_2465_ = lean_array_push(v_skHypProofs_2458_, v_a_2450_);
if (v_isShared_2461_ == 0)
{
lean_ctor_set(v___x_2460_, 3, v___x_2465_);
lean_ctor_set(v___x_2460_, 2, v___x_2464_);
lean_ctor_set(v___x_2460_, 1, v___x_2463_);
lean_ctor_set(v___x_2460_, 0, v___x_2462_);
v___x_2467_ = v___x_2460_;
goto v_reusejp_2466_;
}
else
{
lean_object* v_reuseFailAlloc_2475_; 
v_reuseFailAlloc_2475_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2475_, 0, v___x_2462_);
lean_ctor_set(v_reuseFailAlloc_2475_, 1, v___x_2463_);
lean_ctor_set(v_reuseFailAlloc_2475_, 2, v___x_2464_);
lean_ctor_set(v_reuseFailAlloc_2475_, 3, v___x_2465_);
v___x_2467_ = v_reuseFailAlloc_2475_;
goto v_reusejp_2466_;
}
v_reusejp_2466_:
{
lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2473_; 
v___x_2468_ = lean_st_ref_put(v_a_2411_, v___x_2467_);
v___x_2469_ = l_Lean_mkFVar(v_a_2436_);
v___x_2470_ = l_Lean_mkAppN(v___x_2469_, v___y_2421_);
lean_dec_ref(v___y_2421_);
v___x_2471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2434_);
lean_ctor_set(v___x_2471_, 1, v___x_2470_);
if (v_isShared_2453_ == 0)
{
lean_ctor_set(v___x_2452_, 0, v___x_2471_);
v___x_2473_ = v___x_2452_;
goto v_reusejp_2472_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v___x_2471_);
v___x_2473_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2472_;
}
v_reusejp_2472_:
{
return v___x_2473_;
}
}
}
}
}
else
{
lean_object* v_a_2478_; lean_object* v___x_2480_; uint8_t v_isShared_2481_; uint8_t v_isSharedCheck_2485_; 
lean_dec_ref_known(v___x_2445_, 4);
lean_dec(v_a_2436_);
lean_dec_ref(v___x_2434_);
lean_dec_ref_known(v___x_2432_, 4);
lean_dec_ref(v___y_2422_);
lean_dec_ref(v___y_2421_);
v_a_2478_ = lean_ctor_get(v___x_2449_, 0);
v_isSharedCheck_2485_ = !lean_is_exclusive(v___x_2449_);
if (v_isSharedCheck_2485_ == 0)
{
v___x_2480_ = v___x_2449_;
v_isShared_2481_ = v_isSharedCheck_2485_;
goto v_resetjp_2479_;
}
else
{
lean_inc(v_a_2478_);
lean_dec(v___x_2449_);
v___x_2480_ = lean_box(0);
v_isShared_2481_ = v_isSharedCheck_2485_;
goto v_resetjp_2479_;
}
v_resetjp_2479_:
{
lean_object* v___x_2483_; 
if (v_isShared_2481_ == 0)
{
v___x_2483_ = v___x_2480_;
goto v_reusejp_2482_;
}
else
{
lean_object* v_reuseFailAlloc_2484_; 
v_reuseFailAlloc_2484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2484_, 0, v_a_2478_);
v___x_2483_ = v_reuseFailAlloc_2484_;
goto v_reusejp_2482_;
}
v_reusejp_2482_:
{
return v___x_2483_;
}
}
}
}
else
{
lean_object* v_a_2486_; lean_object* v___x_2488_; uint8_t v_isShared_2489_; uint8_t v_isSharedCheck_2493_; 
lean_dec_ref_known(v___x_2439_, 2);
lean_dec(v_a_2436_);
lean_dec_ref(v___x_2434_);
lean_dec_ref_known(v___x_2432_, 4);
lean_dec(v___y_2426_);
lean_dec_ref(v___y_2422_);
lean_dec_ref(v___y_2421_);
lean_dec_ref(v_eps_2409_);
lean_dec_ref(v_exType_2407_);
v_a_2486_ = lean_ctor_get(v___x_2442_, 0);
v_isSharedCheck_2493_ = !lean_is_exclusive(v___x_2442_);
if (v_isSharedCheck_2493_ == 0)
{
v___x_2488_ = v___x_2442_;
v_isShared_2489_ = v_isSharedCheck_2493_;
goto v_resetjp_2487_;
}
else
{
lean_inc(v_a_2486_);
lean_dec(v___x_2442_);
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
else
{
lean_object* v_a_2494_; lean_object* v___x_2496_; uint8_t v_isShared_2497_; uint8_t v_isSharedCheck_2501_; 
lean_dec_ref(v___x_2434_);
lean_dec_ref_known(v___x_2432_, 4);
lean_dec(v___y_2426_);
lean_dec_ref(v___y_2422_);
lean_dec_ref(v___y_2421_);
lean_dec_ref(v_eps_2409_);
lean_dec_ref(v_exType_2407_);
lean_dec(v_lvl_2406_);
v_a_2494_ = lean_ctor_get(v___x_2435_, 0);
v_isSharedCheck_2501_ = !lean_is_exclusive(v___x_2435_);
if (v_isSharedCheck_2501_ == 0)
{
v___x_2496_ = v___x_2435_;
v_isShared_2497_ = v_isSharedCheck_2501_;
goto v_resetjp_2495_;
}
else
{
lean_inc(v_a_2494_);
lean_dec(v___x_2435_);
v___x_2496_ = lean_box(0);
v_isShared_2497_ = v_isSharedCheck_2501_;
goto v_resetjp_2495_;
}
v_resetjp_2495_:
{
lean_object* v___x_2499_; 
if (v_isShared_2497_ == 0)
{
v___x_2499_ = v___x_2496_;
goto v_reusejp_2498_;
}
else
{
lean_object* v_reuseFailAlloc_2500_; 
v_reuseFailAlloc_2500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2500_, 0, v_a_2494_);
v___x_2499_ = v_reuseFailAlloc_2500_;
goto v_reusejp_2498_;
}
v_reusejp_2498_:
{
return v___x_2499_;
}
}
}
}
v___jp_2502_:
{
size_t v_sz_2505_; size_t v___x_2506_; lean_object* v___x_2507_; uint8_t v___x_2508_; uint8_t v___x_2509_; uint8_t v___x_2510_; lean_object* v___x_2511_; 
v_sz_2505_ = lean_array_size(v___y_2504_);
v___x_2506_ = ((size_t)0ULL);
v___x_2507_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1(v_sz_2505_, v___x_2506_, v___y_2504_);
v___x_2508_ = 0;
v___x_2509_ = 1;
v___x_2510_ = 1;
lean_inc_ref(v_eps_2409_);
v___x_2511_ = l_Lean_Meta_mkLambdaFVars(v___x_2507_, v_eps_2409_, v___x_2508_, v___x_2509_, v___x_2508_, v___x_2509_, v___x_2510_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_);
if (lean_ptr_tag(v___x_2511_) == 0)
{
lean_object* v_a_2512_; lean_object* v___x_2513_; 
v_a_2512_ = lean_ctor_get(v___x_2511_, 0);
lean_inc(v_a_2512_);
lean_dec_ref_known(v___x_2511_, 1);
lean_inc_ref(v_exType_2407_);
v___x_2513_ = l_Lean_Meta_mkForallFVars(v___x_2507_, v_exType_2407_, v___x_2508_, v___x_2509_, v___x_2509_, v___x_2510_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_);
if (lean_ptr_tag(v___x_2513_) == 0)
{
lean_object* v_a_2514_; lean_object* v___x_2515_; 
v_a_2514_ = lean_ctor_get(v___x_2513_, 0);
lean_inc(v_a_2514_);
lean_dec_ref_known(v___x_2513_, 1);
v___x_2515_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(v_a_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_);
if (lean_ptr_tag(v___x_2515_) == 0)
{
if (!lean_is_scalar(v_binderName_x3f_2408_))
{
lean_object* v_a_2518_; lean_object* v_val_2519_; 
v_a_2518_ = lean_ctor_get(v___x_2515_, 0);
lean_inc(v_a_2518_);
lean_dec_ref_known(v___x_2515_, 1);
v_val_2519_ = lean_ctor_get(v_binderName_x3f_2408_, 0);
lean_inc(v_val_2519_);
lean_dec_ref_known(v_binderName_x3f_2408_, 1);
v___y_2421_ = v___x_2507_;
v___y_2422_ = v_a_2512_;
v___y_2423_ = v___x_2510_;
v___y_2424_ = v_a_2514_;
v___y_2425_ = v_a_2518_;
v___y_2426_ = v___y_2503_;
v___y_2427_ = v___x_2508_;
v___y_2428_ = v___x_2509_;
v___y_2429_ = v_val_2519_;
goto v___jp_2420_;
}
else
{
lean_object* v_a_2516_; lean_object* v___x_2517_; 
v_a_2516_ = lean_ctor_get(v___x_2515_, 0);
lean_inc(v_a_2516_);
lean_dec_ref_known(v___x_2515_, 1);
v___x_2517_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__5));
v___y_2421_ = v___x_2507_;
v___y_2422_ = v_a_2512_;
v___y_2423_ = v___x_2510_;
v___y_2424_ = v_a_2514_;
v___y_2425_ = v_a_2516_;
v___y_2426_ = v___y_2503_;
v___y_2427_ = v___x_2508_;
v___y_2428_ = v___x_2509_;
v___y_2429_ = v___x_2517_;
goto v___jp_2420_;
}
}
else
{
lean_object* v_a_2520_; lean_object* v___x_2522_; uint8_t v_isShared_2523_; uint8_t v_isSharedCheck_2527_; 
lean_dec(v_a_2514_);
lean_dec(v_a_2512_);
lean_dec_ref(v___x_2507_);
lean_dec(v___y_2503_);
lean_dec_ref(v_eps_2409_);
lean_dec(v_binderName_x3f_2408_);
lean_dec_ref(v_exType_2407_);
lean_dec(v_lvl_2406_);
v_a_2520_ = lean_ctor_get(v___x_2515_, 0);
v_isSharedCheck_2527_ = !lean_is_exclusive(v___x_2515_);
if (v_isSharedCheck_2527_ == 0)
{
v___x_2522_ = v___x_2515_;
v_isShared_2523_ = v_isSharedCheck_2527_;
goto v_resetjp_2521_;
}
else
{
lean_inc(v_a_2520_);
lean_dec(v___x_2515_);
v___x_2522_ = lean_box(0);
v_isShared_2523_ = v_isSharedCheck_2527_;
goto v_resetjp_2521_;
}
v_resetjp_2521_:
{
lean_object* v___x_2525_; 
if (v_isShared_2523_ == 0)
{
v___x_2525_ = v___x_2522_;
goto v_reusejp_2524_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v_a_2520_);
v___x_2525_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2524_;
}
v_reusejp_2524_:
{
return v___x_2525_;
}
}
}
}
else
{
lean_object* v_a_2528_; lean_object* v___x_2530_; uint8_t v_isShared_2531_; uint8_t v_isSharedCheck_2535_; 
lean_dec(v_a_2512_);
lean_dec_ref(v___x_2507_);
lean_dec(v___y_2503_);
lean_dec_ref(v_eps_2409_);
lean_dec(v_binderName_x3f_2408_);
lean_dec_ref(v_exType_2407_);
lean_dec(v_lvl_2406_);
v_a_2528_ = lean_ctor_get(v___x_2513_, 0);
v_isSharedCheck_2535_ = !lean_is_exclusive(v___x_2513_);
if (v_isSharedCheck_2535_ == 0)
{
v___x_2530_ = v___x_2513_;
v_isShared_2531_ = v_isSharedCheck_2535_;
goto v_resetjp_2529_;
}
else
{
lean_inc(v_a_2528_);
lean_dec(v___x_2513_);
v___x_2530_ = lean_box(0);
v_isShared_2531_ = v_isSharedCheck_2535_;
goto v_resetjp_2529_;
}
v_resetjp_2529_:
{
lean_object* v___x_2533_; 
if (v_isShared_2531_ == 0)
{
v___x_2533_ = v___x_2530_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2534_; 
v_reuseFailAlloc_2534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2534_, 0, v_a_2528_);
v___x_2533_ = v_reuseFailAlloc_2534_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
return v___x_2533_;
}
}
}
}
else
{
lean_object* v_a_2536_; lean_object* v___x_2538_; uint8_t v_isShared_2539_; uint8_t v_isSharedCheck_2543_; 
lean_dec_ref(v___x_2507_);
lean_dec(v___y_2503_);
lean_dec_ref(v_eps_2409_);
lean_dec(v_binderName_x3f_2408_);
lean_dec_ref(v_exType_2407_);
lean_dec(v_lvl_2406_);
v_a_2536_ = lean_ctor_get(v___x_2511_, 0);
v_isSharedCheck_2543_ = !lean_is_exclusive(v___x_2511_);
if (v_isSharedCheck_2543_ == 0)
{
v___x_2538_ = v___x_2511_;
v_isShared_2539_ = v_isSharedCheck_2543_;
goto v_resetjp_2537_;
}
else
{
lean_inc(v_a_2536_);
lean_dec(v___x_2511_);
v___x_2538_ = lean_box(0);
v_isShared_2539_ = v_isSharedCheck_2543_;
goto v_resetjp_2537_;
}
v_resetjp_2537_:
{
lean_object* v___x_2541_; 
if (v_isShared_2539_ == 0)
{
v___x_2541_ = v___x_2538_;
goto v_reusejp_2540_;
}
else
{
lean_object* v_reuseFailAlloc_2542_; 
v_reuseFailAlloc_2542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2542_, 0, v_a_2536_);
v___x_2541_ = v_reuseFailAlloc_2542_;
goto v_reusejp_2540_;
}
v_reusejp_2540_:
{
return v___x_2541_;
}
}
}
}
v___jp_2544_:
{
size_t v___x_2552_; lean_object* v___x_2553_; uint8_t v___x_2554_; 
v___x_2552_ = lean_usize_of_nat(v___y_2550_);
v___x_2553_ = lean_usize_to_nat(v___x_2552_);
v___x_2554_ = lean_nat_dec_eq(v___x_2553_, v___y_2550_);
lean_dec(v___x_2553_);
if (v___x_2554_ == 0)
{
lean_object* v___x_2555_; 
lean_dec(v___y_2546_);
v___x_2555_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_2548_, v___y_2550_, v___y_2547_, v___y_2545_, v___y_2551_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2551_);
lean_dec(v___y_2550_);
v___y_2503_ = v___y_2549_;
v___y_2504_ = v___x_2555_;
goto v___jp_2502_;
}
else
{
size_t v_lo_2556_; size_t v_hi_2557_; lean_object* v___x_2558_; 
lean_dec(v___y_2550_);
lean_dec_ref(v___y_2548_);
v_lo_2556_ = lean_usize_of_nat(v___y_2545_);
lean_dec(v___y_2545_);
v_hi_2557_ = lean_usize_of_nat(v___y_2551_);
lean_dec(v___y_2551_);
v___x_2558_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___y_2546_, v___y_2547_, v_lo_2556_, v_hi_2557_, v_lo_2556_, v_lo_2556_);
lean_dec(v___y_2546_);
v___y_2503_ = v___y_2549_;
v___y_2504_ = v___x_2558_;
goto v___jp_2502_;
}
}
v___jp_2559_:
{
uint8_t v___x_2567_; 
v___x_2567_ = lean_nat_dec_le(v___y_2566_, v___y_2562_);
if (v___x_2567_ == 0)
{
lean_dec(v___y_2562_);
lean_inc(v___y_2566_);
v___y_2545_ = v___y_2566_;
v___y_2546_ = v___y_2560_;
v___y_2547_ = v___y_2561_;
v___y_2548_ = v___y_2563_;
v___y_2549_ = v___y_2565_;
v___y_2550_ = v___y_2564_;
v___y_2551_ = v___y_2566_;
goto v___jp_2544_;
}
else
{
v___y_2545_ = v___y_2566_;
v___y_2546_ = v___y_2560_;
v___y_2547_ = v___y_2561_;
v___y_2548_ = v___y_2563_;
v___y_2549_ = v___y_2565_;
v___y_2550_ = v___y_2564_;
v___y_2551_ = v___y_2562_;
goto v___jp_2544_;
}
}
v___jp_2568_:
{
lean_object* v___x_2570_; lean_object* v___x_2571_; uint8_t v___x_2572_; 
v___x_2570_ = lean_unsigned_to_nat(1u);
v___x_2571_ = lean_array_get_size(v_a_2569_);
v___x_2572_ = lean_nat_dec_eq(v___x_2571_, v___x_2419_);
if (v___x_2572_ == 0)
{
lean_object* v_universalFVars_2573_; lean_object* v___f_2574_; lean_object* v___x_2575_; uint8_t v___x_2576_; 
v_universalFVars_2573_ = lean_ctor_get(v_a_2410_, 0);
lean_inc(v_universalFVars_2573_);
v___f_2574_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2574_, 0, v_universalFVars_2573_);
v___x_2575_ = lean_nat_sub(v___x_2571_, v___x_2570_);
v___x_2576_ = lean_nat_dec_le(v___x_2419_, v___x_2575_);
if (v___x_2576_ == 0)
{
lean_inc(v___x_2575_);
lean_inc(v_universalFVars_2573_);
v___y_2560_ = v_universalFVars_2573_;
v___y_2561_ = v_a_2569_;
v___y_2562_ = v___x_2575_;
v___y_2563_ = v___f_2574_;
v___y_2564_ = v___x_2571_;
v___y_2565_ = v___x_2570_;
v___y_2566_ = v___x_2575_;
goto v___jp_2559_;
}
else
{
lean_inc(v_universalFVars_2573_);
v___y_2560_ = v_universalFVars_2573_;
v___y_2561_ = v_a_2569_;
v___y_2562_ = v___x_2575_;
v___y_2563_ = v___f_2574_;
v___y_2564_ = v___x_2571_;
v___y_2565_ = v___x_2570_;
v___y_2566_ = v___x_2419_;
goto v___jp_2559_;
}
}
else
{
v___y_2503_ = v___x_2570_;
v___y_2504_ = v_a_2569_;
goto v___jp_2502_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___boxed(lean_object* v_lvl_2605_, lean_object* v_exType_2606_, lean_object* v_binderName_x3f_2607_, lean_object* v_eps_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_, lean_object* v_a_2613_, lean_object* v_a_2614_, lean_object* v_a_2615_, lean_object* v_a_2616_, lean_object* v_a_2617_){
_start:
{
lean_object* v_res_2618_; 
v_res_2618_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn(v_lvl_2605_, v_exType_2606_, v_binderName_x3f_2607_, v_eps_2608_, v_a_2609_, v_a_2610_, v_a_2611_, v_a_2612_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_);
lean_dec(v_a_2616_);
lean_dec_ref(v_a_2615_);
lean_dec(v_a_2614_);
lean_dec_ref(v_a_2613_);
lean_dec(v_a_2612_);
lean_dec_ref(v_a_2611_);
lean_dec(v_a_2610_);
lean_dec_ref(v_a_2609_);
return v_res_2618_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0(lean_object* v_00_u03b2_2619_, lean_object* v_k_2620_, lean_object* v_t_2621_){
_start:
{
uint8_t v___x_2622_; 
v___x_2622_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(v_k_2620_, v_t_2621_);
return v___x_2622_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___boxed(lean_object* v_00_u03b2_2623_, lean_object* v_k_2624_, lean_object* v_t_2625_){
_start:
{
uint8_t v_res_2626_; lean_object* v_r_2627_; 
v_res_2626_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0(v_00_u03b2_2623_, v_k_2624_, v_t_2625_);
lean_dec(v_t_2625_);
lean_dec(v_k_2624_);
v_r_2627_ = lean_box(v_res_2626_);
return v_r_2627_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2(lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_){
_start:
{
lean_object* v___x_2637_; 
v___x_2637_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(v___y_2635_);
return v___x_2637_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___boxed(lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_){
_start:
{
lean_object* v_res_2647_; 
v_res_2647_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2(v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_, v___y_2643_, v___y_2644_, v___y_2645_);
lean_dec(v___y_2645_);
lean_dec_ref(v___y_2644_);
lean_dec(v___y_2643_);
lean_dec_ref(v___y_2642_);
lean_dec(v___y_2641_);
lean_dec_ref(v___y_2640_);
lean_dec(v___y_2639_);
lean_dec_ref(v___y_2638_);
return v_res_2647_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4(lean_object* v___x_2648_, lean_object* v_n_2649_, lean_object* v_as_2650_, size_t v_lo_2651_, size_t v_hi_2652_, size_t v_i_2653_, size_t v_k_2654_, lean_object* v_hli_2655_, lean_object* v_hik_2656_, lean_object* v_hkh_2657_, lean_object* v_hhn_2658_){
_start:
{
lean_object* v___x_2659_; 
v___x_2659_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___x_2648_, v_as_2650_, v_lo_2651_, v_hi_2652_, v_i_2653_, v_k_2654_);
return v___x_2659_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___boxed(lean_object* v___x_2660_, lean_object* v_n_2661_, lean_object* v_as_2662_, lean_object* v_lo_2663_, lean_object* v_hi_2664_, lean_object* v_i_2665_, lean_object* v_k_2666_, lean_object* v_hli_2667_, lean_object* v_hik_2668_, lean_object* v_hkh_2669_, lean_object* v_hhn_2670_){
_start:
{
size_t v_lo_boxed_2671_; size_t v_hi_boxed_2672_; size_t v_i_boxed_2673_; size_t v_k_boxed_2674_; lean_object* v_res_2675_; 
v_lo_boxed_2671_ = lean_unbox_usize(v_lo_2663_);
lean_dec(v_lo_2663_);
v_hi_boxed_2672_ = lean_unbox_usize(v_hi_2664_);
lean_dec(v_hi_2664_);
v_i_boxed_2673_ = lean_unbox_usize(v_i_2665_);
lean_dec(v_i_2665_);
v_k_boxed_2674_ = lean_unbox_usize(v_k_2666_);
lean_dec(v_k_2666_);
v_res_2675_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4(v___x_2660_, v_n_2661_, v_as_2662_, v_lo_boxed_2671_, v_hi_boxed_2672_, v_i_boxed_2673_, v_k_boxed_2674_, v_hli_2667_, v_hik_2668_, v_hkh_2669_, v_hhn_2670_);
lean_dec(v_n_2661_);
lean_dec(v___x_2660_);
return v_res_2675_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5(lean_object* v_as_2676_, size_t v_i_2677_, size_t v_stop_2678_, lean_object* v_b_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_){
_start:
{
lean_object* v___x_2689_; 
v___x_2689_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(v_as_2676_, v_i_2677_, v_stop_2678_, v_b_2679_, v___y_2680_);
return v___x_2689_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___boxed(lean_object* v_as_2690_, lean_object* v_i_2691_, lean_object* v_stop_2692_, lean_object* v_b_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_){
_start:
{
size_t v_i_boxed_2703_; size_t v_stop_boxed_2704_; lean_object* v_res_2705_; 
v_i_boxed_2703_ = lean_unbox_usize(v_i_2691_);
lean_dec(v_i_2691_);
v_stop_boxed_2704_ = lean_unbox_usize(v_stop_2692_);
lean_dec(v_stop_2692_);
v_res_2705_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5(v_as_2690_, v_i_boxed_2703_, v_stop_boxed_2704_, v_b_2693_, v___y_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_);
lean_dec(v___y_2701_);
lean_dec_ref(v___y_2700_);
lean_dec(v___y_2699_);
lean_dec_ref(v___y_2698_);
lean_dec(v___y_2697_);
lean_dec_ref(v___y_2696_);
lean_dec(v___y_2695_);
lean_dec_ref(v___y_2694_);
lean_dec_ref(v_as_2690_);
return v_res_2705_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2(void){
_start:
{
lean_object* v___x_2709_; lean_object* v___x_2710_; 
v___x_2709_ = lean_unsigned_to_nat(1u);
v___x_2710_ = l_Lean_Level_ofNat(v___x_2709_);
return v___x_2710_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; 
v___x_2711_ = lean_box(0);
v___x_2712_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2);
v___x_2713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2713_, 0, v___x_2712_);
lean_ctor_set(v___x_2713_, 1, v___x_2711_);
return v___x_2713_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4(void){
_start:
{
lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2714_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3);
v___x_2715_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2);
v___x_2716_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2716_, 0, v___x_2715_);
lean_ctor_set(v___x_2716_, 1, v___x_2714_);
return v___x_2716_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5(void){
_start:
{
lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; 
v___x_2717_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4);
v___x_2718_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__1));
v___x_2719_ = l_Lean_mkConst(v___x_2718_, v___x_2717_);
return v___x_2719_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0(lean_object* v_prop_2720_, lean_object* v_propToProp_2721_, lean_object* v_lhs_2722_, lean_object* v_lhs_x27_2723_, lean_object* v_op_2724_, lean_object* v_lhsEq_2725_){
_start:
{
lean_object* v___x_2726_; lean_object* v___x_2727_; 
v___x_2726_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5);
v___x_2727_ = l_Lean_mkApp6(v___x_2726_, v_prop_2720_, v_propToProp_2721_, v_lhs_2722_, v_lhs_x27_2723_, v_op_2724_, v_lhsEq_2725_);
return v___x_2727_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0(void){
_start:
{
lean_object* v___x_2728_; lean_object* v___x_2729_; 
v___x_2728_ = lean_unsigned_to_nat(0u);
v___x_2729_ = l_Lean_Level_ofNat(v___x_2728_);
return v___x_2729_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1(void){
_start:
{
lean_object* v___x_2730_; lean_object* v_prop_2731_; 
v___x_2730_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0);
v_prop_2731_ = l_Lean_mkSort(v___x_2730_);
return v_prop_2731_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4(void){
_start:
{
lean_object* v_prop_2735_; uint8_t v___x_2736_; lean_object* v___x_2737_; lean_object* v_propToProp_2738_; 
v_prop_2735_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1);
v___x_2736_ = 0;
v___x_2737_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__3));
v_propToProp_2738_ = l_Lean_mkForall(v___x_2737_, v___x_2736_, v_prop_2735_, v_prop_2735_);
return v_propToProp_2738_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7(void){
_start:
{
lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2742_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4);
v___x_2743_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__6));
v___x_2744_ = l_Lean_mkConst(v___x_2743_, v___x_2742_);
return v___x_2744_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10(void){
_start:
{
lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; 
v___x_2748_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4);
v___x_2749_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__9));
v___x_2750_ = l_Lean_mkConst(v___x_2749_, v___x_2748_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082(lean_object* v_op_2751_, lean_object* v_lhs_2752_, lean_object* v_lhs_x27_2753_, lean_object* v_rhs_2754_, lean_object* v_rhs_x27_2755_, lean_object* v_lhsEq_x3f_2756_, lean_object* v_rhsEq_x3f_2757_){
_start:
{
lean_object* v_prop_2758_; lean_object* v_propToProp_2759_; 
v_prop_2758_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1);
v_propToProp_2759_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4);
if (!lean_is_scalar(v_lhsEq_x3f_2756_))
{
if (!lean_is_scalar(v_rhsEq_x3f_2757_))
{
lean_object* v_val_2784_; lean_object* v_val_2785_; lean_object* v___x_2787_; uint8_t v_isShared_2788_; uint8_t v_isSharedCheck_2797_; 
v_val_2784_ = lean_ctor_get(v_lhsEq_x3f_2756_, 0);
lean_inc(v_val_2784_);
lean_dec_ref_known(v_lhsEq_x3f_2756_, 1);
v_val_2785_ = lean_ctor_get(v_rhsEq_x3f_2757_, 0);
v_isSharedCheck_2797_ = !lean_is_exclusive(v_rhsEq_x3f_2757_);
if (v_isSharedCheck_2797_ == 0)
{
v___x_2787_ = v_rhsEq_x3f_2757_;
v_isShared_2788_ = v_isSharedCheck_2797_;
goto v_resetjp_2786_;
}
else
{
lean_inc(v_val_2785_);
lean_dec(v_rhsEq_x3f_2757_);
v___x_2787_ = lean_box(0);
v_isShared_2788_ = v_isSharedCheck_2797_;
goto v_resetjp_2786_;
}
v_resetjp_2786_:
{
lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2795_; 
v___x_2789_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10);
lean_inc_ref(v_lhs_2752_);
lean_inc_ref_n(v_op_2751_, 2);
v___x_2790_ = l_Lean_Expr_app___override(v_op_2751_, v_lhs_2752_);
lean_inc_ref(v_lhs_x27_2753_);
v___x_2791_ = l_Lean_Expr_app___override(v_op_2751_, v_lhs_x27_2753_);
v___x_2792_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0(v_prop_2758_, v_propToProp_2759_, v_lhs_2752_, v_lhs_x27_2753_, v_op_2751_, v_val_2784_);
v___x_2793_ = l_Lean_mkApp8(v___x_2789_, v_prop_2758_, v_prop_2758_, v___x_2790_, v___x_2791_, v_rhs_2754_, v_rhs_x27_2755_, v___x_2792_, v_val_2785_);
if (v_isShared_2788_ == 0)
{
lean_ctor_set(v___x_2787_, 0, v___x_2793_);
v___x_2795_ = v___x_2787_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v___x_2793_);
v___x_2795_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
return v___x_2795_;
}
}
}
else
{
lean_object* v_val_2771_; lean_object* v___x_2773_; uint8_t v_isShared_2774_; uint8_t v_isSharedCheck_2783_; 
lean_dec_ref(v_rhs_x27_2755_);
v_val_2771_ = lean_ctor_get(v_lhsEq_x3f_2756_, 0);
v_isSharedCheck_2783_ = !lean_is_exclusive(v_lhsEq_x3f_2756_);
if (v_isSharedCheck_2783_ == 0)
{
v___x_2773_ = v_lhsEq_x3f_2756_;
v_isShared_2774_ = v_isSharedCheck_2783_;
goto v_resetjp_2772_;
}
else
{
lean_inc(v_val_2771_);
lean_dec(v_lhsEq_x3f_2756_);
v___x_2773_ = lean_box(0);
v_isShared_2774_ = v_isSharedCheck_2783_;
goto v_resetjp_2772_;
}
v_resetjp_2772_:
{
lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2781_; 
v___x_2775_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7);
lean_inc_ref(v_lhs_2752_);
lean_inc_ref_n(v_op_2751_, 2);
v___x_2776_ = l_Lean_Expr_app___override(v_op_2751_, v_lhs_2752_);
lean_inc_ref(v_lhs_x27_2753_);
v___x_2777_ = l_Lean_Expr_app___override(v_op_2751_, v_lhs_x27_2753_);
v___x_2778_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0(v_prop_2758_, v_propToProp_2759_, v_lhs_2752_, v_lhs_x27_2753_, v_op_2751_, v_val_2771_);
v___x_2779_ = l_Lean_mkApp6(v___x_2775_, v_prop_2758_, v_prop_2758_, v___x_2776_, v___x_2777_, v___x_2778_, v_rhs_2754_);
if (v_isShared_2774_ == 0)
{
lean_ctor_set(v___x_2773_, 0, v___x_2779_);
v___x_2781_ = v___x_2773_;
goto v_reusejp_2780_;
}
else
{
lean_object* v_reuseFailAlloc_2782_; 
v_reuseFailAlloc_2782_ = lean_alloc_ctor(1, 1, 0);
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
lean_dec_ref(v_lhs_x27_2753_);
if (!lean_is_scalar(v_rhsEq_x3f_2757_))
{
lean_object* v_val_2760_; lean_object* v___x_2762_; uint8_t v_isShared_2763_; uint8_t v_isSharedCheck_2770_; 
v_val_2760_ = lean_ctor_get(v_rhsEq_x3f_2757_, 0);
v_isSharedCheck_2770_ = !lean_is_exclusive(v_rhsEq_x3f_2757_);
if (v_isSharedCheck_2770_ == 0)
{
v___x_2762_ = v_rhsEq_x3f_2757_;
v_isShared_2763_ = v_isSharedCheck_2770_;
goto v_resetjp_2761_;
}
else
{
lean_inc(v_val_2760_);
lean_dec(v_rhsEq_x3f_2757_);
v___x_2762_ = lean_box(0);
v_isShared_2763_ = v_isSharedCheck_2770_;
goto v_resetjp_2761_;
}
v_resetjp_2761_:
{
lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2768_; 
v___x_2764_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5);
v___x_2765_ = l_Lean_Expr_app___override(v_op_2751_, v_lhs_2752_);
v___x_2766_ = l_Lean_mkApp6(v___x_2764_, v_prop_2758_, v_prop_2758_, v_rhs_2754_, v_rhs_x27_2755_, v___x_2765_, v_val_2760_);
if (v_isShared_2763_ == 0)
{
lean_ctor_set(v___x_2762_, 0, v___x_2766_);
v___x_2768_ = v___x_2762_;
goto v_reusejp_2767_;
}
else
{
lean_object* v_reuseFailAlloc_2769_; 
v_reuseFailAlloc_2769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2769_, 0, v___x_2766_);
v___x_2768_ = v_reuseFailAlloc_2769_;
goto v_reusejp_2767_;
}
v_reusejp_2767_:
{
return v___x_2768_;
}
}
}
else
{
lean_dec_ref(v_rhs_x27_2755_);
lean_dec_ref(v_rhs_2754_);
lean_dec_ref(v_lhs_2752_);
lean_dec_ref(v_op_2751_);
return v_rhsEq_x3f_2757_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(lean_object* v_declName_2798_, lean_object* v_us_2799_, lean_object* v___y_2800_){
_start:
{
lean_object* v___x_2802_; lean_object* v___x_2803_; 
v___x_2802_ = l_Lean_Expr_const___override(v_declName_2798_, v_us_2799_);
v___x_2803_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2802_, v___y_2800_);
return v___x_2803_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg___boxed(lean_object* v_declName_2804_, lean_object* v_us_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_){
_start:
{
lean_object* v_res_2808_; 
v_res_2808_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(v_declName_2804_, v_us_2805_, v___y_2806_);
lean_dec(v___y_2806_);
return v_res_2808_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7(lean_object* v_msgData_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_){
_start:
{
lean_object* v___x_2815_; lean_object* v_env_2816_; uint8_t v___x_2817_; lean_object* v_env_2818_; lean_object* v___x_2819_; lean_object* v_toCold_2820_; lean_object* v_mctx_2821_; lean_object* v_lctx_2822_; lean_object* v_options_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
v___x_2815_ = lean_st_ref_get(v___y_2813_);
v_env_2816_ = lean_ctor_get(v___x_2815_, 0);
lean_inc_ref(v_env_2816_);
lean_dec(v___x_2815_);
v___x_2817_ = 0;
v_env_2818_ = l_Lean_Environment_setRecordingDeps(v_env_2816_, v___x_2817_);
v___x_2819_ = lean_st_ref_get(v___y_2811_);
v_toCold_2820_ = lean_ctor_get(v___y_2812_, 0);
v_mctx_2821_ = lean_ctor_get(v___x_2819_, 0);
lean_inc_ref(v_mctx_2821_);
lean_dec(v___x_2819_);
v_lctx_2822_ = lean_ctor_get(v___y_2810_, 2);
v_options_2823_ = lean_ctor_get(v_toCold_2820_, 2);
lean_inc_ref(v_options_2823_);
lean_inc_ref(v_lctx_2822_);
v___x_2824_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2824_, 0, v_env_2818_);
lean_ctor_set(v___x_2824_, 1, v_mctx_2821_);
lean_ctor_set(v___x_2824_, 2, v_lctx_2822_);
lean_ctor_set(v___x_2824_, 3, v_options_2823_);
v___x_2825_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2825_, 0, v___x_2824_);
lean_ctor_set(v___x_2825_, 1, v_msgData_2809_);
v___x_2826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2826_, 0, v___x_2825_);
return v___x_2826_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7___boxed(lean_object* v_msgData_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_){
_start:
{
lean_object* v_res_2833_; 
v_res_2833_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7(v_msgData_2827_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_);
lean_dec(v___y_2831_);
lean_dec_ref(v___y_2830_);
lean_dec(v___y_2829_);
lean_dec_ref(v___y_2828_);
return v_res_2833_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(lean_object* v_msg_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_){
_start:
{
lean_object* v_ref_2840_; lean_object* v___x_2841_; lean_object* v_a_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2850_; 
v_ref_2840_ = lean_ctor_get(v___y_2837_, 2);
v___x_2841_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7(v_msg_2834_, v___y_2835_, v___y_2836_, v___y_2837_, v___y_2838_);
v_a_2842_ = lean_ctor_get(v___x_2841_, 0);
v_isSharedCheck_2850_ = !lean_is_exclusive(v___x_2841_);
if (v_isSharedCheck_2850_ == 0)
{
v___x_2844_ = v___x_2841_;
v_isShared_2845_ = v_isSharedCheck_2850_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_a_2842_);
lean_dec(v___x_2841_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2850_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v___x_2846_; lean_object* v___x_2848_; 
lean_inc(v_ref_2840_);
v___x_2846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2846_, 0, v_ref_2840_);
lean_ctor_set(v___x_2846_, 1, v_a_2842_);
if (v_isShared_2845_ == 0)
{
lean_ctor_set_tag(v___x_2844_, 1);
lean_ctor_set(v___x_2844_, 0, v___x_2846_);
v___x_2848_ = v___x_2844_;
goto v_reusejp_2847_;
}
else
{
lean_object* v_reuseFailAlloc_2849_; 
v_reuseFailAlloc_2849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2849_, 0, v___x_2846_);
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
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg___boxed(lean_object* v_msg_2851_, lean_object* v___y_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_){
_start:
{
lean_object* v_res_2857_; 
v_res_2857_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(v_msg_2851_, v___y_2852_, v___y_2853_, v___y_2854_, v___y_2855_);
lean_dec(v___y_2855_);
lean_dec_ref(v___y_2854_);
lean_dec(v___y_2853_);
lean_dec_ref(v___y_2852_);
return v_res_2857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0(lean_object* v_k_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v_b_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_){
_start:
{
lean_object* v___x_2869_; 
lean_inc(v___y_2867_);
lean_inc_ref(v___y_2866_);
lean_inc(v___y_2865_);
lean_inc_ref(v___y_2864_);
lean_inc(v___y_2862_);
lean_inc_ref(v___y_2861_);
lean_inc(v___y_2860_);
lean_inc_ref(v___y_2859_);
v___x_2869_ = lean_apply_10(v_k_2858_, v_b_2863_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2864_, v___y_2865_, v___y_2866_, v___y_2867_, lean_box(0));
return v___x_2869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0___boxed(lean_object* v_k_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v_b_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_){
_start:
{
lean_object* v_res_2881_; 
v_res_2881_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0(v_k_2870_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v_b_2875_, v___y_2876_, v___y_2877_, v___y_2878_, v___y_2879_);
lean_dec(v___y_2879_);
lean_dec_ref(v___y_2878_);
lean_dec(v___y_2877_);
lean_dec_ref(v___y_2876_);
lean_dec(v___y_2874_);
lean_dec_ref(v___y_2873_);
lean_dec(v___y_2872_);
lean_dec_ref(v___y_2871_);
return v_res_2881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(lean_object* v_name_2882_, uint8_t v_bi_2883_, lean_object* v_type_2884_, lean_object* v_k_2885_, uint8_t v_kind_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_){
_start:
{
lean_object* v___f_2896_; lean_object* v___x_2897_; 
lean_inc(v___y_2890_);
lean_inc_ref(v___y_2889_);
lean_inc(v___y_2888_);
lean_inc_ref(v___y_2887_);
v___f_2896_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_2896_, 0, v_k_2885_);
lean_closure_set(v___f_2896_, 1, v___y_2887_);
lean_closure_set(v___f_2896_, 2, v___y_2888_);
lean_closure_set(v___f_2896_, 3, v___y_2889_);
lean_closure_set(v___f_2896_, 4, v___y_2890_);
v___x_2897_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_2882_, v_bi_2883_, v_type_2884_, v___f_2896_, v_kind_2886_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_);
if (lean_ptr_tag(v___x_2897_) == 0)
{
return v___x_2897_;
}
else
{
lean_object* v_a_2898_; lean_object* v___x_2900_; uint8_t v_isShared_2901_; uint8_t v_isSharedCheck_2905_; 
v_a_2898_ = lean_ctor_get(v___x_2897_, 0);
v_isSharedCheck_2905_ = !lean_is_exclusive(v___x_2897_);
if (v_isSharedCheck_2905_ == 0)
{
v___x_2900_ = v___x_2897_;
v_isShared_2901_ = v_isSharedCheck_2905_;
goto v_resetjp_2899_;
}
else
{
lean_inc(v_a_2898_);
lean_dec(v___x_2897_);
v___x_2900_ = lean_box(0);
v_isShared_2901_ = v_isSharedCheck_2905_;
goto v_resetjp_2899_;
}
v_resetjp_2899_:
{
lean_object* v___x_2903_; 
if (v_isShared_2901_ == 0)
{
v___x_2903_ = v___x_2900_;
goto v_reusejp_2902_;
}
else
{
lean_object* v_reuseFailAlloc_2904_; 
v_reuseFailAlloc_2904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2904_, 0, v_a_2898_);
v___x_2903_ = v_reuseFailAlloc_2904_;
goto v_reusejp_2902_;
}
v_reusejp_2902_:
{
return v___x_2903_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___boxed(lean_object* v_name_2906_, lean_object* v_bi_2907_, lean_object* v_type_2908_, lean_object* v_k_2909_, lean_object* v_kind_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_){
_start:
{
uint8_t v_bi_boxed_2920_; uint8_t v_kind_boxed_2921_; lean_object* v_res_2922_; 
v_bi_boxed_2920_ = lean_unbox(v_bi_2907_);
v_kind_boxed_2921_ = lean_unbox(v_kind_2910_);
v_res_2922_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(v_name_2906_, v_bi_boxed_2920_, v_type_2908_, v_k_2909_, v_kind_boxed_2921_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_);
lean_dec(v___y_2918_);
lean_dec_ref(v___y_2917_);
lean_dec(v___y_2916_);
lean_dec_ref(v___y_2915_);
lean_dec(v___y_2914_);
lean_dec_ref(v___y_2913_);
lean_dec(v___y_2912_);
lean_dec_ref(v___y_2911_);
return v_res_2922_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(lean_object* v_k_2923_, lean_object* v_v_2924_, lean_object* v_t_2925_){
_start:
{
if (!lean_is_scalar(v_t_2925_))
{
lean_object* v_size_2926_; lean_object* v_k_2927_; lean_object* v_v_2928_; lean_object* v_l_2929_; lean_object* v_r_2930_; lean_object* v___x_2932_; uint8_t v_isShared_2933_; uint8_t v_isSharedCheck_3210_; 
v_size_2926_ = lean_ctor_get(v_t_2925_, 0);
v_k_2927_ = lean_ctor_get(v_t_2925_, 1);
v_v_2928_ = lean_ctor_get(v_t_2925_, 2);
v_l_2929_ = lean_ctor_get(v_t_2925_, 3);
v_r_2930_ = lean_ctor_get(v_t_2925_, 4);
v_isSharedCheck_3210_ = !lean_is_exclusive(v_t_2925_);
if (v_isSharedCheck_3210_ == 0)
{
v___x_2932_ = v_t_2925_;
v_isShared_2933_ = v_isSharedCheck_3210_;
goto v_resetjp_2931_;
}
else
{
lean_inc(v_r_2930_);
lean_inc(v_l_2929_);
lean_inc(v_v_2928_);
lean_inc(v_k_2927_);
lean_inc(v_size_2926_);
lean_dec(v_t_2925_);
v___x_2932_ = lean_box(0);
v_isShared_2933_ = v_isSharedCheck_3210_;
goto v_resetjp_2931_;
}
v_resetjp_2931_:
{
uint8_t v___x_2934_; 
v___x_2934_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2923_, v_k_2927_);
switch(v___x_2934_)
{
case 0:
{
lean_object* v_impl_2935_; lean_object* v___x_2936_; 
lean_dec(v_size_2926_);
v_impl_2935_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_k_2923_, v_v_2924_, v_l_2929_);
v___x_2936_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_2930_))
{
lean_object* v_size_2937_; lean_object* v_size_2938_; lean_object* v_k_2939_; lean_object* v_v_2940_; lean_object* v_l_2941_; lean_object* v_r_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; uint8_t v___x_2945_; 
v_size_2937_ = lean_ctor_get(v_r_2930_, 0);
v_size_2938_ = lean_ctor_get(v_impl_2935_, 0);
v_k_2939_ = lean_ctor_get(v_impl_2935_, 1);
v_v_2940_ = lean_ctor_get(v_impl_2935_, 2);
v_l_2941_ = lean_ctor_get(v_impl_2935_, 3);
v_r_2942_ = lean_ctor_get(v_impl_2935_, 4);
lean_inc(v_r_2942_);
v___x_2943_ = lean_unsigned_to_nat(3u);
v___x_2944_ = lean_nat_mul(v___x_2943_, v_size_2937_);
v___x_2945_ = lean_nat_dec_lt(v___x_2944_, v_size_2938_);
lean_dec(v___x_2944_);
if (v___x_2945_ == 0)
{
lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2949_; 
lean_dec(v_r_2942_);
v___x_2946_ = lean_nat_add(v___x_2936_, v_size_2938_);
v___x_2947_ = lean_nat_add(v___x_2946_, v_size_2937_);
lean_dec(v___x_2946_);
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 3, v_impl_2935_);
lean_ctor_set(v___x_2932_, 0, v___x_2947_);
v___x_2949_ = v___x_2932_;
goto v_reusejp_2948_;
}
else
{
lean_object* v_reuseFailAlloc_2950_; 
v_reuseFailAlloc_2950_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2950_, 0, v___x_2947_);
lean_ctor_set(v_reuseFailAlloc_2950_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_2950_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_2950_, 3, v_impl_2935_);
lean_ctor_set(v_reuseFailAlloc_2950_, 4, v_r_2930_);
v___x_2949_ = v_reuseFailAlloc_2950_;
goto v_reusejp_2948_;
}
v_reusejp_2948_:
{
return v___x_2949_;
}
}
else
{
lean_object* v___x_2952_; uint8_t v_isShared_2953_; uint8_t v_isSharedCheck_3016_; 
lean_inc(v_l_2941_);
lean_inc(v_v_2940_);
lean_inc(v_k_2939_);
lean_inc(v_size_2938_);
v_isSharedCheck_3016_ = !lean_is_exclusive(v_impl_2935_);
if (v_isSharedCheck_3016_ == 0)
{
lean_object* v_unused_3017_; lean_object* v_unused_3018_; lean_object* v_unused_3019_; lean_object* v_unused_3020_; lean_object* v_unused_3021_; 
v_unused_3017_ = lean_ctor_get(v_impl_2935_, 4);
lean_dec(v_unused_3017_);
v_unused_3018_ = lean_ctor_get(v_impl_2935_, 3);
lean_dec(v_unused_3018_);
v_unused_3019_ = lean_ctor_get(v_impl_2935_, 2);
lean_dec(v_unused_3019_);
v_unused_3020_ = lean_ctor_get(v_impl_2935_, 1);
lean_dec(v_unused_3020_);
v_unused_3021_ = lean_ctor_get(v_impl_2935_, 0);
lean_dec(v_unused_3021_);
v___x_2952_ = v_impl_2935_;
v_isShared_2953_ = v_isSharedCheck_3016_;
goto v_resetjp_2951_;
}
else
{
lean_dec(v_impl_2935_);
v___x_2952_ = lean_box(0);
v_isShared_2953_ = v_isSharedCheck_3016_;
goto v_resetjp_2951_;
}
v_resetjp_2951_:
{
lean_object* v_size_2954_; lean_object* v_size_2955_; lean_object* v_k_2956_; lean_object* v_v_2957_; lean_object* v_l_2958_; lean_object* v_r_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; uint8_t v___x_2962_; 
v_size_2954_ = lean_ctor_get(v_l_2941_, 0);
v_size_2955_ = lean_ctor_get(v_r_2942_, 0);
v_k_2956_ = lean_ctor_get(v_r_2942_, 1);
v_v_2957_ = lean_ctor_get(v_r_2942_, 2);
v_l_2958_ = lean_ctor_get(v_r_2942_, 3);
v_r_2959_ = lean_ctor_get(v_r_2942_, 4);
v___x_2960_ = lean_unsigned_to_nat(2u);
v___x_2961_ = lean_nat_mul(v___x_2960_, v_size_2954_);
v___x_2962_ = lean_nat_dec_lt(v_size_2955_, v___x_2961_);
lean_dec(v___x_2961_);
if (v___x_2962_ == 0)
{
lean_object* v___x_2964_; uint8_t v_isShared_2965_; uint8_t v_isSharedCheck_2991_; 
lean_inc(v_r_2959_);
lean_inc(v_l_2958_);
lean_inc(v_v_2957_);
lean_inc(v_k_2956_);
v_isSharedCheck_2991_ = !lean_is_exclusive(v_r_2942_);
if (v_isSharedCheck_2991_ == 0)
{
lean_object* v_unused_2992_; lean_object* v_unused_2993_; lean_object* v_unused_2994_; lean_object* v_unused_2995_; lean_object* v_unused_2996_; 
v_unused_2992_ = lean_ctor_get(v_r_2942_, 4);
lean_dec(v_unused_2992_);
v_unused_2993_ = lean_ctor_get(v_r_2942_, 3);
lean_dec(v_unused_2993_);
v_unused_2994_ = lean_ctor_get(v_r_2942_, 2);
lean_dec(v_unused_2994_);
v_unused_2995_ = lean_ctor_get(v_r_2942_, 1);
lean_dec(v_unused_2995_);
v_unused_2996_ = lean_ctor_get(v_r_2942_, 0);
lean_dec(v_unused_2996_);
v___x_2964_ = v_r_2942_;
v_isShared_2965_ = v_isSharedCheck_2991_;
goto v_resetjp_2963_;
}
else
{
lean_dec(v_r_2942_);
v___x_2964_ = lean_box(0);
v_isShared_2965_ = v_isSharedCheck_2991_;
goto v_resetjp_2963_;
}
v_resetjp_2963_:
{
lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___x_2979_; lean_object* v___y_2981_; 
v___x_2966_ = lean_nat_add(v___x_2936_, v_size_2938_);
lean_dec(v_size_2938_);
v___x_2967_ = lean_nat_add(v___x_2966_, v_size_2937_);
lean_dec(v___x_2966_);
v___x_2979_ = lean_nat_add(v___x_2936_, v_size_2954_);
if (!lean_is_scalar(v_l_2958_))
{
lean_object* v_size_2989_; 
v_size_2989_ = lean_ctor_get(v_l_2958_, 0);
lean_inc(v_size_2989_);
v___y_2981_ = v_size_2989_;
goto v___jp_2980_;
}
else
{
lean_object* v___x_2990_; 
v___x_2990_ = lean_unsigned_to_nat(0u);
v___y_2981_ = v___x_2990_;
goto v___jp_2980_;
}
v___jp_2968_:
{
lean_object* v___x_2972_; lean_object* v___x_2974_; 
v___x_2972_ = lean_nat_add(v___y_2969_, v___y_2971_);
lean_dec(v___y_2971_);
lean_dec(v___y_2969_);
if (v_isShared_2965_ == 0)
{
lean_ctor_set(v___x_2964_, 4, v_r_2930_);
lean_ctor_set(v___x_2964_, 3, v_r_2959_);
lean_ctor_set(v___x_2964_, 2, v_v_2928_);
lean_ctor_set(v___x_2964_, 1, v_k_2927_);
lean_ctor_set(v___x_2964_, 0, v___x_2972_);
v___x_2974_ = v___x_2964_;
goto v_reusejp_2973_;
}
else
{
lean_object* v_reuseFailAlloc_2978_; 
v_reuseFailAlloc_2978_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2978_, 0, v___x_2972_);
lean_ctor_set(v_reuseFailAlloc_2978_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_2978_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_2978_, 3, v_r_2959_);
lean_ctor_set(v_reuseFailAlloc_2978_, 4, v_r_2930_);
v___x_2974_ = v_reuseFailAlloc_2978_;
goto v_reusejp_2973_;
}
v_reusejp_2973_:
{
lean_object* v___x_2976_; 
if (v_isShared_2953_ == 0)
{
lean_ctor_set(v___x_2952_, 4, v___x_2974_);
lean_ctor_set(v___x_2952_, 3, v___y_2970_);
lean_ctor_set(v___x_2952_, 2, v_v_2957_);
lean_ctor_set(v___x_2952_, 1, v_k_2956_);
lean_ctor_set(v___x_2952_, 0, v___x_2967_);
v___x_2976_ = v___x_2952_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2977_; 
v_reuseFailAlloc_2977_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2977_, 0, v___x_2967_);
lean_ctor_set(v_reuseFailAlloc_2977_, 1, v_k_2956_);
lean_ctor_set(v_reuseFailAlloc_2977_, 2, v_v_2957_);
lean_ctor_set(v_reuseFailAlloc_2977_, 3, v___y_2970_);
lean_ctor_set(v_reuseFailAlloc_2977_, 4, v___x_2974_);
v___x_2976_ = v_reuseFailAlloc_2977_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
return v___x_2976_;
}
}
}
v___jp_2980_:
{
lean_object* v___x_2982_; lean_object* v___x_2984_; 
v___x_2982_ = lean_nat_add(v___x_2979_, v___y_2981_);
lean_dec(v___y_2981_);
lean_dec(v___x_2979_);
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 4, v_l_2958_);
lean_ctor_set(v___x_2932_, 3, v_l_2941_);
lean_ctor_set(v___x_2932_, 2, v_v_2940_);
lean_ctor_set(v___x_2932_, 1, v_k_2939_);
lean_ctor_set(v___x_2932_, 0, v___x_2982_);
v___x_2984_ = v___x_2932_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_2988_; 
v_reuseFailAlloc_2988_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2988_, 0, v___x_2982_);
lean_ctor_set(v_reuseFailAlloc_2988_, 1, v_k_2939_);
lean_ctor_set(v_reuseFailAlloc_2988_, 2, v_v_2940_);
lean_ctor_set(v_reuseFailAlloc_2988_, 3, v_l_2941_);
lean_ctor_set(v_reuseFailAlloc_2988_, 4, v_l_2958_);
v___x_2984_ = v_reuseFailAlloc_2988_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
lean_object* v___x_2985_; 
v___x_2985_ = lean_nat_add(v___x_2936_, v_size_2937_);
if (!lean_is_scalar(v_r_2959_))
{
lean_object* v_size_2986_; 
v_size_2986_ = lean_ctor_get(v_r_2959_, 0);
lean_inc(v_size_2986_);
v___y_2969_ = v___x_2985_;
v___y_2970_ = v___x_2984_;
v___y_2971_ = v_size_2986_;
goto v___jp_2968_;
}
else
{
lean_object* v___x_2987_; 
v___x_2987_ = lean_unsigned_to_nat(0u);
v___y_2969_ = v___x_2985_;
v___y_2970_ = v___x_2984_;
v___y_2971_ = v___x_2987_;
goto v___jp_2968_;
}
}
}
}
}
else
{
lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3002_; 
lean_del_object(v___x_2932_);
v___x_2997_ = lean_nat_add(v___x_2936_, v_size_2938_);
lean_dec(v_size_2938_);
v___x_2998_ = lean_nat_add(v___x_2997_, v_size_2937_);
lean_dec(v___x_2997_);
v___x_2999_ = lean_nat_add(v___x_2936_, v_size_2937_);
v___x_3000_ = lean_nat_add(v___x_2999_, v_size_2955_);
lean_dec(v___x_2999_);
lean_inc_ref(v_r_2930_);
if (v_isShared_2953_ == 0)
{
lean_ctor_set(v___x_2952_, 4, v_r_2930_);
lean_ctor_set(v___x_2952_, 3, v_r_2942_);
lean_ctor_set(v___x_2952_, 2, v_v_2928_);
lean_ctor_set(v___x_2952_, 1, v_k_2927_);
lean_ctor_set(v___x_2952_, 0, v___x_3000_);
v___x_3002_ = v___x_2952_;
goto v_reusejp_3001_;
}
else
{
lean_object* v_reuseFailAlloc_3015_; 
v_reuseFailAlloc_3015_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3015_, 0, v___x_3000_);
lean_ctor_set(v_reuseFailAlloc_3015_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_3015_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_3015_, 3, v_r_2942_);
lean_ctor_set(v_reuseFailAlloc_3015_, 4, v_r_2930_);
v___x_3002_ = v_reuseFailAlloc_3015_;
goto v_reusejp_3001_;
}
v_reusejp_3001_:
{
lean_object* v___x_3004_; uint8_t v_isShared_3005_; uint8_t v_isSharedCheck_3009_; 
v_isSharedCheck_3009_ = !lean_is_exclusive(v_r_2930_);
if (v_isSharedCheck_3009_ == 0)
{
lean_object* v_unused_3010_; lean_object* v_unused_3011_; lean_object* v_unused_3012_; lean_object* v_unused_3013_; lean_object* v_unused_3014_; 
v_unused_3010_ = lean_ctor_get(v_r_2930_, 4);
lean_dec(v_unused_3010_);
v_unused_3011_ = lean_ctor_get(v_r_2930_, 3);
lean_dec(v_unused_3011_);
v_unused_3012_ = lean_ctor_get(v_r_2930_, 2);
lean_dec(v_unused_3012_);
v_unused_3013_ = lean_ctor_get(v_r_2930_, 1);
lean_dec(v_unused_3013_);
v_unused_3014_ = lean_ctor_get(v_r_2930_, 0);
lean_dec(v_unused_3014_);
v___x_3004_ = v_r_2930_;
v_isShared_3005_ = v_isSharedCheck_3009_;
goto v_resetjp_3003_;
}
else
{
lean_dec(v_r_2930_);
v___x_3004_ = lean_box(0);
v_isShared_3005_ = v_isSharedCheck_3009_;
goto v_resetjp_3003_;
}
v_resetjp_3003_:
{
lean_object* v___x_3007_; 
if (v_isShared_3005_ == 0)
{
lean_ctor_set(v___x_3004_, 4, v___x_3002_);
lean_ctor_set(v___x_3004_, 3, v_l_2941_);
lean_ctor_set(v___x_3004_, 2, v_v_2940_);
lean_ctor_set(v___x_3004_, 1, v_k_2939_);
lean_ctor_set(v___x_3004_, 0, v___x_2998_);
v___x_3007_ = v___x_3004_;
goto v_reusejp_3006_;
}
else
{
lean_object* v_reuseFailAlloc_3008_; 
v_reuseFailAlloc_3008_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3008_, 0, v___x_2998_);
lean_ctor_set(v_reuseFailAlloc_3008_, 1, v_k_2939_);
lean_ctor_set(v_reuseFailAlloc_3008_, 2, v_v_2940_);
lean_ctor_set(v_reuseFailAlloc_3008_, 3, v_l_2941_);
lean_ctor_set(v_reuseFailAlloc_3008_, 4, v___x_3002_);
v___x_3007_ = v_reuseFailAlloc_3008_;
goto v_reusejp_3006_;
}
v_reusejp_3006_:
{
return v___x_3007_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3022_; 
v_l_3022_ = lean_ctor_get(v_impl_2935_, 3);
if (!lean_is_scalar(v_l_3022_))
{
lean_object* v_r_3023_; lean_object* v_k_3024_; lean_object* v_v_3025_; lean_object* v___x_3027_; uint8_t v_isShared_3028_; uint8_t v_isSharedCheck_3036_; 
lean_inc_ref(v_l_3022_);
v_r_3023_ = lean_ctor_get(v_impl_2935_, 4);
v_k_3024_ = lean_ctor_get(v_impl_2935_, 1);
v_v_3025_ = lean_ctor_get(v_impl_2935_, 2);
v_isSharedCheck_3036_ = !lean_is_exclusive(v_impl_2935_);
if (v_isSharedCheck_3036_ == 0)
{
lean_object* v_unused_3037_; lean_object* v_unused_3038_; 
v_unused_3037_ = lean_ctor_get(v_impl_2935_, 3);
lean_dec(v_unused_3037_);
v_unused_3038_ = lean_ctor_get(v_impl_2935_, 0);
lean_dec(v_unused_3038_);
v___x_3027_ = v_impl_2935_;
v_isShared_3028_ = v_isSharedCheck_3036_;
goto v_resetjp_3026_;
}
else
{
lean_inc(v_r_3023_);
lean_inc(v_v_3025_);
lean_inc(v_k_3024_);
lean_dec(v_impl_2935_);
v___x_3027_ = lean_box(0);
v_isShared_3028_ = v_isSharedCheck_3036_;
goto v_resetjp_3026_;
}
v_resetjp_3026_:
{
lean_object* v___x_3029_; lean_object* v___x_3031_; 
v___x_3029_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_3023_);
if (v_isShared_3028_ == 0)
{
lean_ctor_set(v___x_3027_, 3, v_r_3023_);
lean_ctor_set(v___x_3027_, 2, v_v_2928_);
lean_ctor_set(v___x_3027_, 1, v_k_2927_);
lean_ctor_set(v___x_3027_, 0, v___x_2936_);
v___x_3031_ = v___x_3027_;
goto v_reusejp_3030_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v___x_2936_);
lean_ctor_set(v_reuseFailAlloc_3035_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_3035_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_3035_, 3, v_r_3023_);
lean_ctor_set(v_reuseFailAlloc_3035_, 4, v_r_3023_);
v___x_3031_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3030_;
}
v_reusejp_3030_:
{
lean_object* v___x_3033_; 
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 4, v___x_3031_);
lean_ctor_set(v___x_2932_, 3, v_l_3022_);
lean_ctor_set(v___x_2932_, 2, v_v_3025_);
lean_ctor_set(v___x_2932_, 1, v_k_3024_);
lean_ctor_set(v___x_2932_, 0, v___x_3029_);
v___x_3033_ = v___x_2932_;
goto v_reusejp_3032_;
}
else
{
lean_object* v_reuseFailAlloc_3034_; 
v_reuseFailAlloc_3034_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3034_, 0, v___x_3029_);
lean_ctor_set(v_reuseFailAlloc_3034_, 1, v_k_3024_);
lean_ctor_set(v_reuseFailAlloc_3034_, 2, v_v_3025_);
lean_ctor_set(v_reuseFailAlloc_3034_, 3, v_l_3022_);
lean_ctor_set(v_reuseFailAlloc_3034_, 4, v___x_3031_);
v___x_3033_ = v_reuseFailAlloc_3034_;
goto v_reusejp_3032_;
}
v_reusejp_3032_:
{
return v___x_3033_;
}
}
}
}
else
{
lean_object* v_r_3039_; 
v_r_3039_ = lean_ctor_get(v_impl_2935_, 4);
lean_inc(v_r_3039_);
if (!lean_is_scalar(v_r_3039_))
{
lean_object* v_k_3040_; lean_object* v_v_3041_; lean_object* v___x_3043_; uint8_t v_isShared_3044_; uint8_t v_isSharedCheck_3064_; 
lean_inc(v_l_3022_);
v_k_3040_ = lean_ctor_get(v_impl_2935_, 1);
v_v_3041_ = lean_ctor_get(v_impl_2935_, 2);
v_isSharedCheck_3064_ = !lean_is_exclusive(v_impl_2935_);
if (v_isSharedCheck_3064_ == 0)
{
lean_object* v_unused_3065_; lean_object* v_unused_3066_; lean_object* v_unused_3067_; 
v_unused_3065_ = lean_ctor_get(v_impl_2935_, 4);
lean_dec(v_unused_3065_);
v_unused_3066_ = lean_ctor_get(v_impl_2935_, 3);
lean_dec(v_unused_3066_);
v_unused_3067_ = lean_ctor_get(v_impl_2935_, 0);
lean_dec(v_unused_3067_);
v___x_3043_ = v_impl_2935_;
v_isShared_3044_ = v_isSharedCheck_3064_;
goto v_resetjp_3042_;
}
else
{
lean_inc(v_v_3041_);
lean_inc(v_k_3040_);
lean_dec(v_impl_2935_);
v___x_3043_ = lean_box(0);
v_isShared_3044_ = v_isSharedCheck_3064_;
goto v_resetjp_3042_;
}
v_resetjp_3042_:
{
lean_object* v_k_3045_; lean_object* v_v_3046_; lean_object* v___x_3048_; uint8_t v_isShared_3049_; uint8_t v_isSharedCheck_3060_; 
v_k_3045_ = lean_ctor_get(v_r_3039_, 1);
v_v_3046_ = lean_ctor_get(v_r_3039_, 2);
v_isSharedCheck_3060_ = !lean_is_exclusive(v_r_3039_);
if (v_isSharedCheck_3060_ == 0)
{
lean_object* v_unused_3061_; lean_object* v_unused_3062_; lean_object* v_unused_3063_; 
v_unused_3061_ = lean_ctor_get(v_r_3039_, 4);
lean_dec(v_unused_3061_);
v_unused_3062_ = lean_ctor_get(v_r_3039_, 3);
lean_dec(v_unused_3062_);
v_unused_3063_ = lean_ctor_get(v_r_3039_, 0);
lean_dec(v_unused_3063_);
v___x_3048_ = v_r_3039_;
v_isShared_3049_ = v_isSharedCheck_3060_;
goto v_resetjp_3047_;
}
else
{
lean_inc(v_v_3046_);
lean_inc(v_k_3045_);
lean_dec(v_r_3039_);
v___x_3048_ = lean_box(0);
v_isShared_3049_ = v_isSharedCheck_3060_;
goto v_resetjp_3047_;
}
v_resetjp_3047_:
{
lean_object* v___x_3050_; lean_object* v___x_3052_; 
v___x_3050_ = lean_unsigned_to_nat(3u);
if (v_isShared_3049_ == 0)
{
lean_ctor_set(v___x_3048_, 4, v_l_3022_);
lean_ctor_set(v___x_3048_, 3, v_l_3022_);
lean_ctor_set(v___x_3048_, 2, v_v_3041_);
lean_ctor_set(v___x_3048_, 1, v_k_3040_);
lean_ctor_set(v___x_3048_, 0, v___x_2936_);
v___x_3052_ = v___x_3048_;
goto v_reusejp_3051_;
}
else
{
lean_object* v_reuseFailAlloc_3059_; 
v_reuseFailAlloc_3059_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3059_, 0, v___x_2936_);
lean_ctor_set(v_reuseFailAlloc_3059_, 1, v_k_3040_);
lean_ctor_set(v_reuseFailAlloc_3059_, 2, v_v_3041_);
lean_ctor_set(v_reuseFailAlloc_3059_, 3, v_l_3022_);
lean_ctor_set(v_reuseFailAlloc_3059_, 4, v_l_3022_);
v___x_3052_ = v_reuseFailAlloc_3059_;
goto v_reusejp_3051_;
}
v_reusejp_3051_:
{
lean_object* v___x_3054_; 
if (v_isShared_3044_ == 0)
{
lean_ctor_set(v___x_3043_, 4, v_l_3022_);
lean_ctor_set(v___x_3043_, 2, v_v_2928_);
lean_ctor_set(v___x_3043_, 1, v_k_2927_);
lean_ctor_set(v___x_3043_, 0, v___x_2936_);
v___x_3054_ = v___x_3043_;
goto v_reusejp_3053_;
}
else
{
lean_object* v_reuseFailAlloc_3058_; 
v_reuseFailAlloc_3058_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3058_, 0, v___x_2936_);
lean_ctor_set(v_reuseFailAlloc_3058_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_3058_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_3058_, 3, v_l_3022_);
lean_ctor_set(v_reuseFailAlloc_3058_, 4, v_l_3022_);
v___x_3054_ = v_reuseFailAlloc_3058_;
goto v_reusejp_3053_;
}
v_reusejp_3053_:
{
lean_object* v___x_3056_; 
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 4, v___x_3054_);
lean_ctor_set(v___x_2932_, 3, v___x_3052_);
lean_ctor_set(v___x_2932_, 2, v_v_3046_);
lean_ctor_set(v___x_2932_, 1, v_k_3045_);
lean_ctor_set(v___x_2932_, 0, v___x_3050_);
v___x_3056_ = v___x_2932_;
goto v_reusejp_3055_;
}
else
{
lean_object* v_reuseFailAlloc_3057_; 
v_reuseFailAlloc_3057_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3057_, 0, v___x_3050_);
lean_ctor_set(v_reuseFailAlloc_3057_, 1, v_k_3045_);
lean_ctor_set(v_reuseFailAlloc_3057_, 2, v_v_3046_);
lean_ctor_set(v_reuseFailAlloc_3057_, 3, v___x_3052_);
lean_ctor_set(v_reuseFailAlloc_3057_, 4, v___x_3054_);
v___x_3056_ = v_reuseFailAlloc_3057_;
goto v_reusejp_3055_;
}
v_reusejp_3055_:
{
return v___x_3056_;
}
}
}
}
}
}
else
{
lean_object* v___x_3068_; lean_object* v___x_3070_; 
v___x_3068_ = lean_unsigned_to_nat(2u);
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 4, v_r_3039_);
lean_ctor_set(v___x_2932_, 3, v_impl_2935_);
lean_ctor_set(v___x_2932_, 0, v___x_3068_);
v___x_3070_ = v___x_2932_;
goto v_reusejp_3069_;
}
else
{
lean_object* v_reuseFailAlloc_3071_; 
v_reuseFailAlloc_3071_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3071_, 0, v___x_3068_);
lean_ctor_set(v_reuseFailAlloc_3071_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_3071_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_3071_, 3, v_impl_2935_);
lean_ctor_set(v_reuseFailAlloc_3071_, 4, v_r_3039_);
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
}
case 1:
{
lean_object* v___x_3073_; 
lean_dec(v_v_2928_);
lean_dec(v_k_2927_);
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 2, v_v_2924_);
lean_ctor_set(v___x_2932_, 1, v_k_2923_);
v___x_3073_ = v___x_2932_;
goto v_reusejp_3072_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v_size_2926_);
lean_ctor_set(v_reuseFailAlloc_3074_, 1, v_k_2923_);
lean_ctor_set(v_reuseFailAlloc_3074_, 2, v_v_2924_);
lean_ctor_set(v_reuseFailAlloc_3074_, 3, v_l_2929_);
lean_ctor_set(v_reuseFailAlloc_3074_, 4, v_r_2930_);
v___x_3073_ = v_reuseFailAlloc_3074_;
goto v_reusejp_3072_;
}
v_reusejp_3072_:
{
return v___x_3073_;
}
}
case 2:
{
lean_object* v_impl_3075_; lean_object* v___x_3076_; 
lean_dec(v_size_2926_);
v_impl_3075_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_k_2923_, v_v_2924_, v_r_2930_);
v___x_3076_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_2929_))
{
lean_object* v_size_3077_; lean_object* v_size_3078_; lean_object* v_k_3079_; lean_object* v_v_3080_; lean_object* v_l_3081_; lean_object* v_r_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; uint8_t v___x_3085_; 
v_size_3077_ = lean_ctor_get(v_l_2929_, 0);
v_size_3078_ = lean_ctor_get(v_impl_3075_, 0);
v_k_3079_ = lean_ctor_get(v_impl_3075_, 1);
v_v_3080_ = lean_ctor_get(v_impl_3075_, 2);
v_l_3081_ = lean_ctor_get(v_impl_3075_, 3);
lean_inc(v_l_3081_);
v_r_3082_ = lean_ctor_get(v_impl_3075_, 4);
v___x_3083_ = lean_unsigned_to_nat(3u);
v___x_3084_ = lean_nat_mul(v___x_3083_, v_size_3077_);
v___x_3085_ = lean_nat_dec_lt(v___x_3084_, v_size_3078_);
lean_dec(v___x_3084_);
if (v___x_3085_ == 0)
{
lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3089_; 
lean_dec(v_l_3081_);
v___x_3086_ = lean_nat_add(v___x_3076_, v_size_3077_);
v___x_3087_ = lean_nat_add(v___x_3086_, v_size_3078_);
lean_dec(v___x_3086_);
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 4, v_impl_3075_);
lean_ctor_set(v___x_2932_, 0, v___x_3087_);
v___x_3089_ = v___x_2932_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v___x_3087_);
lean_ctor_set(v_reuseFailAlloc_3090_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_3090_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_3090_, 3, v_l_2929_);
lean_ctor_set(v_reuseFailAlloc_3090_, 4, v_impl_3075_);
v___x_3089_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
return v___x_3089_;
}
}
else
{
lean_object* v___x_3092_; uint8_t v_isShared_3093_; uint8_t v_isSharedCheck_3154_; 
lean_inc(v_r_3082_);
lean_inc(v_v_3080_);
lean_inc(v_k_3079_);
lean_inc(v_size_3078_);
v_isSharedCheck_3154_ = !lean_is_exclusive(v_impl_3075_);
if (v_isSharedCheck_3154_ == 0)
{
lean_object* v_unused_3155_; lean_object* v_unused_3156_; lean_object* v_unused_3157_; lean_object* v_unused_3158_; lean_object* v_unused_3159_; 
v_unused_3155_ = lean_ctor_get(v_impl_3075_, 4);
lean_dec(v_unused_3155_);
v_unused_3156_ = lean_ctor_get(v_impl_3075_, 3);
lean_dec(v_unused_3156_);
v_unused_3157_ = lean_ctor_get(v_impl_3075_, 2);
lean_dec(v_unused_3157_);
v_unused_3158_ = lean_ctor_get(v_impl_3075_, 1);
lean_dec(v_unused_3158_);
v_unused_3159_ = lean_ctor_get(v_impl_3075_, 0);
lean_dec(v_unused_3159_);
v___x_3092_ = v_impl_3075_;
v_isShared_3093_ = v_isSharedCheck_3154_;
goto v_resetjp_3091_;
}
else
{
lean_dec(v_impl_3075_);
v___x_3092_ = lean_box(0);
v_isShared_3093_ = v_isSharedCheck_3154_;
goto v_resetjp_3091_;
}
v_resetjp_3091_:
{
lean_object* v_size_3094_; lean_object* v_k_3095_; lean_object* v_v_3096_; lean_object* v_l_3097_; lean_object* v_r_3098_; lean_object* v_size_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; uint8_t v___x_3102_; 
v_size_3094_ = lean_ctor_get(v_l_3081_, 0);
v_k_3095_ = lean_ctor_get(v_l_3081_, 1);
v_v_3096_ = lean_ctor_get(v_l_3081_, 2);
v_l_3097_ = lean_ctor_get(v_l_3081_, 3);
v_r_3098_ = lean_ctor_get(v_l_3081_, 4);
v_size_3099_ = lean_ctor_get(v_r_3082_, 0);
v___x_3100_ = lean_unsigned_to_nat(2u);
v___x_3101_ = lean_nat_mul(v___x_3100_, v_size_3099_);
v___x_3102_ = lean_nat_dec_lt(v_size_3094_, v___x_3101_);
lean_dec(v___x_3101_);
if (v___x_3102_ == 0)
{
lean_object* v___x_3104_; uint8_t v_isShared_3105_; uint8_t v_isSharedCheck_3130_; 
lean_inc(v_r_3098_);
lean_inc(v_l_3097_);
lean_inc(v_v_3096_);
lean_inc(v_k_3095_);
v_isSharedCheck_3130_ = !lean_is_exclusive(v_l_3081_);
if (v_isSharedCheck_3130_ == 0)
{
lean_object* v_unused_3131_; lean_object* v_unused_3132_; lean_object* v_unused_3133_; lean_object* v_unused_3134_; lean_object* v_unused_3135_; 
v_unused_3131_ = lean_ctor_get(v_l_3081_, 4);
lean_dec(v_unused_3131_);
v_unused_3132_ = lean_ctor_get(v_l_3081_, 3);
lean_dec(v_unused_3132_);
v_unused_3133_ = lean_ctor_get(v_l_3081_, 2);
lean_dec(v_unused_3133_);
v_unused_3134_ = lean_ctor_get(v_l_3081_, 1);
lean_dec(v_unused_3134_);
v_unused_3135_ = lean_ctor_get(v_l_3081_, 0);
lean_dec(v_unused_3135_);
v___x_3104_ = v_l_3081_;
v_isShared_3105_ = v_isSharedCheck_3130_;
goto v_resetjp_3103_;
}
else
{
lean_dec(v_l_3081_);
v___x_3104_ = lean_box(0);
v_isShared_3105_ = v_isSharedCheck_3130_;
goto v_resetjp_3103_;
}
v_resetjp_3103_:
{
lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___y_3109_; lean_object* v___y_3110_; lean_object* v___y_3111_; lean_object* v___y_3120_; 
v___x_3106_ = lean_nat_add(v___x_3076_, v_size_3077_);
v___x_3107_ = lean_nat_add(v___x_3106_, v_size_3078_);
lean_dec(v_size_3078_);
if (!lean_is_scalar(v_l_3097_))
{
lean_object* v_size_3128_; 
v_size_3128_ = lean_ctor_get(v_l_3097_, 0);
lean_inc(v_size_3128_);
v___y_3120_ = v_size_3128_;
goto v___jp_3119_;
}
else
{
lean_object* v___x_3129_; 
v___x_3129_ = lean_unsigned_to_nat(0u);
v___y_3120_ = v___x_3129_;
goto v___jp_3119_;
}
v___jp_3108_:
{
lean_object* v___x_3112_; lean_object* v___x_3114_; 
v___x_3112_ = lean_nat_add(v___y_3109_, v___y_3111_);
lean_dec(v___y_3111_);
lean_dec(v___y_3109_);
if (v_isShared_3105_ == 0)
{
lean_ctor_set(v___x_3104_, 4, v_r_3082_);
lean_ctor_set(v___x_3104_, 3, v_r_3098_);
lean_ctor_set(v___x_3104_, 2, v_v_3080_);
lean_ctor_set(v___x_3104_, 1, v_k_3079_);
lean_ctor_set(v___x_3104_, 0, v___x_3112_);
v___x_3114_ = v___x_3104_;
goto v_reusejp_3113_;
}
else
{
lean_object* v_reuseFailAlloc_3118_; 
v_reuseFailAlloc_3118_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3118_, 0, v___x_3112_);
lean_ctor_set(v_reuseFailAlloc_3118_, 1, v_k_3079_);
lean_ctor_set(v_reuseFailAlloc_3118_, 2, v_v_3080_);
lean_ctor_set(v_reuseFailAlloc_3118_, 3, v_r_3098_);
lean_ctor_set(v_reuseFailAlloc_3118_, 4, v_r_3082_);
v___x_3114_ = v_reuseFailAlloc_3118_;
goto v_reusejp_3113_;
}
v_reusejp_3113_:
{
lean_object* v___x_3116_; 
if (v_isShared_3093_ == 0)
{
lean_ctor_set(v___x_3092_, 4, v___x_3114_);
lean_ctor_set(v___x_3092_, 3, v___y_3110_);
lean_ctor_set(v___x_3092_, 2, v_v_3096_);
lean_ctor_set(v___x_3092_, 1, v_k_3095_);
lean_ctor_set(v___x_3092_, 0, v___x_3107_);
v___x_3116_ = v___x_3092_;
goto v_reusejp_3115_;
}
else
{
lean_object* v_reuseFailAlloc_3117_; 
v_reuseFailAlloc_3117_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3117_, 0, v___x_3107_);
lean_ctor_set(v_reuseFailAlloc_3117_, 1, v_k_3095_);
lean_ctor_set(v_reuseFailAlloc_3117_, 2, v_v_3096_);
lean_ctor_set(v_reuseFailAlloc_3117_, 3, v___y_3110_);
lean_ctor_set(v_reuseFailAlloc_3117_, 4, v___x_3114_);
v___x_3116_ = v_reuseFailAlloc_3117_;
goto v_reusejp_3115_;
}
v_reusejp_3115_:
{
return v___x_3116_;
}
}
}
v___jp_3119_:
{
lean_object* v___x_3121_; lean_object* v___x_3123_; 
v___x_3121_ = lean_nat_add(v___x_3106_, v___y_3120_);
lean_dec(v___y_3120_);
lean_dec(v___x_3106_);
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 4, v_l_3097_);
lean_ctor_set(v___x_2932_, 0, v___x_3121_);
v___x_3123_ = v___x_2932_;
goto v_reusejp_3122_;
}
else
{
lean_object* v_reuseFailAlloc_3127_; 
v_reuseFailAlloc_3127_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3127_, 0, v___x_3121_);
lean_ctor_set(v_reuseFailAlloc_3127_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_3127_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_3127_, 3, v_l_2929_);
lean_ctor_set(v_reuseFailAlloc_3127_, 4, v_l_3097_);
v___x_3123_ = v_reuseFailAlloc_3127_;
goto v_reusejp_3122_;
}
v_reusejp_3122_:
{
lean_object* v___x_3124_; 
v___x_3124_ = lean_nat_add(v___x_3076_, v_size_3099_);
if (!lean_is_scalar(v_r_3098_))
{
lean_object* v_size_3125_; 
v_size_3125_ = lean_ctor_get(v_r_3098_, 0);
lean_inc(v_size_3125_);
v___y_3109_ = v___x_3124_;
v___y_3110_ = v___x_3123_;
v___y_3111_ = v_size_3125_;
goto v___jp_3108_;
}
else
{
lean_object* v___x_3126_; 
v___x_3126_ = lean_unsigned_to_nat(0u);
v___y_3109_ = v___x_3124_;
v___y_3110_ = v___x_3123_;
v___y_3111_ = v___x_3126_;
goto v___jp_3108_;
}
}
}
}
}
else
{
lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3140_; 
lean_del_object(v___x_2932_);
v___x_3136_ = lean_nat_add(v___x_3076_, v_size_3077_);
v___x_3137_ = lean_nat_add(v___x_3136_, v_size_3078_);
lean_dec(v_size_3078_);
v___x_3138_ = lean_nat_add(v___x_3136_, v_size_3094_);
lean_dec(v___x_3136_);
lean_inc_ref(v_l_2929_);
if (v_isShared_3093_ == 0)
{
lean_ctor_set(v___x_3092_, 4, v_l_3081_);
lean_ctor_set(v___x_3092_, 3, v_l_2929_);
lean_ctor_set(v___x_3092_, 2, v_v_2928_);
lean_ctor_set(v___x_3092_, 1, v_k_2927_);
lean_ctor_set(v___x_3092_, 0, v___x_3138_);
v___x_3140_ = v___x_3092_;
goto v_reusejp_3139_;
}
else
{
lean_object* v_reuseFailAlloc_3153_; 
v_reuseFailAlloc_3153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3153_, 0, v___x_3138_);
lean_ctor_set(v_reuseFailAlloc_3153_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_3153_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_3153_, 3, v_l_2929_);
lean_ctor_set(v_reuseFailAlloc_3153_, 4, v_l_3081_);
v___x_3140_ = v_reuseFailAlloc_3153_;
goto v_reusejp_3139_;
}
v_reusejp_3139_:
{
lean_object* v___x_3142_; uint8_t v_isShared_3143_; uint8_t v_isSharedCheck_3147_; 
v_isSharedCheck_3147_ = !lean_is_exclusive(v_l_2929_);
if (v_isSharedCheck_3147_ == 0)
{
lean_object* v_unused_3148_; lean_object* v_unused_3149_; lean_object* v_unused_3150_; lean_object* v_unused_3151_; lean_object* v_unused_3152_; 
v_unused_3148_ = lean_ctor_get(v_l_2929_, 4);
lean_dec(v_unused_3148_);
v_unused_3149_ = lean_ctor_get(v_l_2929_, 3);
lean_dec(v_unused_3149_);
v_unused_3150_ = lean_ctor_get(v_l_2929_, 2);
lean_dec(v_unused_3150_);
v_unused_3151_ = lean_ctor_get(v_l_2929_, 1);
lean_dec(v_unused_3151_);
v_unused_3152_ = lean_ctor_get(v_l_2929_, 0);
lean_dec(v_unused_3152_);
v___x_3142_ = v_l_2929_;
v_isShared_3143_ = v_isSharedCheck_3147_;
goto v_resetjp_3141_;
}
else
{
lean_dec(v_l_2929_);
v___x_3142_ = lean_box(0);
v_isShared_3143_ = v_isSharedCheck_3147_;
goto v_resetjp_3141_;
}
v_resetjp_3141_:
{
lean_object* v___x_3145_; 
if (v_isShared_3143_ == 0)
{
lean_ctor_set(v___x_3142_, 4, v_r_3082_);
lean_ctor_set(v___x_3142_, 3, v___x_3140_);
lean_ctor_set(v___x_3142_, 2, v_v_3080_);
lean_ctor_set(v___x_3142_, 1, v_k_3079_);
lean_ctor_set(v___x_3142_, 0, v___x_3137_);
v___x_3145_ = v___x_3142_;
goto v_reusejp_3144_;
}
else
{
lean_object* v_reuseFailAlloc_3146_; 
v_reuseFailAlloc_3146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3146_, 0, v___x_3137_);
lean_ctor_set(v_reuseFailAlloc_3146_, 1, v_k_3079_);
lean_ctor_set(v_reuseFailAlloc_3146_, 2, v_v_3080_);
lean_ctor_set(v_reuseFailAlloc_3146_, 3, v___x_3140_);
lean_ctor_set(v_reuseFailAlloc_3146_, 4, v_r_3082_);
v___x_3145_ = v_reuseFailAlloc_3146_;
goto v_reusejp_3144_;
}
v_reusejp_3144_:
{
return v___x_3145_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3160_; 
v_l_3160_ = lean_ctor_get(v_impl_3075_, 3);
lean_inc(v_l_3160_);
if (!lean_is_scalar(v_l_3160_))
{
lean_object* v_r_3161_; lean_object* v_k_3162_; lean_object* v_v_3163_; lean_object* v___x_3165_; uint8_t v_isShared_3166_; uint8_t v_isSharedCheck_3186_; 
v_r_3161_ = lean_ctor_get(v_impl_3075_, 4);
v_k_3162_ = lean_ctor_get(v_impl_3075_, 1);
v_v_3163_ = lean_ctor_get(v_impl_3075_, 2);
v_isSharedCheck_3186_ = !lean_is_exclusive(v_impl_3075_);
if (v_isSharedCheck_3186_ == 0)
{
lean_object* v_unused_3187_; lean_object* v_unused_3188_; 
v_unused_3187_ = lean_ctor_get(v_impl_3075_, 3);
lean_dec(v_unused_3187_);
v_unused_3188_ = lean_ctor_get(v_impl_3075_, 0);
lean_dec(v_unused_3188_);
v___x_3165_ = v_impl_3075_;
v_isShared_3166_ = v_isSharedCheck_3186_;
goto v_resetjp_3164_;
}
else
{
lean_inc(v_r_3161_);
lean_inc(v_v_3163_);
lean_inc(v_k_3162_);
lean_dec(v_impl_3075_);
v___x_3165_ = lean_box(0);
v_isShared_3166_ = v_isSharedCheck_3186_;
goto v_resetjp_3164_;
}
v_resetjp_3164_:
{
lean_object* v_k_3167_; lean_object* v_v_3168_; lean_object* v___x_3170_; uint8_t v_isShared_3171_; uint8_t v_isSharedCheck_3182_; 
v_k_3167_ = lean_ctor_get(v_l_3160_, 1);
v_v_3168_ = lean_ctor_get(v_l_3160_, 2);
v_isSharedCheck_3182_ = !lean_is_exclusive(v_l_3160_);
if (v_isSharedCheck_3182_ == 0)
{
lean_object* v_unused_3183_; lean_object* v_unused_3184_; lean_object* v_unused_3185_; 
v_unused_3183_ = lean_ctor_get(v_l_3160_, 4);
lean_dec(v_unused_3183_);
v_unused_3184_ = lean_ctor_get(v_l_3160_, 3);
lean_dec(v_unused_3184_);
v_unused_3185_ = lean_ctor_get(v_l_3160_, 0);
lean_dec(v_unused_3185_);
v___x_3170_ = v_l_3160_;
v_isShared_3171_ = v_isSharedCheck_3182_;
goto v_resetjp_3169_;
}
else
{
lean_inc(v_v_3168_);
lean_inc(v_k_3167_);
lean_dec(v_l_3160_);
v___x_3170_ = lean_box(0);
v_isShared_3171_ = v_isSharedCheck_3182_;
goto v_resetjp_3169_;
}
v_resetjp_3169_:
{
lean_object* v___x_3172_; lean_object* v___x_3174_; 
v___x_3172_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_3161_, 2);
if (v_isShared_3171_ == 0)
{
lean_ctor_set(v___x_3170_, 4, v_r_3161_);
lean_ctor_set(v___x_3170_, 3, v_r_3161_);
lean_ctor_set(v___x_3170_, 2, v_v_2928_);
lean_ctor_set(v___x_3170_, 1, v_k_2927_);
lean_ctor_set(v___x_3170_, 0, v___x_3076_);
v___x_3174_ = v___x_3170_;
goto v_reusejp_3173_;
}
else
{
lean_object* v_reuseFailAlloc_3181_; 
v_reuseFailAlloc_3181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3181_, 0, v___x_3076_);
lean_ctor_set(v_reuseFailAlloc_3181_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_3181_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_3181_, 3, v_r_3161_);
lean_ctor_set(v_reuseFailAlloc_3181_, 4, v_r_3161_);
v___x_3174_ = v_reuseFailAlloc_3181_;
goto v_reusejp_3173_;
}
v_reusejp_3173_:
{
lean_object* v___x_3176_; 
lean_inc(v_r_3161_);
if (v_isShared_3166_ == 0)
{
lean_ctor_set(v___x_3165_, 3, v_r_3161_);
lean_ctor_set(v___x_3165_, 0, v___x_3076_);
v___x_3176_ = v___x_3165_;
goto v_reusejp_3175_;
}
else
{
lean_object* v_reuseFailAlloc_3180_; 
v_reuseFailAlloc_3180_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3180_, 0, v___x_3076_);
lean_ctor_set(v_reuseFailAlloc_3180_, 1, v_k_3162_);
lean_ctor_set(v_reuseFailAlloc_3180_, 2, v_v_3163_);
lean_ctor_set(v_reuseFailAlloc_3180_, 3, v_r_3161_);
lean_ctor_set(v_reuseFailAlloc_3180_, 4, v_r_3161_);
v___x_3176_ = v_reuseFailAlloc_3180_;
goto v_reusejp_3175_;
}
v_reusejp_3175_:
{
lean_object* v___x_3178_; 
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 4, v___x_3176_);
lean_ctor_set(v___x_2932_, 3, v___x_3174_);
lean_ctor_set(v___x_2932_, 2, v_v_3168_);
lean_ctor_set(v___x_2932_, 1, v_k_3167_);
lean_ctor_set(v___x_2932_, 0, v___x_3172_);
v___x_3178_ = v___x_2932_;
goto v_reusejp_3177_;
}
else
{
lean_object* v_reuseFailAlloc_3179_; 
v_reuseFailAlloc_3179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3179_, 0, v___x_3172_);
lean_ctor_set(v_reuseFailAlloc_3179_, 1, v_k_3167_);
lean_ctor_set(v_reuseFailAlloc_3179_, 2, v_v_3168_);
lean_ctor_set(v_reuseFailAlloc_3179_, 3, v___x_3174_);
lean_ctor_set(v_reuseFailAlloc_3179_, 4, v___x_3176_);
v___x_3178_ = v_reuseFailAlloc_3179_;
goto v_reusejp_3177_;
}
v_reusejp_3177_:
{
return v___x_3178_;
}
}
}
}
}
}
else
{
lean_object* v_r_3189_; 
v_r_3189_ = lean_ctor_get(v_impl_3075_, 4);
lean_inc(v_r_3189_);
if (!lean_is_scalar(v_r_3189_))
{
lean_object* v_k_3190_; lean_object* v_v_3191_; lean_object* v___x_3193_; uint8_t v_isShared_3194_; uint8_t v_isSharedCheck_3202_; 
v_k_3190_ = lean_ctor_get(v_impl_3075_, 1);
v_v_3191_ = lean_ctor_get(v_impl_3075_, 2);
v_isSharedCheck_3202_ = !lean_is_exclusive(v_impl_3075_);
if (v_isSharedCheck_3202_ == 0)
{
lean_object* v_unused_3203_; lean_object* v_unused_3204_; lean_object* v_unused_3205_; 
v_unused_3203_ = lean_ctor_get(v_impl_3075_, 4);
lean_dec(v_unused_3203_);
v_unused_3204_ = lean_ctor_get(v_impl_3075_, 3);
lean_dec(v_unused_3204_);
v_unused_3205_ = lean_ctor_get(v_impl_3075_, 0);
lean_dec(v_unused_3205_);
v___x_3193_ = v_impl_3075_;
v_isShared_3194_ = v_isSharedCheck_3202_;
goto v_resetjp_3192_;
}
else
{
lean_inc(v_v_3191_);
lean_inc(v_k_3190_);
lean_dec(v_impl_3075_);
v___x_3193_ = lean_box(0);
v_isShared_3194_ = v_isSharedCheck_3202_;
goto v_resetjp_3192_;
}
v_resetjp_3192_:
{
lean_object* v___x_3195_; lean_object* v___x_3197_; 
v___x_3195_ = lean_unsigned_to_nat(3u);
if (v_isShared_3194_ == 0)
{
lean_ctor_set(v___x_3193_, 4, v_l_3160_);
lean_ctor_set(v___x_3193_, 2, v_v_2928_);
lean_ctor_set(v___x_3193_, 1, v_k_2927_);
lean_ctor_set(v___x_3193_, 0, v___x_3076_);
v___x_3197_ = v___x_3193_;
goto v_reusejp_3196_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v___x_3076_);
lean_ctor_set(v_reuseFailAlloc_3201_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_3201_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_3201_, 3, v_l_3160_);
lean_ctor_set(v_reuseFailAlloc_3201_, 4, v_l_3160_);
v___x_3197_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3196_;
}
v_reusejp_3196_:
{
lean_object* v___x_3199_; 
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 4, v_r_3189_);
lean_ctor_set(v___x_2932_, 3, v___x_3197_);
lean_ctor_set(v___x_2932_, 2, v_v_3191_);
lean_ctor_set(v___x_2932_, 1, v_k_3190_);
lean_ctor_set(v___x_2932_, 0, v___x_3195_);
v___x_3199_ = v___x_2932_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v___x_3195_);
lean_ctor_set(v_reuseFailAlloc_3200_, 1, v_k_3190_);
lean_ctor_set(v_reuseFailAlloc_3200_, 2, v_v_3191_);
lean_ctor_set(v_reuseFailAlloc_3200_, 3, v___x_3197_);
lean_ctor_set(v_reuseFailAlloc_3200_, 4, v_r_3189_);
v___x_3199_ = v_reuseFailAlloc_3200_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
return v___x_3199_;
}
}
}
}
else
{
lean_object* v___x_3206_; lean_object* v___x_3208_; 
v___x_3206_ = lean_unsigned_to_nat(2u);
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 4, v_impl_3075_);
lean_ctor_set(v___x_2932_, 3, v_r_3189_);
lean_ctor_set(v___x_2932_, 0, v___x_3206_);
v___x_3208_ = v___x_2932_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3209_; 
v_reuseFailAlloc_3209_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3209_, 0, v___x_3206_);
lean_ctor_set(v_reuseFailAlloc_3209_, 1, v_k_2927_);
lean_ctor_set(v_reuseFailAlloc_3209_, 2, v_v_2928_);
lean_ctor_set(v_reuseFailAlloc_3209_, 3, v_r_3189_);
lean_ctor_set(v_reuseFailAlloc_3209_, 4, v_impl_3075_);
v___x_3208_ = v_reuseFailAlloc_3209_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
return v___x_3208_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_3211_; lean_object* v___x_3212_; 
v___x_3211_ = lean_unsigned_to_nat(1u);
v___x_3212_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3212_, 0, v___x_3211_);
lean_ctor_set(v___x_3212_, 1, v_k_2923_);
lean_ctor_set(v___x_3212_, 2, v_v_2924_);
lean_ctor_set(v___x_3212_, 3, v_t_2925_);
lean_ctor_set(v___x_3212_, 4, v_t_2925_);
return v___x_3212_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(lean_object* v_as_3213_, size_t v_sz_3214_, size_t v_i_3215_, lean_object* v_b_3216_){
_start:
{
uint8_t v___x_3218_; 
v___x_3218_ = lean_usize_dec_lt(v_i_3215_, v_sz_3214_);
if (v___x_3218_ == 0)
{
lean_object* v___x_3219_; 
v___x_3219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3219_, 0, v_b_3216_);
return v___x_3219_;
}
else
{
lean_object* v_fst_3220_; lean_object* v_snd_3221_; lean_object* v___x_3223_; uint8_t v_isShared_3224_; uint8_t v_isSharedCheck_3235_; 
v_fst_3220_ = lean_ctor_get(v_b_3216_, 0);
v_snd_3221_ = lean_ctor_get(v_b_3216_, 1);
v_isSharedCheck_3235_ = !lean_is_exclusive(v_b_3216_);
if (v_isSharedCheck_3235_ == 0)
{
v___x_3223_ = v_b_3216_;
v_isShared_3224_ = v_isSharedCheck_3235_;
goto v_resetjp_3222_;
}
else
{
lean_inc(v_snd_3221_);
lean_inc(v_fst_3220_);
lean_dec(v_b_3216_);
v___x_3223_ = lean_box(0);
v_isShared_3224_ = v_isSharedCheck_3235_;
goto v_resetjp_3222_;
}
v_resetjp_3222_:
{
lean_object* v_a_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3230_; 
v_a_3225_ = lean_array_uget_borrowed(v_as_3213_, v_i_3215_);
lean_inc(v_snd_3221_);
lean_inc(v_a_3225_);
v___x_3226_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_a_3225_, v_snd_3221_, v_fst_3220_);
v___x_3227_ = lean_unsigned_to_nat(1u);
v___x_3228_ = lean_nat_add(v_snd_3221_, v___x_3227_);
lean_dec(v_snd_3221_);
if (v_isShared_3224_ == 0)
{
lean_ctor_set(v___x_3223_, 1, v___x_3228_);
lean_ctor_set(v___x_3223_, 0, v___x_3226_);
v___x_3230_ = v___x_3223_;
goto v_reusejp_3229_;
}
else
{
lean_object* v_reuseFailAlloc_3234_; 
v_reuseFailAlloc_3234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3234_, 0, v___x_3226_);
lean_ctor_set(v_reuseFailAlloc_3234_, 1, v___x_3228_);
v___x_3230_ = v_reuseFailAlloc_3234_;
goto v_reusejp_3229_;
}
v_reusejp_3229_:
{
size_t v___x_3231_; size_t v___x_3232_; 
v___x_3231_ = ((size_t)1ULL);
v___x_3232_ = lean_usize_add(v_i_3215_, v___x_3231_);
v_i_3215_ = v___x_3232_;
v_b_3216_ = v___x_3230_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg___boxed(lean_object* v_as_3236_, lean_object* v_sz_3237_, lean_object* v_i_3238_, lean_object* v_b_3239_, lean_object* v___y_3240_){
_start:
{
size_t v_sz_boxed_3241_; size_t v_i_boxed_3242_; lean_object* v_res_3243_; 
v_sz_boxed_3241_ = lean_unbox_usize(v_sz_3237_);
lean_dec(v_sz_3237_);
v_i_boxed_3242_ = lean_unbox_usize(v_i_3238_);
lean_dec(v_i_3238_);
v_res_3243_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(v_as_3236_, v_sz_boxed_3241_, v_i_boxed_3242_, v_b_3239_);
lean_dec_ref(v_as_3236_);
return v_res_3243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2(size_t v_sz_3244_, size_t v_i_3245_, lean_object* v_bs_3246_){
_start:
{
uint8_t v___x_3247_; 
v___x_3247_ = lean_usize_dec_lt(v_i_3245_, v_sz_3244_);
if (v___x_3247_ == 0)
{
return v_bs_3246_;
}
else
{
lean_object* v_v_3248_; lean_object* v___x_3249_; lean_object* v_bs_x27_3250_; lean_object* v___x_3251_; size_t v___x_3252_; size_t v___x_3253_; lean_object* v___x_3254_; 
v_v_3248_ = lean_array_uget(v_bs_3246_, v_i_3245_);
v___x_3249_ = lean_unsigned_to_nat(0u);
v_bs_x27_3250_ = lean_array_uset(v_bs_3246_, v_i_3245_, v___x_3249_);
v___x_3251_ = l_Lean_Expr_fvarId_x21(v_v_3248_);
lean_dec(v_v_3248_);
v___x_3252_ = ((size_t)1ULL);
v___x_3253_ = lean_usize_add(v_i_3245_, v___x_3252_);
v___x_3254_ = lean_array_uset(v_bs_x27_3250_, v_i_3245_, v___x_3251_);
v_i_3245_ = v___x_3253_;
v_bs_3246_ = v___x_3254_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2___boxed(lean_object* v_sz_3256_, lean_object* v_i_3257_, lean_object* v_bs_3258_){
_start:
{
size_t v_sz_boxed_3259_; size_t v_i_boxed_3260_; lean_object* v_res_3261_; 
v_sz_boxed_3259_ = lean_unbox_usize(v_sz_3256_);
lean_dec(v_sz_3256_);
v_i_boxed_3260_ = lean_unbox_usize(v_i_3257_);
lean_dec(v_i_3257_);
v_res_3261_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2(v_sz_boxed_3259_, v_i_boxed_3260_, v_bs_3258_);
return v_res_3261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(lean_object* v_f_3262_, lean_object* v_a_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_){
_start:
{
lean_object* v___y_3272_; lean_object* v___x_3275_; uint8_t v_debug_3276_; 
v___x_3275_ = lean_st_ref_get(v___y_3265_);
v_debug_3276_ = lean_ctor_get_uint8(v___x_3275_, sizeof(void*)*13);
lean_dec(v___x_3275_);
if (v_debug_3276_ == 0)
{
v___y_3272_ = v___y_3265_;
goto v___jp_3271_;
}
else
{
lean_object* v___x_3277_; 
v___x_3277_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_3262_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_, v___y_3269_);
if (lean_ptr_tag(v___x_3277_) == 0)
{
lean_object* v___x_3278_; 
lean_dec_ref_known(v___x_3277_, 1);
v___x_3278_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_3263_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_, v___y_3269_);
if (lean_ptr_tag(v___x_3278_) == 0)
{
lean_dec_ref_known(v___x_3278_, 1);
v___y_3272_ = v___y_3265_;
goto v___jp_3271_;
}
else
{
lean_object* v_a_3279_; lean_object* v___x_3281_; uint8_t v_isShared_3282_; uint8_t v_isSharedCheck_3286_; 
lean_dec_ref(v_a_3263_);
lean_dec_ref(v_f_3262_);
v_a_3279_ = lean_ctor_get(v___x_3278_, 0);
v_isSharedCheck_3286_ = !lean_is_exclusive(v___x_3278_);
if (v_isSharedCheck_3286_ == 0)
{
v___x_3281_ = v___x_3278_;
v_isShared_3282_ = v_isSharedCheck_3286_;
goto v_resetjp_3280_;
}
else
{
lean_inc(v_a_3279_);
lean_dec(v___x_3278_);
v___x_3281_ = lean_box(0);
v_isShared_3282_ = v_isSharedCheck_3286_;
goto v_resetjp_3280_;
}
v_resetjp_3280_:
{
lean_object* v___x_3284_; 
if (v_isShared_3282_ == 0)
{
v___x_3284_ = v___x_3281_;
goto v_reusejp_3283_;
}
else
{
lean_object* v_reuseFailAlloc_3285_; 
v_reuseFailAlloc_3285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3285_, 0, v_a_3279_);
v___x_3284_ = v_reuseFailAlloc_3285_;
goto v_reusejp_3283_;
}
v_reusejp_3283_:
{
return v___x_3284_;
}
}
}
}
else
{
lean_object* v_a_3287_; lean_object* v___x_3289_; uint8_t v_isShared_3290_; uint8_t v_isSharedCheck_3294_; 
lean_dec_ref(v_a_3263_);
lean_dec_ref(v_f_3262_);
v_a_3287_ = lean_ctor_get(v___x_3277_, 0);
v_isSharedCheck_3294_ = !lean_is_exclusive(v___x_3277_);
if (v_isSharedCheck_3294_ == 0)
{
v___x_3289_ = v___x_3277_;
v_isShared_3290_ = v_isSharedCheck_3294_;
goto v_resetjp_3288_;
}
else
{
lean_inc(v_a_3287_);
lean_dec(v___x_3277_);
v___x_3289_ = lean_box(0);
v_isShared_3290_ = v_isSharedCheck_3294_;
goto v_resetjp_3288_;
}
v_resetjp_3288_:
{
lean_object* v___x_3292_; 
if (v_isShared_3290_ == 0)
{
v___x_3292_ = v___x_3289_;
goto v_reusejp_3291_;
}
else
{
lean_object* v_reuseFailAlloc_3293_; 
v_reuseFailAlloc_3293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3293_, 0, v_a_3287_);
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
v___jp_3271_:
{
lean_object* v___x_3273_; lean_object* v___x_3274_; 
v___x_3273_ = l_Lean_Expr_app___override(v_f_3262_, v_a_3263_);
v___x_3274_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_3273_, v___y_3272_);
return v___x_3274_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg___boxed(lean_object* v_f_3295_, lean_object* v_a_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_){
_start:
{
lean_object* v_res_3304_; 
v_res_3304_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(v_f_3295_, v_a_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_, v___y_3302_);
lean_dec(v___y_3302_);
lean_dec_ref(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec_ref(v___y_3299_);
lean_dec(v___y_3298_);
lean_dec_ref(v___y_3297_);
return v_res_3304_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0(lean_object* v_body_3311_, lean_object* v_binderType_3312_, lean_object* v_binderName_3313_, uint8_t v_binderInfo_3314_, lean_object* v_e_3315_, lean_object* v_x_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_){
_start:
{
lean_object* v_universalFVars_3326_; lean_object* v_depth_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; size_t v_sz_3331_; lean_object* v___x_3332_; size_t v___x_3333_; lean_object* v_fvars_3334_; lean_object* v___x_3335_; size_t v_sz_3336_; lean_object* v___x_3337_; 
v_universalFVars_3326_ = lean_ctor_get(v___y_3317_, 0);
v_depth_3327_ = lean_ctor_get(v___y_3317_, 1);
v___x_3328_ = lean_unsigned_to_nat(1u);
v___x_3329_ = lean_mk_empty_array_with_capacity(v___x_3328_);
lean_inc_ref(v_x_3316_);
v___x_3330_ = lean_array_push(v___x_3329_, v_x_3316_);
v_sz_3331_ = lean_array_size(v___x_3330_);
v___x_3332_ = lean_expr_instantiate1(v_body_3311_, v_x_3316_);
lean_dec_ref(v_x_3316_);
v___x_3333_ = ((size_t)0ULL);
lean_inc_ref(v___x_3330_);
v_fvars_3334_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2(v_sz_3331_, v___x_3333_, v___x_3330_);
lean_inc(v_depth_3327_);
lean_inc(v_universalFVars_3326_);
v___x_3335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3335_, 0, v_universalFVars_3326_);
lean_ctor_set(v___x_3335_, 1, v_depth_3327_);
v_sz_3336_ = lean_array_size(v_fvars_3334_);
v___x_3337_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(v_fvars_3334_, v_sz_3336_, v___x_3333_, v___x_3335_);
lean_dec_ref(v_fvars_3334_);
if (lean_ptr_tag(v___x_3337_) == 0)
{
lean_object* v_a_3338_; lean_object* v_fst_3339_; lean_object* v_snd_3340_; lean_object* v___x_3342_; uint8_t v_isShared_3343_; uint8_t v_isSharedCheck_3440_; 
v_a_3338_ = lean_ctor_get(v___x_3337_, 0);
lean_inc(v_a_3338_);
lean_dec_ref_known(v___x_3337_, 1);
v_fst_3339_ = lean_ctor_get(v_a_3338_, 0);
v_snd_3340_ = lean_ctor_get(v_a_3338_, 1);
v_isSharedCheck_3440_ = !lean_is_exclusive(v_a_3338_);
if (v_isSharedCheck_3440_ == 0)
{
v___x_3342_ = v_a_3338_;
v_isShared_3343_ = v_isSharedCheck_3440_;
goto v_resetjp_3341_;
}
else
{
lean_inc(v_snd_3340_);
lean_inc(v_fst_3339_);
lean_dec(v_a_3338_);
v___x_3342_ = lean_box(0);
v_isShared_3343_ = v_isSharedCheck_3440_;
goto v_resetjp_3341_;
}
v_resetjp_3341_:
{
lean_object* v___x_3345_; 
if (v_isShared_3343_ == 0)
{
v___x_3345_ = v___x_3342_;
goto v_reusejp_3344_;
}
else
{
lean_object* v_reuseFailAlloc_3439_; 
v_reuseFailAlloc_3439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3439_, 0, v_fst_3339_);
lean_ctor_set(v_reuseFailAlloc_3439_, 1, v_snd_3340_);
v___x_3345_ = v_reuseFailAlloc_3439_;
goto v_reusejp_3344_;
}
v_reusejp_3344_:
{
lean_object* v___x_3346_; 
v___x_3346_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v___x_3332_, v___x_3345_, v___y_3318_, v___y_3319_, v___y_3320_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_);
lean_dec_ref(v___x_3345_);
if (lean_ptr_tag(v___x_3346_) == 0)
{
lean_object* v_a_3347_; lean_object* v___x_3349_; uint8_t v_isShared_3350_; uint8_t v_isSharedCheck_3438_; 
v_a_3347_ = lean_ctor_get(v___x_3346_, 0);
v_isSharedCheck_3438_ = !lean_is_exclusive(v___x_3346_);
if (v_isSharedCheck_3438_ == 0)
{
v___x_3349_ = v___x_3346_;
v_isShared_3350_ = v_isSharedCheck_3438_;
goto v_resetjp_3348_;
}
else
{
lean_inc(v_a_3347_);
lean_dec(v___x_3346_);
v___x_3349_ = lean_box(0);
v_isShared_3350_ = v_isSharedCheck_3438_;
goto v_resetjp_3348_;
}
v_resetjp_3348_:
{
lean_object* v_snd_3351_; 
v_snd_3351_ = lean_ctor_get(v_a_3347_, 1);
lean_inc(v_snd_3351_);
if (lean_obj_tag(v_snd_3351_) == 1)
{
lean_object* v_fst_3352_; lean_object* v___x_3354_; uint8_t v_isShared_3355_; uint8_t v_isSharedCheck_3423_; 
lean_del_object(v___x_3349_);
lean_dec_ref(v_e_3315_);
v_fst_3352_ = lean_ctor_get(v_a_3347_, 0);
v_isSharedCheck_3423_ = !lean_is_exclusive(v_a_3347_);
if (v_isSharedCheck_3423_ == 0)
{
lean_object* v_unused_3424_; 
v_unused_3424_ = lean_ctor_get(v_a_3347_, 1);
lean_dec(v_unused_3424_);
v___x_3354_ = v_a_3347_;
v_isShared_3355_ = v_isSharedCheck_3423_;
goto v_resetjp_3353_;
}
else
{
lean_inc(v_fst_3352_);
lean_dec(v_a_3347_);
v___x_3354_ = lean_box(0);
v_isShared_3355_ = v_isSharedCheck_3423_;
goto v_resetjp_3353_;
}
v_resetjp_3353_:
{
lean_object* v_val_3356_; lean_object* v___x_3358_; uint8_t v_isShared_3359_; uint8_t v_isSharedCheck_3422_; 
v_val_3356_ = lean_ctor_get(v_snd_3351_, 0);
v_isSharedCheck_3422_ = !lean_is_exclusive(v_snd_3351_);
if (v_isSharedCheck_3422_ == 0)
{
v___x_3358_ = v_snd_3351_;
v_isShared_3359_ = v_isSharedCheck_3422_;
goto v_resetjp_3357_;
}
else
{
lean_inc(v_val_3356_);
lean_dec(v_snd_3351_);
v___x_3358_ = lean_box(0);
v_isShared_3359_ = v_isSharedCheck_3422_;
goto v_resetjp_3357_;
}
v_resetjp_3357_:
{
lean_object* v___x_3360_; 
lean_inc_ref(v_binderType_3312_);
v___x_3360_ = l_Lean_Meta_getLevel(v_binderType_3312_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_);
if (lean_ptr_tag(v___x_3360_) == 0)
{
lean_object* v_a_3361_; uint8_t v___x_3362_; uint8_t v___x_3363_; uint8_t v___x_3364_; lean_object* v___x_3365_; 
v_a_3361_ = lean_ctor_get(v___x_3360_, 0);
lean_inc(v_a_3361_);
lean_dec_ref_known(v___x_3360_, 1);
v___x_3362_ = 0;
v___x_3363_ = 1;
v___x_3364_ = 1;
lean_inc(v_fst_3352_);
v___x_3365_ = l_Lean_Meta_mkLambdaFVars(v___x_3330_, v_fst_3352_, v___x_3362_, v___x_3363_, v___x_3362_, v___x_3363_, v___x_3364_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_);
if (lean_ptr_tag(v___x_3365_) == 0)
{
lean_object* v_a_3366_; lean_object* v___x_3367_; 
v_a_3366_ = lean_ctor_get(v___x_3365_, 0);
lean_inc(v_a_3366_);
lean_dec_ref_known(v___x_3365_, 1);
v___x_3367_ = l_Lean_Meta_mkLambdaFVars(v___x_3330_, v_val_3356_, v___x_3362_, v___x_3363_, v___x_3362_, v___x_3363_, v___x_3364_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_);
if (lean_ptr_tag(v___x_3367_) == 0)
{
lean_object* v_a_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; 
v_a_3368_ = lean_ctor_get(v___x_3367_, 0);
lean_inc(v_a_3368_);
lean_dec_ref_known(v___x_3367_, 1);
v___x_3369_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1));
v___x_3370_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__2));
v___x_3371_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3371_, 0, v_a_3361_);
lean_ctor_set(v___x_3371_, 1, v___x_3370_);
v___x_3372_ = l_Lean_mkConst(v___x_3369_, v___x_3371_);
lean_inc_ref(v_binderType_3312_);
v___x_3373_ = l_Lean_Expr_lam___override(v_binderName_3313_, v_binderType_3312_, v_body_3311_, v_binderInfo_3314_);
v___x_3374_ = l_Lean_mkApp4(v___x_3372_, v_binderType_3312_, v___x_3373_, v_a_3366_, v_a_3368_);
v___x_3375_ = l_Lean_Meta_mkForallFVars(v___x_3330_, v_fst_3352_, v___x_3362_, v___x_3363_, v___x_3363_, v___x_3364_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_);
lean_dec_ref(v___x_3330_);
if (lean_ptr_tag(v___x_3375_) == 0)
{
lean_object* v_a_3376_; lean_object* v___x_3378_; uint8_t v_isShared_3379_; uint8_t v_isSharedCheck_3389_; 
v_a_3376_ = lean_ctor_get(v___x_3375_, 0);
v_isSharedCheck_3389_ = !lean_is_exclusive(v___x_3375_);
if (v_isSharedCheck_3389_ == 0)
{
v___x_3378_ = v___x_3375_;
v_isShared_3379_ = v_isSharedCheck_3389_;
goto v_resetjp_3377_;
}
else
{
lean_inc(v_a_3376_);
lean_dec(v___x_3375_);
v___x_3378_ = lean_box(0);
v_isShared_3379_ = v_isSharedCheck_3389_;
goto v_resetjp_3377_;
}
v_resetjp_3377_:
{
lean_object* v___x_3381_; 
if (v_isShared_3359_ == 0)
{
lean_ctor_set(v___x_3358_, 0, v___x_3374_);
v___x_3381_ = v___x_3358_;
goto v_reusejp_3380_;
}
else
{
lean_object* v_reuseFailAlloc_3388_; 
v_reuseFailAlloc_3388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3388_, 0, v___x_3374_);
v___x_3381_ = v_reuseFailAlloc_3388_;
goto v_reusejp_3380_;
}
v_reusejp_3380_:
{
lean_object* v___x_3383_; 
if (v_isShared_3355_ == 0)
{
lean_ctor_set(v___x_3354_, 1, v___x_3381_);
lean_ctor_set(v___x_3354_, 0, v_a_3376_);
v___x_3383_ = v___x_3354_;
goto v_reusejp_3382_;
}
else
{
lean_object* v_reuseFailAlloc_3387_; 
v_reuseFailAlloc_3387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3387_, 0, v_a_3376_);
lean_ctor_set(v_reuseFailAlloc_3387_, 1, v___x_3381_);
v___x_3383_ = v_reuseFailAlloc_3387_;
goto v_reusejp_3382_;
}
v_reusejp_3382_:
{
lean_object* v___x_3385_; 
if (v_isShared_3379_ == 0)
{
lean_ctor_set(v___x_3378_, 0, v___x_3383_);
v___x_3385_ = v___x_3378_;
goto v_reusejp_3384_;
}
else
{
lean_object* v_reuseFailAlloc_3386_; 
v_reuseFailAlloc_3386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3386_, 0, v___x_3383_);
v___x_3385_ = v_reuseFailAlloc_3386_;
goto v_reusejp_3384_;
}
v_reusejp_3384_:
{
return v___x_3385_;
}
}
}
}
}
else
{
lean_object* v_a_3390_; lean_object* v___x_3392_; uint8_t v_isShared_3393_; uint8_t v_isSharedCheck_3397_; 
lean_dec_ref(v___x_3374_);
lean_del_object(v___x_3358_);
lean_del_object(v___x_3354_);
v_a_3390_ = lean_ctor_get(v___x_3375_, 0);
v_isSharedCheck_3397_ = !lean_is_exclusive(v___x_3375_);
if (v_isSharedCheck_3397_ == 0)
{
v___x_3392_ = v___x_3375_;
v_isShared_3393_ = v_isSharedCheck_3397_;
goto v_resetjp_3391_;
}
else
{
lean_inc(v_a_3390_);
lean_dec(v___x_3375_);
v___x_3392_ = lean_box(0);
v_isShared_3393_ = v_isSharedCheck_3397_;
goto v_resetjp_3391_;
}
v_resetjp_3391_:
{
lean_object* v___x_3395_; 
if (v_isShared_3393_ == 0)
{
v___x_3395_ = v___x_3392_;
goto v_reusejp_3394_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v_a_3390_);
v___x_3395_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3394_;
}
v_reusejp_3394_:
{
return v___x_3395_;
}
}
}
}
else
{
lean_object* v_a_3398_; lean_object* v___x_3400_; uint8_t v_isShared_3401_; uint8_t v_isSharedCheck_3405_; 
lean_dec(v_a_3366_);
lean_dec(v_a_3361_);
lean_del_object(v___x_3358_);
lean_del_object(v___x_3354_);
lean_dec(v_fst_3352_);
lean_dec_ref(v___x_3330_);
lean_dec(v_binderName_3313_);
lean_dec_ref(v_binderType_3312_);
lean_dec_ref(v_body_3311_);
v_a_3398_ = lean_ctor_get(v___x_3367_, 0);
v_isSharedCheck_3405_ = !lean_is_exclusive(v___x_3367_);
if (v_isSharedCheck_3405_ == 0)
{
v___x_3400_ = v___x_3367_;
v_isShared_3401_ = v_isSharedCheck_3405_;
goto v_resetjp_3399_;
}
else
{
lean_inc(v_a_3398_);
lean_dec(v___x_3367_);
v___x_3400_ = lean_box(0);
v_isShared_3401_ = v_isSharedCheck_3405_;
goto v_resetjp_3399_;
}
v_resetjp_3399_:
{
lean_object* v___x_3403_; 
if (v_isShared_3401_ == 0)
{
v___x_3403_ = v___x_3400_;
goto v_reusejp_3402_;
}
else
{
lean_object* v_reuseFailAlloc_3404_; 
v_reuseFailAlloc_3404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3404_, 0, v_a_3398_);
v___x_3403_ = v_reuseFailAlloc_3404_;
goto v_reusejp_3402_;
}
v_reusejp_3402_:
{
return v___x_3403_;
}
}
}
}
else
{
lean_object* v_a_3406_; lean_object* v___x_3408_; uint8_t v_isShared_3409_; uint8_t v_isSharedCheck_3413_; 
lean_dec(v_a_3361_);
lean_del_object(v___x_3358_);
lean_dec(v_val_3356_);
lean_del_object(v___x_3354_);
lean_dec(v_fst_3352_);
lean_dec_ref(v___x_3330_);
lean_dec(v_binderName_3313_);
lean_dec_ref(v_binderType_3312_);
lean_dec_ref(v_body_3311_);
v_a_3406_ = lean_ctor_get(v___x_3365_, 0);
v_isSharedCheck_3413_ = !lean_is_exclusive(v___x_3365_);
if (v_isSharedCheck_3413_ == 0)
{
v___x_3408_ = v___x_3365_;
v_isShared_3409_ = v_isSharedCheck_3413_;
goto v_resetjp_3407_;
}
else
{
lean_inc(v_a_3406_);
lean_dec(v___x_3365_);
v___x_3408_ = lean_box(0);
v_isShared_3409_ = v_isSharedCheck_3413_;
goto v_resetjp_3407_;
}
v_resetjp_3407_:
{
lean_object* v___x_3411_; 
if (v_isShared_3409_ == 0)
{
v___x_3411_ = v___x_3408_;
goto v_reusejp_3410_;
}
else
{
lean_object* v_reuseFailAlloc_3412_; 
v_reuseFailAlloc_3412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3412_, 0, v_a_3406_);
v___x_3411_ = v_reuseFailAlloc_3412_;
goto v_reusejp_3410_;
}
v_reusejp_3410_:
{
return v___x_3411_;
}
}
}
}
else
{
lean_object* v_a_3414_; lean_object* v___x_3416_; uint8_t v_isShared_3417_; uint8_t v_isSharedCheck_3421_; 
lean_del_object(v___x_3358_);
lean_dec(v_val_3356_);
lean_del_object(v___x_3354_);
lean_dec(v_fst_3352_);
lean_dec_ref(v___x_3330_);
lean_dec(v_binderName_3313_);
lean_dec_ref(v_binderType_3312_);
lean_dec_ref(v_body_3311_);
v_a_3414_ = lean_ctor_get(v___x_3360_, 0);
v_isSharedCheck_3421_ = !lean_is_exclusive(v___x_3360_);
if (v_isSharedCheck_3421_ == 0)
{
v___x_3416_ = v___x_3360_;
v_isShared_3417_ = v_isSharedCheck_3421_;
goto v_resetjp_3415_;
}
else
{
lean_inc(v_a_3414_);
lean_dec(v___x_3360_);
v___x_3416_ = lean_box(0);
v_isShared_3417_ = v_isSharedCheck_3421_;
goto v_resetjp_3415_;
}
v_resetjp_3415_:
{
lean_object* v___x_3419_; 
if (v_isShared_3417_ == 0)
{
v___x_3419_ = v___x_3416_;
goto v_reusejp_3418_;
}
else
{
lean_object* v_reuseFailAlloc_3420_; 
v_reuseFailAlloc_3420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3420_, 0, v_a_3414_);
v___x_3419_ = v_reuseFailAlloc_3420_;
goto v_reusejp_3418_;
}
v_reusejp_3418_:
{
return v___x_3419_;
}
}
}
}
}
}
else
{
lean_object* v___x_3426_; uint8_t v_isShared_3427_; uint8_t v_isSharedCheck_3435_; 
lean_dec(v_snd_3351_);
lean_dec_ref(v___x_3330_);
lean_dec(v_binderName_3313_);
lean_dec_ref(v_binderType_3312_);
lean_dec_ref(v_body_3311_);
v_isSharedCheck_3435_ = !lean_is_exclusive(v_a_3347_);
if (v_isSharedCheck_3435_ == 0)
{
lean_object* v_unused_3436_; lean_object* v_unused_3437_; 
v_unused_3436_ = lean_ctor_get(v_a_3347_, 1);
lean_dec(v_unused_3436_);
v_unused_3437_ = lean_ctor_get(v_a_3347_, 0);
lean_dec(v_unused_3437_);
v___x_3426_ = v_a_3347_;
v_isShared_3427_ = v_isSharedCheck_3435_;
goto v_resetjp_3425_;
}
else
{
lean_dec(v_a_3347_);
v___x_3426_ = lean_box(0);
v_isShared_3427_ = v_isSharedCheck_3435_;
goto v_resetjp_3425_;
}
v_resetjp_3425_:
{
lean_object* v___x_3428_; lean_object* v___x_3430_; 
v___x_3428_ = lean_box(0);
if (v_isShared_3427_ == 0)
{
lean_ctor_set(v___x_3426_, 1, v___x_3428_);
lean_ctor_set(v___x_3426_, 0, v_e_3315_);
v___x_3430_ = v___x_3426_;
goto v_reusejp_3429_;
}
else
{
lean_object* v_reuseFailAlloc_3434_; 
v_reuseFailAlloc_3434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3434_, 0, v_e_3315_);
lean_ctor_set(v_reuseFailAlloc_3434_, 1, v___x_3428_);
v___x_3430_ = v_reuseFailAlloc_3434_;
goto v_reusejp_3429_;
}
v_reusejp_3429_:
{
lean_object* v___x_3432_; 
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 0, v___x_3430_);
v___x_3432_ = v___x_3349_;
goto v_reusejp_3431_;
}
else
{
lean_object* v_reuseFailAlloc_3433_; 
v_reuseFailAlloc_3433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3433_, 0, v___x_3430_);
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
}
else
{
lean_dec_ref(v___x_3330_);
lean_dec_ref(v_e_3315_);
lean_dec(v_binderName_3313_);
lean_dec_ref(v_binderType_3312_);
lean_dec_ref(v_body_3311_);
return v___x_3346_;
}
}
}
}
else
{
lean_object* v_a_3441_; lean_object* v___x_3443_; uint8_t v_isShared_3444_; uint8_t v_isSharedCheck_3448_; 
lean_dec_ref(v___x_3332_);
lean_dec_ref(v___x_3330_);
lean_dec_ref(v_e_3315_);
lean_dec(v_binderName_3313_);
lean_dec_ref(v_binderType_3312_);
lean_dec_ref(v_body_3311_);
v_a_3441_ = lean_ctor_get(v___x_3337_, 0);
v_isSharedCheck_3448_ = !lean_is_exclusive(v___x_3337_);
if (v_isSharedCheck_3448_ == 0)
{
v___x_3443_ = v___x_3337_;
v_isShared_3444_ = v_isSharedCheck_3448_;
goto v_resetjp_3442_;
}
else
{
lean_inc(v_a_3441_);
lean_dec(v___x_3337_);
v___x_3443_ = lean_box(0);
v_isShared_3444_ = v_isSharedCheck_3448_;
goto v_resetjp_3442_;
}
v_resetjp_3442_:
{
lean_object* v___x_3446_; 
if (v_isShared_3444_ == 0)
{
v___x_3446_ = v___x_3443_;
goto v_reusejp_3445_;
}
else
{
lean_object* v_reuseFailAlloc_3447_; 
v_reuseFailAlloc_3447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3447_, 0, v_a_3441_);
v___x_3446_ = v_reuseFailAlloc_3447_;
goto v_reusejp_3445_;
}
v_reusejp_3445_:
{
return v___x_3446_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___boxed(lean_object* v_body_3449_, lean_object* v_binderType_3450_, lean_object* v_binderName_3451_, lean_object* v_binderInfo_3452_, lean_object* v_e_3453_, lean_object* v_x_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_){
_start:
{
uint8_t v_binderInfo_26852__boxed_3464_; lean_object* v_res_3465_; 
v_binderInfo_26852__boxed_3464_ = lean_unbox(v_binderInfo_3452_);
v_res_3465_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0(v_body_3449_, v_binderType_3450_, v_binderName_3451_, v_binderInfo_26852__boxed_3464_, v_e_3453_, v_x_3454_, v___y_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v___y_3462_);
lean_dec(v___y_3462_);
lean_dec_ref(v___y_3461_);
lean_dec(v___y_3460_);
lean_dec_ref(v___y_3459_);
lean_dec(v___y_3458_);
lean_dec_ref(v___y_3457_);
lean_dec(v___y_3456_);
lean_dec_ref(v___y_3455_);
return v_res_3465_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4(void){
_start:
{
lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; 
v___x_3472_ = lean_box(0);
v___x_3473_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1));
v___x_3474_ = l_Lean_mkConst(v___x_3473_, v___x_3472_);
return v___x_3474_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5(void){
_start:
{
lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; 
v___x_3475_ = lean_box(0);
v___x_3476_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__3));
v___x_3477_ = l_Lean_mkConst(v___x_3476_, v___x_3475_);
return v___x_3477_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15(void){
_start:
{
lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; 
v___x_3494_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3);
v___x_3495_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__14));
v___x_3496_ = l_Lean_mkConst(v___x_3495_, v___x_3494_);
return v___x_3496_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17(void){
_start:
{
lean_object* v___x_3498_; lean_object* v___x_3499_; 
v___x_3498_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__16));
v___x_3499_ = l_Lean_stringToMessageData(v___x_3498_);
return v___x_3499_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19(void){
_start:
{
lean_object* v___x_3501_; lean_object* v___x_3502_; 
v___x_3501_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__18));
v___x_3502_ = l_Lean_stringToMessageData(v___x_3501_);
return v___x_3502_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21(void){
_start:
{
lean_object* v___x_3504_; lean_object* v___x_3505_; 
v___x_3504_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__20));
v___x_3505_ = l_Lean_stringToMessageData(v___x_3504_);
return v___x_3505_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(lean_object* v_e_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_, lean_object* v_a_3509_, lean_object* v_a_3510_, lean_object* v_a_3511_, lean_object* v_a_3512_, lean_object* v_a_3513_, lean_object* v_a_3514_){
_start:
{
if (lean_ptr_tag(v_e_3506_) == 7)
{
lean_object* v_binderName_3520_; lean_object* v_binderType_3521_; lean_object* v_body_3522_; uint8_t v_binderInfo_3523_; lean_object* v___x_3524_; lean_object* v___f_3525_; uint8_t v___x_3526_; lean_object* v___x_3527_; 
v_binderName_3520_ = lean_ctor_get(v_e_3506_, 0);
lean_inc_n(v_binderName_3520_, 2);
v_binderType_3521_ = lean_ctor_get(v_e_3506_, 1);
lean_inc_ref_n(v_binderType_3521_, 2);
v_body_3522_ = lean_ctor_get(v_e_3506_, 2);
lean_inc_ref(v_body_3522_);
v_binderInfo_3523_ = lean_ctor_get_uint8(v_e_3506_, sizeof(void*)*3 + 8);
v___x_3524_ = lean_box(v_binderInfo_3523_);
v___f_3525_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___boxed), 15, 5);
lean_closure_set(v___f_3525_, 0, v_body_3522_);
lean_closure_set(v___f_3525_, 1, v_binderType_3521_);
lean_closure_set(v___f_3525_, 2, v_binderName_3520_);
lean_closure_set(v___f_3525_, 3, v___x_3524_);
lean_closure_set(v___f_3525_, 4, v_e_3506_);
v___x_3526_ = 0;
v___x_3527_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(v_binderName_3520_, v_binderInfo_3523_, v_binderType_3521_, v___f_3525_, v___x_3526_, v_a_3507_, v_a_3508_, v_a_3509_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_);
return v___x_3527_;
}
else
{
lean_object* v___x_3528_; 
lean_inc_ref(v_e_3506_);
v___x_3528_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_3506_, v_a_3512_);
if (lean_ptr_tag(v___x_3528_) == 0)
{
lean_object* v_a_3529_; lean_object* v___x_3530_; uint8_t v___x_3531_; 
v_a_3529_ = lean_ctor_get(v___x_3528_, 0);
lean_inc(v_a_3529_);
lean_dec_ref_known(v___x_3528_, 1);
v___x_3530_ = l_Lean_Expr_cleanupAnnotations(v_a_3529_);
lean_dec(v_a_3529_);
v___x_3531_ = l_Lean_Expr_isApp(v___x_3530_);
if (v___x_3531_ == 0)
{
lean_dec_ref(v___x_3530_);
goto v___jp_3516_;
}
else
{
lean_object* v___x_3532_; uint8_t v___x_3533_; 
v___x_3532_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3530_);
v___x_3533_ = l_Lean_Expr_isApp(v___x_3532_);
if (v___x_3533_ == 0)
{
lean_dec_ref(v___x_3532_);
lean_dec_ref(v___x_3530_);
goto v___jp_3516_;
}
else
{
lean_object* v_arg_3534_; lean_object* v_arg_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; uint8_t v___x_3538_; 
v_arg_3534_ = lean_ctor_get(v___x_3530_, 1);
lean_inc_ref(v_arg_3534_);
lean_dec_ref(v___x_3530_);
v_arg_3535_ = lean_ctor_get(v___x_3532_, 1);
lean_inc_ref(v_arg_3535_);
v___x_3536_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3532_);
lean_dec_ref(v___x_3532_);
v___x_3537_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__1));
v___x_3538_ = l_Lean_Expr_isConstOf(v___x_3536_, v___x_3537_);
if (v___x_3538_ == 0)
{
lean_object* v___x_3539_; uint8_t v___x_3540_; 
v___x_3539_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__3));
v___x_3540_ = l_Lean_Expr_isConstOf(v___x_3536_, v___x_3539_);
if (v___x_3540_ == 0)
{
lean_object* v___x_3541_; uint8_t v___x_3542_; 
v___x_3541_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1));
v___x_3542_ = l_Lean_Expr_isConstOf(v___x_3536_, v___x_3541_);
lean_dec_ref(v___x_3536_);
if (v___x_3542_ == 0)
{
lean_dec_ref(v_arg_3535_);
lean_dec_ref(v_arg_3534_);
goto v___jp_3516_;
}
else
{
lean_object* v___x_3543_; lean_object* v___x_3544_; 
v___x_3543_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4);
v___x_3544_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(v_e_3506_, v___x_3543_, v_arg_3535_, v_arg_3534_, v_a_3507_, v_a_3508_, v_a_3509_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_);
return v___x_3544_;
}
}
else
{
lean_object* v___x_3545_; lean_object* v___x_3546_; 
lean_dec_ref(v___x_3536_);
v___x_3545_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5);
v___x_3546_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(v_e_3506_, v___x_3545_, v_arg_3535_, v_arg_3534_, v_a_3507_, v_a_3508_, v_a_3509_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_);
return v___x_3546_;
}
}
else
{
lean_object* v___x_3547_; 
lean_dec_ref(v___x_3536_);
lean_inc_ref(v_arg_3535_);
v___x_3547_ = l_Lean_Meta_getLevel(v_arg_3535_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_);
if (lean_ptr_tag(v___x_3547_) == 0)
{
lean_object* v_a_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; 
v_a_3548_ = lean_ctor_get(v___x_3547_, 0);
lean_inc_n(v_a_3548_, 2);
lean_dec_ref_known(v___x_3547_, 1);
v___x_3549_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_3550_ = lean_box(0);
v___x_3551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3551_, 0, v_a_3548_);
lean_ctor_set(v___x_3551_, 1, v___x_3550_);
lean_inc_ref(v___x_3551_);
v___x_3552_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(v___x_3549_, v___x_3551_, v_a_3510_);
if (lean_ptr_tag(v___x_3552_) == 0)
{
lean_object* v_a_3553_; lean_object* v___x_3554_; 
v_a_3553_ = lean_ctor_get(v___x_3552_, 0);
lean_inc(v_a_3553_);
lean_dec_ref_known(v___x_3552_, 1);
lean_inc_ref(v_arg_3535_);
v___x_3554_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(v_a_3553_, v_arg_3535_, v_a_3509_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_);
if (lean_ptr_tag(v___x_3554_) == 0)
{
lean_object* v_a_3555_; lean_object* v___x_3556_; 
v_a_3555_ = lean_ctor_get(v___x_3554_, 0);
lean_inc(v_a_3555_);
lean_dec_ref_known(v___x_3554_, 1);
v___x_3556_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_3555_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_);
if (lean_ptr_tag(v___x_3556_) == 0)
{
lean_object* v_a_3557_; 
v_a_3557_ = lean_ctor_get(v___x_3556_, 0);
lean_inc(v_a_3557_);
lean_dec_ref_known(v___x_3556_, 1);
if (lean_obj_tag(v_a_3557_) == 1)
{
lean_object* v_val_3558_; lean_object* v___x_3560_; uint8_t v_isShared_3561_; uint8_t v_isSharedCheck_3648_; 
v_val_3558_ = lean_ctor_get(v_a_3557_, 0);
v_isSharedCheck_3648_ = !lean_is_exclusive(v_a_3557_);
if (v_isSharedCheck_3648_ == 0)
{
v___x_3560_ = v_a_3557_;
v_isShared_3561_ = v_isSharedCheck_3648_;
goto v_resetjp_3559_;
}
else
{
lean_inc(v_val_3558_);
lean_dec(v_a_3557_);
v___x_3560_ = lean_box(0);
v_isShared_3561_ = v_isSharedCheck_3648_;
goto v_resetjp_3559_;
}
v_resetjp_3559_:
{
lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___y_3569_; 
v___x_3562_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__8));
lean_inc_ref(v___x_3551_);
v___x_3563_ = l_Lean_mkConst(v___x_3562_, v___x_3551_);
lean_inc_ref_n(v_arg_3534_, 2);
lean_inc(v_val_3558_);
lean_inc_ref_n(v_arg_3535_, 2);
v___x_3564_ = l_Lean_mkApp3(v___x_3563_, v_arg_3535_, v_val_3558_, v_arg_3534_);
v___x_3565_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__12));
v___x_3566_ = l_Lean_mkConst(v___x_3565_, v___x_3551_);
v___x_3567_ = l_Lean_mkApp3(v___x_3566_, v_arg_3535_, v_val_3558_, v_arg_3534_);
if (lean_ptr_tag(v_arg_3534_) == 6)
{
lean_object* v_binderName_3645_; lean_object* v___x_3646_; 
v_binderName_3645_ = lean_ctor_get(v_arg_3534_, 0);
lean_inc(v_binderName_3645_);
v___x_3646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3646_, 0, v_binderName_3645_);
v___y_3569_ = v___x_3646_;
goto v___jp_3568_;
}
else
{
lean_object* v___x_3647_; 
v___x_3647_ = lean_box(0);
v___y_3569_ = v___x_3647_;
goto v___jp_3568_;
}
v___jp_3568_:
{
lean_object* v___x_3570_; 
lean_inc_ref(v___x_3564_);
lean_inc_ref(v_arg_3535_);
lean_inc(v_a_3548_);
v___x_3570_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn(v_a_3548_, v_arg_3535_, v___y_3569_, v___x_3564_, v_a_3507_, v_a_3508_, v_a_3509_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_);
if (lean_ptr_tag(v___x_3570_) == 0)
{
lean_object* v_a_3571_; lean_object* v_fst_3572_; lean_object* v_snd_3573_; lean_object* v___x_3575_; uint8_t v_isShared_3576_; uint8_t v_isSharedCheck_3636_; 
v_a_3571_ = lean_ctor_get(v___x_3570_, 0);
lean_inc(v_a_3571_);
lean_dec_ref_known(v___x_3570_, 1);
v_fst_3572_ = lean_ctor_get(v_a_3571_, 0);
v_snd_3573_ = lean_ctor_get(v_a_3571_, 1);
v_isSharedCheck_3636_ = !lean_is_exclusive(v_a_3571_);
if (v_isSharedCheck_3636_ == 0)
{
v___x_3575_ = v_a_3571_;
v_isShared_3576_ = v_isSharedCheck_3636_;
goto v_resetjp_3574_;
}
else
{
lean_inc(v_snd_3573_);
lean_inc(v_fst_3572_);
lean_dec(v_a_3571_);
v___x_3575_ = lean_box(0);
v_isShared_3576_ = v_isSharedCheck_3636_;
goto v_resetjp_3574_;
}
v_resetjp_3574_:
{
lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3584_; 
v___x_3577_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1);
lean_inc_ref(v___x_3564_);
lean_inc_ref_n(v_arg_3534_, 2);
v___x_3578_ = l_Lean_Expr_app___override(v_arg_3534_, v___x_3564_);
lean_inc(v_fst_3572_);
v___x_3579_ = l_Lean_Expr_app___override(v_arg_3534_, v_fst_3572_);
v___x_3580_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__1));
v___x_3581_ = lean_unsigned_to_nat(1u);
v___x_3582_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3);
if (v_isShared_3576_ == 0)
{
lean_ctor_set_tag(v___x_3575_, 1);
lean_ctor_set(v___x_3575_, 1, v___x_3582_);
lean_ctor_set(v___x_3575_, 0, v_a_3548_);
v___x_3584_ = v___x_3575_;
goto v_reusejp_3583_;
}
else
{
lean_object* v_reuseFailAlloc_3635_; 
v_reuseFailAlloc_3635_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3635_, 0, v_a_3548_);
lean_ctor_set(v_reuseFailAlloc_3635_, 1, v___x_3582_);
v___x_3584_ = v_reuseFailAlloc_3635_;
goto v_reusejp_3583_;
}
v_reusejp_3583_:
{
lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; 
v___x_3585_ = l_Lean_mkConst(v___x_3580_, v___x_3584_);
lean_inc_ref(v_arg_3534_);
lean_inc(v_fst_3572_);
v___x_3586_ = l_Lean_mkApp6(v___x_3585_, v_arg_3535_, v___x_3577_, v___x_3564_, v_fst_3572_, v_arg_3534_, v_snd_3573_);
v___x_3587_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15);
lean_inc_ref(v___x_3579_);
lean_inc_ref(v_e_3506_);
v___x_3588_ = l_Lean_mkApp6(v___x_3587_, v___x_3577_, v_e_3506_, v___x_3578_, v___x_3579_, v___x_3567_, v___x_3586_);
v___x_3589_ = lean_mk_empty_array_with_capacity(v___x_3581_);
v___x_3590_ = lean_array_push(v___x_3589_, v_fst_3572_);
v___x_3591_ = l_Lean_Expr_beta(v_arg_3534_, v___x_3590_);
v___x_3592_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v___x_3591_, v_a_3507_, v_a_3508_, v_a_3509_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_);
if (lean_ptr_tag(v___x_3592_) == 0)
{
lean_object* v_a_3593_; lean_object* v___x_3595_; uint8_t v_isShared_3596_; uint8_t v_isSharedCheck_3634_; 
v_a_3593_ = lean_ctor_get(v___x_3592_, 0);
v_isSharedCheck_3634_ = !lean_is_exclusive(v___x_3592_);
if (v_isSharedCheck_3634_ == 0)
{
v___x_3595_ = v___x_3592_;
v_isShared_3596_ = v_isSharedCheck_3634_;
goto v_resetjp_3594_;
}
else
{
lean_inc(v_a_3593_);
lean_dec(v___x_3592_);
v___x_3595_ = lean_box(0);
v_isShared_3596_ = v_isSharedCheck_3634_;
goto v_resetjp_3594_;
}
v_resetjp_3594_:
{
lean_object* v_snd_3597_; 
v_snd_3597_ = lean_ctor_get(v_a_3593_, 1);
lean_inc(v_snd_3597_);
if (lean_obj_tag(v_snd_3597_) == 1)
{
lean_object* v_fst_3598_; lean_object* v___x_3600_; uint8_t v_isShared_3601_; uint8_t v_isSharedCheck_3617_; 
lean_del_object(v___x_3560_);
v_fst_3598_ = lean_ctor_get(v_a_3593_, 0);
v_isSharedCheck_3617_ = !lean_is_exclusive(v_a_3593_);
if (v_isSharedCheck_3617_ == 0)
{
lean_object* v_unused_3618_; 
v_unused_3618_ = lean_ctor_get(v_a_3593_, 1);
lean_dec(v_unused_3618_);
v___x_3600_ = v_a_3593_;
v_isShared_3601_ = v_isSharedCheck_3617_;
goto v_resetjp_3599_;
}
else
{
lean_inc(v_fst_3598_);
lean_dec(v_a_3593_);
v___x_3600_ = lean_box(0);
v_isShared_3601_ = v_isSharedCheck_3617_;
goto v_resetjp_3599_;
}
v_resetjp_3599_:
{
lean_object* v_val_3602_; lean_object* v___x_3604_; uint8_t v_isShared_3605_; uint8_t v_isSharedCheck_3616_; 
v_val_3602_ = lean_ctor_get(v_snd_3597_, 0);
v_isSharedCheck_3616_ = !lean_is_exclusive(v_snd_3597_);
if (v_isSharedCheck_3616_ == 0)
{
v___x_3604_ = v_snd_3597_;
v_isShared_3605_ = v_isSharedCheck_3616_;
goto v_resetjp_3603_;
}
else
{
lean_inc(v_val_3602_);
lean_dec(v_snd_3597_);
v___x_3604_ = lean_box(0);
v_isShared_3605_ = v_isSharedCheck_3616_;
goto v_resetjp_3603_;
}
v_resetjp_3603_:
{
lean_object* v___x_3606_; lean_object* v___x_3608_; 
lean_inc(v_fst_3598_);
v___x_3606_ = l_Lean_mkApp6(v___x_3587_, v___x_3577_, v_e_3506_, v___x_3579_, v_fst_3598_, v___x_3588_, v_val_3602_);
if (v_isShared_3605_ == 0)
{
lean_ctor_set(v___x_3604_, 0, v___x_3606_);
v___x_3608_ = v___x_3604_;
goto v_reusejp_3607_;
}
else
{
lean_object* v_reuseFailAlloc_3615_; 
v_reuseFailAlloc_3615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3615_, 0, v___x_3606_);
v___x_3608_ = v_reuseFailAlloc_3615_;
goto v_reusejp_3607_;
}
v_reusejp_3607_:
{
lean_object* v___x_3610_; 
if (v_isShared_3601_ == 0)
{
lean_ctor_set(v___x_3600_, 1, v___x_3608_);
v___x_3610_ = v___x_3600_;
goto v_reusejp_3609_;
}
else
{
lean_object* v_reuseFailAlloc_3614_; 
v_reuseFailAlloc_3614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3614_, 0, v_fst_3598_);
lean_ctor_set(v_reuseFailAlloc_3614_, 1, v___x_3608_);
v___x_3610_ = v_reuseFailAlloc_3614_;
goto v_reusejp_3609_;
}
v_reusejp_3609_:
{
lean_object* v___x_3612_; 
if (v_isShared_3596_ == 0)
{
lean_ctor_set(v___x_3595_, 0, v___x_3610_);
v___x_3612_ = v___x_3595_;
goto v_reusejp_3611_;
}
else
{
lean_object* v_reuseFailAlloc_3613_; 
v_reuseFailAlloc_3613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3613_, 0, v___x_3610_);
v___x_3612_ = v_reuseFailAlloc_3613_;
goto v_reusejp_3611_;
}
v_reusejp_3611_:
{
return v___x_3612_;
}
}
}
}
}
}
else
{
lean_object* v_fst_3619_; lean_object* v___x_3621_; uint8_t v_isShared_3622_; uint8_t v_isSharedCheck_3632_; 
lean_dec(v_snd_3597_);
lean_dec_ref(v___x_3579_);
lean_dec_ref(v_e_3506_);
v_fst_3619_ = lean_ctor_get(v_a_3593_, 0);
v_isSharedCheck_3632_ = !lean_is_exclusive(v_a_3593_);
if (v_isSharedCheck_3632_ == 0)
{
lean_object* v_unused_3633_; 
v_unused_3633_ = lean_ctor_get(v_a_3593_, 1);
lean_dec(v_unused_3633_);
v___x_3621_ = v_a_3593_;
v_isShared_3622_ = v_isSharedCheck_3632_;
goto v_resetjp_3620_;
}
else
{
lean_inc(v_fst_3619_);
lean_dec(v_a_3593_);
v___x_3621_ = lean_box(0);
v_isShared_3622_ = v_isSharedCheck_3632_;
goto v_resetjp_3620_;
}
v_resetjp_3620_:
{
lean_object* v___x_3624_; 
if (v_isShared_3561_ == 0)
{
lean_ctor_set(v___x_3560_, 0, v___x_3588_);
v___x_3624_ = v___x_3560_;
goto v_reusejp_3623_;
}
else
{
lean_object* v_reuseFailAlloc_3631_; 
v_reuseFailAlloc_3631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3631_, 0, v___x_3588_);
v___x_3624_ = v_reuseFailAlloc_3631_;
goto v_reusejp_3623_;
}
v_reusejp_3623_:
{
lean_object* v___x_3626_; 
if (v_isShared_3622_ == 0)
{
lean_ctor_set(v___x_3621_, 1, v___x_3624_);
v___x_3626_ = v___x_3621_;
goto v_reusejp_3625_;
}
else
{
lean_object* v_reuseFailAlloc_3630_; 
v_reuseFailAlloc_3630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3630_, 0, v_fst_3619_);
lean_ctor_set(v_reuseFailAlloc_3630_, 1, v___x_3624_);
v___x_3626_ = v_reuseFailAlloc_3630_;
goto v_reusejp_3625_;
}
v_reusejp_3625_:
{
lean_object* v___x_3628_; 
if (v_isShared_3596_ == 0)
{
lean_ctor_set(v___x_3595_, 0, v___x_3626_);
v___x_3628_ = v___x_3595_;
goto v_reusejp_3627_;
}
else
{
lean_object* v_reuseFailAlloc_3629_; 
v_reuseFailAlloc_3629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3629_, 0, v___x_3626_);
v___x_3628_ = v_reuseFailAlloc_3629_;
goto v_reusejp_3627_;
}
v_reusejp_3627_:
{
return v___x_3628_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_3588_);
lean_dec_ref(v___x_3579_);
lean_del_object(v___x_3560_);
lean_dec_ref(v_e_3506_);
return v___x_3592_;
}
}
}
}
else
{
lean_object* v_a_3637_; lean_object* v___x_3639_; uint8_t v_isShared_3640_; uint8_t v_isSharedCheck_3644_; 
lean_dec_ref(v___x_3567_);
lean_dec_ref(v___x_3564_);
lean_del_object(v___x_3560_);
lean_dec(v_a_3548_);
lean_dec_ref(v_arg_3535_);
lean_dec_ref(v_arg_3534_);
lean_dec_ref(v_e_3506_);
v_a_3637_ = lean_ctor_get(v___x_3570_, 0);
v_isSharedCheck_3644_ = !lean_is_exclusive(v___x_3570_);
if (v_isSharedCheck_3644_ == 0)
{
v___x_3639_ = v___x_3570_;
v_isShared_3640_ = v_isSharedCheck_3644_;
goto v_resetjp_3638_;
}
else
{
lean_inc(v_a_3637_);
lean_dec(v___x_3570_);
v___x_3639_ = lean_box(0);
v_isShared_3640_ = v_isSharedCheck_3644_;
goto v_resetjp_3638_;
}
v_resetjp_3638_:
{
lean_object* v___x_3642_; 
if (v_isShared_3640_ == 0)
{
v___x_3642_ = v___x_3639_;
goto v_reusejp_3641_;
}
else
{
lean_object* v_reuseFailAlloc_3643_; 
v_reuseFailAlloc_3643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3643_, 0, v_a_3637_);
v___x_3642_ = v_reuseFailAlloc_3643_;
goto v_reusejp_3641_;
}
v_reusejp_3641_:
{
return v___x_3642_;
}
}
}
}
}
}
else
{
lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; 
lean_dec(v_a_3557_);
lean_dec_ref_known(v___x_3551_, 2);
lean_dec(v_a_3548_);
lean_dec_ref(v_arg_3534_);
v___x_3649_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17);
v___x_3650_ = l_Lean_MessageData_ofExpr(v_e_3506_);
v___x_3651_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3651_, 0, v___x_3649_);
lean_ctor_set(v___x_3651_, 1, v___x_3650_);
v___x_3652_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19);
v___x_3653_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3653_, 0, v___x_3651_);
lean_ctor_set(v___x_3653_, 1, v___x_3652_);
v___x_3654_ = l_Lean_MessageData_ofExpr(v_arg_3535_);
v___x_3655_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3655_, 0, v___x_3653_);
lean_ctor_set(v___x_3655_, 1, v___x_3654_);
v___x_3656_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21);
v___x_3657_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3657_, 0, v___x_3655_);
lean_ctor_set(v___x_3657_, 1, v___x_3656_);
v___x_3658_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(v___x_3657_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_);
return v___x_3658_;
}
}
else
{
lean_object* v_a_3659_; lean_object* v___x_3661_; uint8_t v_isShared_3662_; uint8_t v_isSharedCheck_3666_; 
lean_dec_ref_known(v___x_3551_, 2);
lean_dec(v_a_3548_);
lean_dec_ref(v_arg_3535_);
lean_dec_ref(v_arg_3534_);
lean_dec_ref(v_e_3506_);
v_a_3659_ = lean_ctor_get(v___x_3556_, 0);
v_isSharedCheck_3666_ = !lean_is_exclusive(v___x_3556_);
if (v_isSharedCheck_3666_ == 0)
{
v___x_3661_ = v___x_3556_;
v_isShared_3662_ = v_isSharedCheck_3666_;
goto v_resetjp_3660_;
}
else
{
lean_inc(v_a_3659_);
lean_dec(v___x_3556_);
v___x_3661_ = lean_box(0);
v_isShared_3662_ = v_isSharedCheck_3666_;
goto v_resetjp_3660_;
}
v_resetjp_3660_:
{
lean_object* v___x_3664_; 
if (v_isShared_3662_ == 0)
{
v___x_3664_ = v___x_3661_;
goto v_reusejp_3663_;
}
else
{
lean_object* v_reuseFailAlloc_3665_; 
v_reuseFailAlloc_3665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3665_, 0, v_a_3659_);
v___x_3664_ = v_reuseFailAlloc_3665_;
goto v_reusejp_3663_;
}
v_reusejp_3663_:
{
return v___x_3664_;
}
}
}
}
else
{
lean_object* v_a_3667_; lean_object* v___x_3669_; uint8_t v_isShared_3670_; uint8_t v_isSharedCheck_3674_; 
lean_dec_ref_known(v___x_3551_, 2);
lean_dec(v_a_3548_);
lean_dec_ref(v_arg_3535_);
lean_dec_ref(v_arg_3534_);
lean_dec_ref(v_e_3506_);
v_a_3667_ = lean_ctor_get(v___x_3554_, 0);
v_isSharedCheck_3674_ = !lean_is_exclusive(v___x_3554_);
if (v_isSharedCheck_3674_ == 0)
{
v___x_3669_ = v___x_3554_;
v_isShared_3670_ = v_isSharedCheck_3674_;
goto v_resetjp_3668_;
}
else
{
lean_inc(v_a_3667_);
lean_dec(v___x_3554_);
v___x_3669_ = lean_box(0);
v_isShared_3670_ = v_isSharedCheck_3674_;
goto v_resetjp_3668_;
}
v_resetjp_3668_:
{
lean_object* v___x_3672_; 
if (v_isShared_3670_ == 0)
{
v___x_3672_ = v___x_3669_;
goto v_reusejp_3671_;
}
else
{
lean_object* v_reuseFailAlloc_3673_; 
v_reuseFailAlloc_3673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3673_, 0, v_a_3667_);
v___x_3672_ = v_reuseFailAlloc_3673_;
goto v_reusejp_3671_;
}
v_reusejp_3671_:
{
return v___x_3672_;
}
}
}
}
else
{
lean_object* v_a_3675_; lean_object* v___x_3677_; uint8_t v_isShared_3678_; uint8_t v_isSharedCheck_3682_; 
lean_dec_ref_known(v___x_3551_, 2);
lean_dec(v_a_3548_);
lean_dec_ref(v_arg_3535_);
lean_dec_ref(v_arg_3534_);
lean_dec_ref(v_e_3506_);
v_a_3675_ = lean_ctor_get(v___x_3552_, 0);
v_isSharedCheck_3682_ = !lean_is_exclusive(v___x_3552_);
if (v_isSharedCheck_3682_ == 0)
{
v___x_3677_ = v___x_3552_;
v_isShared_3678_ = v_isSharedCheck_3682_;
goto v_resetjp_3676_;
}
else
{
lean_inc(v_a_3675_);
lean_dec(v___x_3552_);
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
v_reuseFailAlloc_3681_ = lean_alloc_ctor(1, 1, 0);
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
}
else
{
lean_object* v_a_3683_; lean_object* v___x_3685_; uint8_t v_isShared_3686_; uint8_t v_isSharedCheck_3690_; 
lean_dec_ref(v_arg_3535_);
lean_dec_ref(v_arg_3534_);
lean_dec_ref(v_e_3506_);
v_a_3683_ = lean_ctor_get(v___x_3547_, 0);
v_isSharedCheck_3690_ = !lean_is_exclusive(v___x_3547_);
if (v_isSharedCheck_3690_ == 0)
{
v___x_3685_ = v___x_3547_;
v_isShared_3686_ = v_isSharedCheck_3690_;
goto v_resetjp_3684_;
}
else
{
lean_inc(v_a_3683_);
lean_dec(v___x_3547_);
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
}
}
else
{
lean_object* v_a_3691_; lean_object* v___x_3693_; uint8_t v_isShared_3694_; uint8_t v_isSharedCheck_3698_; 
lean_dec_ref(v_e_3506_);
v_a_3691_ = lean_ctor_get(v___x_3528_, 0);
v_isSharedCheck_3698_ = !lean_is_exclusive(v___x_3528_);
if (v_isSharedCheck_3698_ == 0)
{
v___x_3693_ = v___x_3528_;
v_isShared_3694_ = v_isSharedCheck_3698_;
goto v_resetjp_3692_;
}
else
{
lean_inc(v_a_3691_);
lean_dec(v___x_3528_);
v___x_3693_ = lean_box(0);
v_isShared_3694_ = v_isSharedCheck_3698_;
goto v_resetjp_3692_;
}
v_resetjp_3692_:
{
lean_object* v___x_3696_; 
if (v_isShared_3694_ == 0)
{
v___x_3696_ = v___x_3693_;
goto v_reusejp_3695_;
}
else
{
lean_object* v_reuseFailAlloc_3697_; 
v_reuseFailAlloc_3697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3697_, 0, v_a_3691_);
v___x_3696_ = v_reuseFailAlloc_3697_;
goto v_reusejp_3695_;
}
v_reusejp_3695_:
{
return v___x_3696_;
}
}
}
}
v___jp_3516_:
{
lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; 
v___x_3517_ = lean_box(0);
v___x_3518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3518_, 0, v_e_3506_);
lean_ctor_set(v___x_3518_, 1, v___x_3517_);
v___x_3519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3519_, 0, v___x_3518_);
return v___x_3519_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(lean_object* v_e_3699_, lean_object* v_op_3700_, lean_object* v_lhs_3701_, lean_object* v_rhs_3702_, lean_object* v_a_3703_, lean_object* v_a_3704_, lean_object* v_a_3705_, lean_object* v_a_3706_, lean_object* v_a_3707_, lean_object* v_a_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_){
_start:
{
lean_object* v___x_3712_; 
lean_inc_ref(v_lhs_3701_);
v___x_3712_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_lhs_3701_, v_a_3703_, v_a_3704_, v_a_3705_, v_a_3706_, v_a_3707_, v_a_3708_, v_a_3709_, v_a_3710_);
if (lean_ptr_tag(v___x_3712_) == 0)
{
lean_object* v_a_3713_; lean_object* v___x_3715_; uint8_t v_isShared_3716_; uint8_t v_isSharedCheck_3750_; 
v_a_3713_ = lean_ctor_get(v___x_3712_, 0);
v_isSharedCheck_3750_ = !lean_is_exclusive(v___x_3712_);
if (v_isSharedCheck_3750_ == 0)
{
v___x_3715_ = v___x_3712_;
v_isShared_3716_ = v_isSharedCheck_3750_;
goto v_resetjp_3714_;
}
else
{
lean_inc(v_a_3713_);
lean_dec(v___x_3712_);
v___x_3715_ = lean_box(0);
v_isShared_3716_ = v_isSharedCheck_3750_;
goto v_resetjp_3714_;
}
v_resetjp_3714_:
{
lean_object* v_fst_3717_; lean_object* v_snd_3718_; lean_object* v___x_3720_; uint8_t v_isShared_3721_; uint8_t v_isSharedCheck_3749_; 
v_fst_3717_ = lean_ctor_get(v_a_3713_, 0);
v_snd_3718_ = lean_ctor_get(v_a_3713_, 1);
v_isSharedCheck_3749_ = !lean_is_exclusive(v_a_3713_);
if (v_isSharedCheck_3749_ == 0)
{
v___x_3720_ = v_a_3713_;
v_isShared_3721_ = v_isSharedCheck_3749_;
goto v_resetjp_3719_;
}
else
{
lean_inc(v_snd_3718_);
lean_inc(v_fst_3717_);
lean_dec(v_a_3713_);
v___x_3720_ = lean_box(0);
v_isShared_3721_ = v_isSharedCheck_3749_;
goto v_resetjp_3719_;
}
v_resetjp_3719_:
{
lean_object* v___x_3722_; 
lean_inc_ref(v_rhs_3702_);
v___x_3722_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_rhs_3702_, v_a_3703_, v_a_3704_, v_a_3705_, v_a_3706_, v_a_3707_, v_a_3708_, v_a_3709_, v_a_3710_);
if (lean_ptr_tag(v___x_3722_) == 0)
{
lean_object* v_a_3723_; lean_object* v___x_3725_; uint8_t v_isShared_3726_; uint8_t v_isSharedCheck_3748_; 
v_a_3723_ = lean_ctor_get(v___x_3722_, 0);
v_isSharedCheck_3748_ = !lean_is_exclusive(v___x_3722_);
if (v_isSharedCheck_3748_ == 0)
{
v___x_3725_ = v___x_3722_;
v_isShared_3726_ = v_isSharedCheck_3748_;
goto v_resetjp_3724_;
}
else
{
lean_inc(v_a_3723_);
lean_dec(v___x_3722_);
v___x_3725_ = lean_box(0);
v_isShared_3726_ = v_isSharedCheck_3748_;
goto v_resetjp_3724_;
}
v_resetjp_3724_:
{
lean_object* v_fst_3727_; lean_object* v_snd_3728_; lean_object* v___x_3730_; uint8_t v_isShared_3731_; uint8_t v_isSharedCheck_3747_; 
v_fst_3727_ = lean_ctor_get(v_a_3723_, 0);
v_snd_3728_ = lean_ctor_get(v_a_3723_, 1);
v_isSharedCheck_3747_ = !lean_is_exclusive(v_a_3723_);
if (v_isSharedCheck_3747_ == 0)
{
v___x_3730_ = v_a_3723_;
v_isShared_3731_ = v_isSharedCheck_3747_;
goto v_resetjp_3729_;
}
else
{
lean_inc(v_snd_3728_);
lean_inc(v_fst_3727_);
lean_dec(v_a_3723_);
v___x_3730_ = lean_box(0);
v_isShared_3731_ = v_isSharedCheck_3747_;
goto v_resetjp_3729_;
}
v_resetjp_3729_:
{
if (!lean_is_scalar(v_snd_3718_))
{
lean_del_object(v___x_3720_);
lean_del_object(v___x_3715_);
lean_dec_ref(v_e_3699_);
goto v___jp_3732_;
}
else
{
if (!lean_is_scalar(v_snd_3728_))
{
lean_del_object(v___x_3720_);
lean_del_object(v___x_3715_);
lean_dec_ref(v_e_3699_);
goto v___jp_3732_;
}
else
{
lean_object* v___x_3742_; 
lean_del_object(v___x_3730_);
lean_dec(v_fst_3727_);
lean_del_object(v___x_3725_);
lean_dec(v_fst_3717_);
lean_dec_ref(v_rhs_3702_);
lean_dec_ref(v_lhs_3701_);
lean_dec_ref(v_op_3700_);
if (v_isShared_3721_ == 0)
{
lean_ctor_set(v___x_3720_, 1, v_snd_3728_);
lean_ctor_set(v___x_3720_, 0, v_e_3699_);
v___x_3742_ = v___x_3720_;
goto v_reusejp_3741_;
}
else
{
lean_object* v_reuseFailAlloc_3746_; 
v_reuseFailAlloc_3746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3746_, 0, v_e_3699_);
lean_ctor_set(v_reuseFailAlloc_3746_, 1, v_snd_3728_);
v___x_3742_ = v_reuseFailAlloc_3746_;
goto v_reusejp_3741_;
}
v_reusejp_3741_:
{
lean_object* v___x_3744_; 
if (v_isShared_3716_ == 0)
{
lean_ctor_set(v___x_3715_, 0, v___x_3742_);
v___x_3744_ = v___x_3715_;
goto v_reusejp_3743_;
}
else
{
lean_object* v_reuseFailAlloc_3745_; 
v_reuseFailAlloc_3745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3745_, 0, v___x_3742_);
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
v___jp_3732_:
{
lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3736_; 
lean_inc(v_fst_3727_);
lean_inc(v_fst_3717_);
lean_inc_ref(v_op_3700_);
v___x_3733_ = l_Lean_mkAppB(v_op_3700_, v_fst_3717_, v_fst_3727_);
v___x_3734_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082(v_op_3700_, v_lhs_3701_, v_fst_3717_, v_rhs_3702_, v_fst_3727_, v_snd_3718_, v_snd_3728_);
if (v_isShared_3731_ == 0)
{
lean_ctor_set(v___x_3730_, 1, v___x_3734_);
lean_ctor_set(v___x_3730_, 0, v___x_3733_);
v___x_3736_ = v___x_3730_;
goto v_reusejp_3735_;
}
else
{
lean_object* v_reuseFailAlloc_3740_; 
v_reuseFailAlloc_3740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3740_, 0, v___x_3733_);
lean_ctor_set(v_reuseFailAlloc_3740_, 1, v___x_3734_);
v___x_3736_ = v_reuseFailAlloc_3740_;
goto v_reusejp_3735_;
}
v_reusejp_3735_:
{
lean_object* v___x_3738_; 
if (v_isShared_3726_ == 0)
{
lean_ctor_set(v___x_3725_, 0, v___x_3736_);
v___x_3738_ = v___x_3725_;
goto v_reusejp_3737_;
}
else
{
lean_object* v_reuseFailAlloc_3739_; 
v_reuseFailAlloc_3739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3739_, 0, v___x_3736_);
v___x_3738_ = v_reuseFailAlloc_3739_;
goto v_reusejp_3737_;
}
v_reusejp_3737_:
{
return v___x_3738_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_3720_);
lean_dec(v_snd_3718_);
lean_dec(v_fst_3717_);
lean_del_object(v___x_3715_);
lean_dec_ref(v_rhs_3702_);
lean_dec_ref(v_lhs_3701_);
lean_dec_ref(v_op_3700_);
lean_dec_ref(v_e_3699_);
return v___x_3722_;
}
}
}
}
else
{
lean_dec_ref(v_rhs_3702_);
lean_dec_ref(v_lhs_3701_);
lean_dec_ref(v_op_3700_);
lean_dec_ref(v_e_3699_);
return v___x_3712_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary___boxed(lean_object* v_e_3751_, lean_object* v_op_3752_, lean_object* v_lhs_3753_, lean_object* v_rhs_3754_, lean_object* v_a_3755_, lean_object* v_a_3756_, lean_object* v_a_3757_, lean_object* v_a_3758_, lean_object* v_a_3759_, lean_object* v_a_3760_, lean_object* v_a_3761_, lean_object* v_a_3762_, lean_object* v_a_3763_){
_start:
{
lean_object* v_res_3764_; 
v_res_3764_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(v_e_3751_, v_op_3752_, v_lhs_3753_, v_rhs_3754_, v_a_3755_, v_a_3756_, v_a_3757_, v_a_3758_, v_a_3759_, v_a_3760_, v_a_3761_, v_a_3762_);
lean_dec(v_a_3762_);
lean_dec_ref(v_a_3761_);
lean_dec(v_a_3760_);
lean_dec_ref(v_a_3759_);
lean_dec(v_a_3758_);
lean_dec_ref(v_a_3757_);
lean_dec(v_a_3756_);
lean_dec_ref(v_a_3755_);
return v_res_3764_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___boxed(lean_object* v_e_3765_, lean_object* v_a_3766_, lean_object* v_a_3767_, lean_object* v_a_3768_, lean_object* v_a_3769_, lean_object* v_a_3770_, lean_object* v_a_3771_, lean_object* v_a_3772_, lean_object* v_a_3773_, lean_object* v_a_3774_){
_start:
{
lean_object* v_res_3775_; 
v_res_3775_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_e_3765_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_, v_a_3770_, v_a_3771_, v_a_3772_, v_a_3773_);
lean_dec(v_a_3773_);
lean_dec_ref(v_a_3772_);
lean_dec(v_a_3771_);
lean_dec_ref(v_a_3770_);
lean_dec(v_a_3769_);
lean_dec_ref(v_a_3768_);
lean_dec(v_a_3767_);
lean_dec_ref(v_a_3766_);
return v_res_3775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4(lean_object* v_00_u03b1_3776_, lean_object* v_name_3777_, uint8_t v_bi_3778_, lean_object* v_type_3779_, lean_object* v_k_3780_, uint8_t v_kind_3781_, lean_object* v___y_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_){
_start:
{
lean_object* v___x_3791_; 
v___x_3791_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(v_name_3777_, v_bi_3778_, v_type_3779_, v_k_3780_, v_kind_3781_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_, v___y_3786_, v___y_3787_, v___y_3788_, v___y_3789_);
return v___x_3791_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___boxed(lean_object* v_00_u03b1_3792_, lean_object* v_name_3793_, lean_object* v_bi_3794_, lean_object* v_type_3795_, lean_object* v_k_3796_, lean_object* v_kind_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_){
_start:
{
uint8_t v_bi_boxed_3807_; uint8_t v_kind_boxed_3808_; lean_object* v_res_3809_; 
v_bi_boxed_3807_ = lean_unbox(v_bi_3794_);
v_kind_boxed_3808_ = lean_unbox(v_kind_3797_);
v_res_3809_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4(v_00_u03b1_3792_, v_name_3793_, v_bi_boxed_3807_, v_type_3795_, v_k_3796_, v_kind_boxed_3808_, v___y_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_, v___y_3805_);
lean_dec(v___y_3805_);
lean_dec_ref(v___y_3804_);
lean_dec(v___y_3803_);
lean_dec_ref(v___y_3802_);
lean_dec(v___y_3801_);
lean_dec_ref(v___y_3800_);
lean_dec(v___y_3799_);
lean_dec_ref(v___y_3798_);
return v_res_3809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5(lean_object* v_declName_3810_, lean_object* v_us_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_){
_start:
{
lean_object* v___x_3821_; 
v___x_3821_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(v_declName_3810_, v_us_3811_, v___y_3815_);
return v___x_3821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___boxed(lean_object* v_declName_3822_, lean_object* v_us_3823_, lean_object* v___y_3824_, lean_object* v___y_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_){
_start:
{
lean_object* v_res_3833_; 
v_res_3833_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5(v_declName_3822_, v_us_3823_, v___y_3824_, v___y_3825_, v___y_3826_, v___y_3827_, v___y_3828_, v___y_3829_, v___y_3830_, v___y_3831_);
lean_dec(v___y_3831_);
lean_dec_ref(v___y_3830_);
lean_dec(v___y_3829_);
lean_dec_ref(v___y_3828_);
lean_dec(v___y_3827_);
lean_dec_ref(v___y_3826_);
lean_dec(v___y_3825_);
lean_dec_ref(v___y_3824_);
return v_res_3833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6(lean_object* v_f_3834_, lean_object* v_a_3835_, lean_object* v___y_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_, lean_object* v___y_3841_, lean_object* v___y_3842_, lean_object* v___y_3843_){
_start:
{
lean_object* v___x_3845_; 
v___x_3845_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(v_f_3834_, v_a_3835_, v___y_3838_, v___y_3839_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_);
return v___x_3845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___boxed(lean_object* v_f_3846_, lean_object* v_a_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_, lean_object* v___y_3850_, lean_object* v___y_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_, lean_object* v___y_3856_){
_start:
{
lean_object* v_res_3857_; 
v_res_3857_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6(v_f_3846_, v_a_3847_, v___y_3848_, v___y_3849_, v___y_3850_, v___y_3851_, v___y_3852_, v___y_3853_, v___y_3854_, v___y_3855_);
lean_dec(v___y_3855_);
lean_dec_ref(v___y_3854_);
lean_dec(v___y_3853_);
lean_dec_ref(v___y_3852_);
lean_dec(v___y_3851_);
lean_dec_ref(v___y_3850_);
lean_dec(v___y_3849_);
lean_dec_ref(v___y_3848_);
return v_res_3857_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1(lean_object* v_00_u03b2_3858_, lean_object* v_k_3859_, lean_object* v_v_3860_, lean_object* v_t_3861_, lean_object* v_hl_3862_){
_start:
{
lean_object* v___x_3863_; 
v___x_3863_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_k_3859_, v_v_3860_, v_t_3861_);
return v___x_3863_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3(lean_object* v_as_3864_, size_t v_sz_3865_, size_t v_i_3866_, lean_object* v_b_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_, lean_object* v___y_3875_){
_start:
{
lean_object* v___x_3877_; 
v___x_3877_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(v_as_3864_, v_sz_3865_, v_i_3866_, v_b_3867_);
return v___x_3877_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___boxed(lean_object* v_as_3878_, lean_object* v_sz_3879_, lean_object* v_i_3880_, lean_object* v_b_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_, lean_object* v___y_3888_, lean_object* v___y_3889_, lean_object* v___y_3890_){
_start:
{
size_t v_sz_boxed_3891_; size_t v_i_boxed_3892_; lean_object* v_res_3893_; 
v_sz_boxed_3891_ = lean_unbox_usize(v_sz_3879_);
lean_dec(v_sz_3879_);
v_i_boxed_3892_ = lean_unbox_usize(v_i_3880_);
lean_dec(v_i_3880_);
v_res_3893_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3(v_as_3878_, v_sz_boxed_3891_, v_i_boxed_3892_, v_b_3881_, v___y_3882_, v___y_3883_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_, v___y_3888_, v___y_3889_);
lean_dec(v___y_3889_);
lean_dec_ref(v___y_3888_);
lean_dec(v___y_3887_);
lean_dec_ref(v___y_3886_);
lean_dec(v___y_3885_);
lean_dec_ref(v___y_3884_);
lean_dec(v___y_3883_);
lean_dec_ref(v___y_3882_);
lean_dec_ref(v_as_3878_);
return v_res_3893_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7(lean_object* v_00_u03b1_3894_, lean_object* v_msg_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_){
_start:
{
lean_object* v___x_3905_; 
v___x_3905_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(v_msg_3895_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_);
return v___x_3905_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___boxed(lean_object* v_00_u03b1_3906_, lean_object* v_msg_3907_, lean_object* v___y_3908_, lean_object* v___y_3909_, lean_object* v___y_3910_, lean_object* v___y_3911_, lean_object* v___y_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_){
_start:
{
lean_object* v_res_3917_; 
v_res_3917_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7(v_00_u03b1_3906_, v_msg_3907_, v___y_3908_, v___y_3909_, v___y_3910_, v___y_3911_, v___y_3912_, v___y_3913_, v___y_3914_, v___y_3915_);
lean_dec(v___y_3915_);
lean_dec_ref(v___y_3914_);
lean_dec(v___y_3913_);
lean_dec_ref(v___y_3912_);
lean_dec(v___y_3911_);
lean_dec_ref(v___y_3910_);
lean_dec(v___y_3909_);
lean_dec_ref(v___y_3908_);
return v_res_3917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns(lean_object* v_e_3925_, lean_object* v_a_3926_, lean_object* v_a_3927_, lean_object* v_a_3928_, lean_object* v_a_3929_, lean_object* v_a_3930_, lean_object* v_a_3931_){
_start:
{
lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; 
v___x_3933_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__0));
v___x_3934_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__2));
v___x_3935_ = lean_st_mk_ref(v___x_3934_);
v___x_3936_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_e_3925_, v___x_3933_, v___x_3935_, v_a_3926_, v_a_3927_, v_a_3928_, v_a_3929_, v_a_3930_, v_a_3931_);
if (lean_ptr_tag(v___x_3936_) == 0)
{
lean_object* v_a_3937_; lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3955_; 
v_a_3937_ = lean_ctor_get(v___x_3936_, 0);
v_isSharedCheck_3955_ = !lean_is_exclusive(v___x_3936_);
if (v_isSharedCheck_3955_ == 0)
{
v___x_3939_ = v___x_3936_;
v_isShared_3940_ = v_isSharedCheck_3955_;
goto v_resetjp_3938_;
}
else
{
lean_inc(v_a_3937_);
lean_dec(v___x_3936_);
v___x_3939_ = lean_box(0);
v_isShared_3940_ = v_isSharedCheck_3955_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
lean_object* v___x_3941_; lean_object* v_fst_3942_; lean_object* v_snd_3943_; lean_object* v___x_3945_; uint8_t v_isShared_3946_; uint8_t v_isSharedCheck_3954_; 
v___x_3941_ = lean_st_ref_get(v___x_3935_);
lean_dec(v___x_3935_);
v_fst_3942_ = lean_ctor_get(v_a_3937_, 0);
v_snd_3943_ = lean_ctor_get(v_a_3937_, 1);
v_isSharedCheck_3954_ = !lean_is_exclusive(v_a_3937_);
if (v_isSharedCheck_3954_ == 0)
{
v___x_3945_ = v_a_3937_;
v_isShared_3946_ = v_isSharedCheck_3954_;
goto v_resetjp_3944_;
}
else
{
lean_inc(v_snd_3943_);
lean_inc(v_fst_3942_);
lean_dec(v_a_3937_);
v___x_3945_ = lean_box(0);
v_isShared_3946_ = v_isSharedCheck_3954_;
goto v_resetjp_3944_;
}
v_resetjp_3944_:
{
lean_object* v___x_3948_; 
if (v_isShared_3946_ == 0)
{
lean_ctor_set(v___x_3945_, 1, v___x_3941_);
lean_ctor_set(v___x_3945_, 0, v_snd_3943_);
v___x_3948_ = v___x_3945_;
goto v_reusejp_3947_;
}
else
{
lean_object* v_reuseFailAlloc_3953_; 
v_reuseFailAlloc_3953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3953_, 0, v_snd_3943_);
lean_ctor_set(v_reuseFailAlloc_3953_, 1, v___x_3941_);
v___x_3948_ = v_reuseFailAlloc_3953_;
goto v_reusejp_3947_;
}
v_reusejp_3947_:
{
lean_object* v___x_3949_; lean_object* v___x_3951_; 
v___x_3949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3949_, 0, v_fst_3942_);
lean_ctor_set(v___x_3949_, 1, v___x_3948_);
if (v_isShared_3940_ == 0)
{
lean_ctor_set(v___x_3939_, 0, v___x_3949_);
v___x_3951_ = v___x_3939_;
goto v_reusejp_3950_;
}
else
{
lean_object* v_reuseFailAlloc_3952_; 
v_reuseFailAlloc_3952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3952_, 0, v___x_3949_);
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
}
else
{
lean_object* v_a_3956_; lean_object* v___x_3958_; uint8_t v_isShared_3959_; uint8_t v_isSharedCheck_3963_; 
lean_dec(v___x_3935_);
v_a_3956_ = lean_ctor_get(v___x_3936_, 0);
v_isSharedCheck_3963_ = !lean_is_exclusive(v___x_3936_);
if (v_isSharedCheck_3963_ == 0)
{
v___x_3958_ = v___x_3936_;
v_isShared_3959_ = v_isSharedCheck_3963_;
goto v_resetjp_3957_;
}
else
{
lean_inc(v_a_3956_);
lean_dec(v___x_3936_);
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___boxed(lean_object* v_e_3964_, lean_object* v_a_3965_, lean_object* v_a_3966_, lean_object* v_a_3967_, lean_object* v_a_3968_, lean_object* v_a_3969_, lean_object* v_a_3970_, lean_object* v_a_3971_){
_start:
{
lean_object* v_res_3972_; 
v_res_3972_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns(v_e_3964_, v_a_3965_, v_a_3966_, v_a_3967_, v_a_3968_, v_a_3969_, v_a_3970_);
lean_dec(v_a_3970_);
lean_dec_ref(v_a_3969_);
lean_dec(v_a_3968_);
lean_dec_ref(v_a_3967_);
lean_dec(v_a_3966_);
lean_dec_ref(v_a_3965_);
return v_res_3972_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize(lean_object* v_cfg_3981_, lean_object* v_hyp_3982_, lean_object* v_a_3983_, lean_object* v_a_3984_, lean_object* v_a_3985_, lean_object* v_a_3986_, lean_object* v_a_3987_, lean_object* v_a_3988_){
_start:
{
lean_object* v_config_3990_; lean_object* v_maxSteps_3991_; lean_object* v_type_3992_; lean_object* v___x_3993_; lean_object* v_cfg_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; 
v_config_3990_ = lean_ctor_get(v_cfg_3981_, 5);
v_maxSteps_3991_ = lean_ctor_get(v_config_3990_, 1);
v_type_3992_ = lean_ctor_get(v_hyp_3982_, 1);
v___x_3993_ = lean_unsigned_to_nat(2u);
lean_inc(v_maxSteps_3991_);
v_cfg_3994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cfg_3994_, 0, v_maxSteps_3991_);
lean_ctor_set(v_cfg_3994_, 1, v___x_3993_);
v___x_3995_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__1));
lean_inc_ref(v_type_3992_);
v___x_3996_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_3996_, 0, v_type_3992_);
lean_inc_ref(v_cfg_3994_);
v___x_3997_ = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_3996_, v___x_3995_, v_cfg_3994_, v_a_3983_, v_a_3984_, v_a_3985_, v_a_3986_, v_a_3987_, v_a_3988_);
if (lean_ptr_tag(v___x_3997_) == 0)
{
lean_object* v_a_3998_; lean_object* v___x_3999_; 
v_a_3998_ = lean_ctor_get(v___x_3997_, 0);
lean_inc(v_a_3998_);
lean_dec_ref_known(v___x_3997_, 1);
v___x_3999_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_3982_, v_a_3998_, v_a_3984_, v_a_3985_, v_a_3986_, v_a_3987_, v_a_3988_);
if (lean_ptr_tag(v___x_3999_) == 0)
{
lean_object* v_a_4000_; lean_object* v_type_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; 
v_a_4000_ = lean_ctor_get(v___x_3999_, 0);
lean_inc(v_a_4000_);
lean_dec_ref_known(v___x_3999_, 1);
v_type_4001_ = lean_ctor_get(v_a_4000_, 1);
v___x_4002_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__3));
lean_inc_ref(v_type_4001_);
v___x_4003_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_4003_, 0, v_type_4001_);
v___x_4004_ = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_4003_, v___x_4002_, v_cfg_3994_, v_a_3983_, v_a_3984_, v_a_3985_, v_a_3986_, v_a_3987_, v_a_3988_);
if (lean_ptr_tag(v___x_4004_) == 0)
{
lean_object* v_a_4005_; lean_object* v___x_4006_; 
v_a_4005_ = lean_ctor_get(v___x_4004_, 0);
lean_inc(v_a_4005_);
lean_dec_ref_known(v___x_4004_, 1);
v___x_4006_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_a_4000_, v_a_4005_, v_a_3984_, v_a_3985_, v_a_3986_, v_a_3987_, v_a_3988_);
return v___x_4006_;
}
else
{
lean_object* v_a_4007_; lean_object* v___x_4009_; uint8_t v_isShared_4010_; uint8_t v_isSharedCheck_4014_; 
lean_dec(v_a_4000_);
v_a_4007_ = lean_ctor_get(v___x_4004_, 0);
v_isSharedCheck_4014_ = !lean_is_exclusive(v___x_4004_);
if (v_isSharedCheck_4014_ == 0)
{
v___x_4009_ = v___x_4004_;
v_isShared_4010_ = v_isSharedCheck_4014_;
goto v_resetjp_4008_;
}
else
{
lean_inc(v_a_4007_);
lean_dec(v___x_4004_);
v___x_4009_ = lean_box(0);
v_isShared_4010_ = v_isSharedCheck_4014_;
goto v_resetjp_4008_;
}
v_resetjp_4008_:
{
lean_object* v___x_4012_; 
if (v_isShared_4010_ == 0)
{
v___x_4012_ = v___x_4009_;
goto v_reusejp_4011_;
}
else
{
lean_object* v_reuseFailAlloc_4013_; 
v_reuseFailAlloc_4013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4013_, 0, v_a_4007_);
v___x_4012_ = v_reuseFailAlloc_4013_;
goto v_reusejp_4011_;
}
v_reusejp_4011_:
{
return v___x_4012_;
}
}
}
}
else
{
lean_dec_ref_known(v_cfg_3994_, 2);
return v___x_3999_;
}
}
else
{
lean_object* v_a_4015_; lean_object* v___x_4017_; uint8_t v_isShared_4018_; uint8_t v_isSharedCheck_4022_; 
lean_dec_ref_known(v_cfg_3994_, 2);
lean_dec_ref(v_hyp_3982_);
v_a_4015_ = lean_ctor_get(v___x_3997_, 0);
v_isSharedCheck_4022_ = !lean_is_exclusive(v___x_3997_);
if (v_isSharedCheck_4022_ == 0)
{
v___x_4017_ = v___x_3997_;
v_isShared_4018_ = v_isSharedCheck_4022_;
goto v_resetjp_4016_;
}
else
{
lean_inc(v_a_4015_);
lean_dec(v___x_3997_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___boxed(lean_object* v_cfg_4023_, lean_object* v_hyp_4024_, lean_object* v_a_4025_, lean_object* v_a_4026_, lean_object* v_a_4027_, lean_object* v_a_4028_, lean_object* v_a_4029_, lean_object* v_a_4030_, lean_object* v_a_4031_){
_start:
{
lean_object* v_res_4032_; 
v_res_4032_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize(v_cfg_4023_, v_hyp_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_, v_a_4029_, v_a_4030_);
lean_dec(v_a_4030_);
lean_dec_ref(v_a_4029_);
lean_dec(v_a_4028_);
lean_dec_ref(v_a_4027_);
lean_dec(v_a_4026_);
lean_dec_ref(v_a_4025_);
lean_dec_ref(v_cfg_4023_);
return v_res_4032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg(lean_object* v_decls_4033_, lean_object* v_x_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_){
_start:
{
lean_object* v___f_4042_; lean_object* v___x_4043_; 
lean_inc(v___y_4036_);
lean_inc_ref(v___y_4035_);
v___f_4042_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4042_, 0, v_x_4034_);
lean_closure_set(v___f_4042_, 1, v___y_4035_);
lean_closure_set(v___f_4042_, 2, v___y_4036_);
v___x_4043_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_4033_, v___f_4042_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_);
if (lean_ptr_tag(v___x_4043_) == 0)
{
return v___x_4043_;
}
else
{
lean_object* v_a_4044_; lean_object* v___x_4046_; uint8_t v_isShared_4047_; uint8_t v_isSharedCheck_4051_; 
v_a_4044_ = lean_ctor_get(v___x_4043_, 0);
v_isSharedCheck_4051_ = !lean_is_exclusive(v___x_4043_);
if (v_isSharedCheck_4051_ == 0)
{
v___x_4046_ = v___x_4043_;
v_isShared_4047_ = v_isSharedCheck_4051_;
goto v_resetjp_4045_;
}
else
{
lean_inc(v_a_4044_);
lean_dec(v___x_4043_);
v___x_4046_ = lean_box(0);
v_isShared_4047_ = v_isSharedCheck_4051_;
goto v_resetjp_4045_;
}
v_resetjp_4045_:
{
lean_object* v___x_4049_; 
if (v_isShared_4047_ == 0)
{
v___x_4049_ = v___x_4046_;
goto v_reusejp_4048_;
}
else
{
lean_object* v_reuseFailAlloc_4050_; 
v_reuseFailAlloc_4050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4050_, 0, v_a_4044_);
v___x_4049_ = v_reuseFailAlloc_4050_;
goto v_reusejp_4048_;
}
v_reusejp_4048_:
{
return v___x_4049_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg___boxed(lean_object* v_decls_4052_, lean_object* v_x_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_){
_start:
{
lean_object* v_res_4061_; 
v_res_4061_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg(v_decls_4052_, v_x_4053_, v___y_4054_, v___y_4055_, v___y_4056_, v___y_4057_, v___y_4058_, v___y_4059_);
lean_dec(v___y_4059_);
lean_dec_ref(v___y_4058_);
lean_dec(v___y_4057_);
lean_dec_ref(v___y_4056_);
lean_dec(v___y_4055_);
lean_dec_ref(v___y_4054_);
return v_res_4061_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2(lean_object* v_00_u03b1_4062_, lean_object* v_decls_4063_, lean_object* v_x_4064_, lean_object* v___y_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_, lean_object* v___y_4069_, lean_object* v___y_4070_){
_start:
{
lean_object* v___x_4072_; 
v___x_4072_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg(v_decls_4063_, v_x_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_, v___y_4070_);
return v___x_4072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___boxed(lean_object* v_00_u03b1_4073_, lean_object* v_decls_4074_, lean_object* v_x_4075_, lean_object* v___y_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_){
_start:
{
lean_object* v_res_4083_; 
v_res_4083_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2(v_00_u03b1_4073_, v_decls_4074_, v_x_4075_, v___y_4076_, v___y_4077_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_);
lean_dec(v___y_4081_);
lean_dec_ref(v___y_4080_);
lean_dec(v___y_4079_);
lean_dec_ref(v___y_4078_);
lean_dec(v___y_4077_);
lean_dec_ref(v___y_4076_);
return v_res_4083_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4088_; lean_object* v___x_4089_; lean_object* v___x_4090_; 
v___x_4088_ = lean_box(0);
v___x_4089_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0);
v___x_4090_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4090_, 0, v___x_4089_);
lean_ctor_set(v___x_4090_, 1, v___x_4088_);
return v___x_4090_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; 
v___x_4091_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2);
v___x_4092_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__1));
v___x_4093_ = l_Lean_mkConst(v___x_4092_, v___x_4091_);
return v___x_4093_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0(lean_object* v_fst_4094_, lean_object* v_name_4095_, lean_object* v_source_4096_, lean_object* v_a_4097_, lean_object* v_fst_4098_, lean_object* v_value_4099_, lean_object* v_type_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_){
_start:
{
lean_object* v___x_4108_; 
v___x_4108_ = l_Lean_Meta_Sym_shareCommon(v_fst_4094_, v___y_4101_, v___y_4102_, v___y_4103_, v___y_4104_, v___y_4105_, v___y_4106_);
if (lean_ptr_tag(v___x_4108_) == 0)
{
lean_object* v_a_4109_; lean_object* v___x_4111_; uint8_t v_isShared_4112_; uint8_t v_isSharedCheck_4123_; 
v_a_4109_ = lean_ctor_get(v___x_4108_, 0);
v_isSharedCheck_4123_ = !lean_is_exclusive(v___x_4108_);
if (v_isSharedCheck_4123_ == 0)
{
v___x_4111_ = v___x_4108_;
v_isShared_4112_ = v_isSharedCheck_4123_;
goto v_resetjp_4110_;
}
else
{
lean_inc(v_a_4109_);
lean_dec(v___x_4108_);
v___x_4111_ = lean_box(0);
v_isShared_4112_ = v_isSharedCheck_4123_;
goto v_resetjp_4110_;
}
v_resetjp_4110_:
{
lean_object* v___y_4114_; 
if (!lean_is_scalar(v_fst_4098_))
{
lean_object* v_val_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; 
v_val_4120_ = lean_ctor_get(v_fst_4098_, 0);
lean_inc(v_val_4120_);
lean_dec_ref_known(v_fst_4098_, 1);
v___x_4121_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3);
lean_inc(v_a_4109_);
v___x_4122_ = l_Lean_mkApp4(v___x_4121_, v_type_4100_, v_a_4109_, v_val_4120_, v_value_4099_);
v___y_4114_ = v___x_4122_;
goto v___jp_4113_;
}
else
{
lean_dec_ref(v_type_4100_);
v___y_4114_ = v_value_4099_;
goto v___jp_4113_;
}
v___jp_4113_:
{
lean_object* v___x_4115_; lean_object* v___x_4116_; lean_object* v___x_4118_; 
v___x_4115_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4115_, 0, v_name_4095_);
lean_ctor_set(v___x_4115_, 1, v_a_4109_);
lean_ctor_set(v___x_4115_, 2, v___y_4114_);
lean_ctor_set(v___x_4115_, 3, v_source_4096_);
v___x_4116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4116_, 0, v_a_4097_);
lean_ctor_set(v___x_4116_, 1, v___x_4115_);
if (v_isShared_4112_ == 0)
{
lean_ctor_set(v___x_4111_, 0, v___x_4116_);
v___x_4118_ = v___x_4111_;
goto v_reusejp_4117_;
}
else
{
lean_object* v_reuseFailAlloc_4119_; 
v_reuseFailAlloc_4119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4119_, 0, v___x_4116_);
v___x_4118_ = v_reuseFailAlloc_4119_;
goto v_reusejp_4117_;
}
v_reusejp_4117_:
{
return v___x_4118_;
}
}
}
}
else
{
lean_object* v_a_4124_; lean_object* v___x_4126_; uint8_t v_isShared_4127_; uint8_t v_isSharedCheck_4131_; 
lean_dec_ref(v_type_4100_);
lean_dec_ref(v_value_4099_);
lean_dec(v_fst_4098_);
lean_dec(v_a_4097_);
lean_dec(v_source_4096_);
lean_dec(v_name_4095_);
v_a_4124_ = lean_ctor_get(v___x_4108_, 0);
v_isSharedCheck_4131_ = !lean_is_exclusive(v___x_4108_);
if (v_isSharedCheck_4131_ == 0)
{
v___x_4126_ = v___x_4108_;
v_isShared_4127_ = v_isSharedCheck_4131_;
goto v_resetjp_4125_;
}
else
{
lean_inc(v_a_4124_);
lean_dec(v___x_4108_);
v___x_4126_ = lean_box(0);
v_isShared_4127_ = v_isSharedCheck_4131_;
goto v_resetjp_4125_;
}
v_resetjp_4125_:
{
lean_object* v___x_4129_; 
if (v_isShared_4127_ == 0)
{
v___x_4129_ = v___x_4126_;
goto v_reusejp_4128_;
}
else
{
lean_object* v_reuseFailAlloc_4130_; 
v_reuseFailAlloc_4130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4130_, 0, v_a_4124_);
v___x_4129_ = v_reuseFailAlloc_4130_;
goto v_reusejp_4128_;
}
v_reusejp_4128_:
{
return v___x_4129_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___boxed(lean_object* v_fst_4132_, lean_object* v_name_4133_, lean_object* v_source_4134_, lean_object* v_a_4135_, lean_object* v_fst_4136_, lean_object* v_value_4137_, lean_object* v_type_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_){
_start:
{
lean_object* v_res_4146_; 
v_res_4146_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0(v_fst_4132_, v_name_4133_, v_source_4134_, v_a_4135_, v_fst_4136_, v_value_4137_, v_type_4138_, v___y_4139_, v___y_4140_, v___y_4141_, v___y_4142_, v___y_4143_, v___y_4144_);
lean_dec(v___y_4144_);
lean_dec_ref(v___y_4143_);
lean_dec(v___y_4142_);
lean_dec_ref(v___y_4141_);
lean_dec(v___y_4140_);
lean_dec_ref(v___y_4139_);
return v_res_4146_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(lean_object* v_as_4147_, size_t v_sz_4148_, size_t v_i_4149_, lean_object* v_b_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_){
_start:
{
uint8_t v___x_4156_; 
v___x_4156_ = lean_usize_dec_lt(v_i_4149_, v_sz_4148_);
if (v___x_4156_ == 0)
{
lean_object* v___x_4157_; 
v___x_4157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4157_, 0, v_b_4150_);
return v___x_4157_;
}
else
{
lean_object* v_a_4158_; lean_object* v_snd_4159_; lean_object* v_snd_4160_; lean_object* v_fst_4161_; lean_object* v_fst_4162_; lean_object* v_fst_4163_; lean_object* v_snd_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4170_; uint8_t v___x_4171_; uint8_t v___x_4172_; lean_object* v___x_4173_; 
v_a_4158_ = lean_array_uget_borrowed(v_as_4147_, v_i_4149_);
v_snd_4159_ = lean_ctor_get(v_a_4158_, 1);
v_snd_4160_ = lean_ctor_get(v_snd_4159_, 1);
v_fst_4161_ = lean_ctor_get(v_a_4158_, 0);
v_fst_4162_ = lean_ctor_get(v_snd_4159_, 0);
v_fst_4163_ = lean_ctor_get(v_snd_4160_, 0);
v_snd_4164_ = lean_ctor_get(v_snd_4160_, 1);
lean_inc(v_fst_4161_);
v___x_4165_ = l_Lean_LocalDecl_toExpr(v_fst_4161_);
lean_inc(v_fst_4163_);
v___x_4166_ = l_Lean_LocalDecl_toExpr(v_fst_4163_);
v___x_4167_ = lean_unsigned_to_nat(2u);
v___x_4168_ = lean_mk_empty_array_with_capacity(v___x_4167_);
v___x_4169_ = lean_array_push(v___x_4168_, v___x_4165_);
v___x_4170_ = lean_array_push(v___x_4169_, v___x_4166_);
v___x_4171_ = 0;
v___x_4172_ = 1;
v___x_4173_ = l_Lean_Meta_mkLambdaFVars(v___x_4170_, v_b_4150_, v___x_4171_, v___x_4156_, v___x_4171_, v___x_4156_, v___x_4172_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_);
lean_dec_ref(v___x_4170_);
if (lean_ptr_tag(v___x_4173_) == 0)
{
lean_object* v_a_4174_; lean_object* v___x_4175_; size_t v___x_4176_; size_t v___x_4177_; 
v_a_4174_ = lean_ctor_get(v___x_4173_, 0);
lean_inc(v_a_4174_);
lean_dec_ref_known(v___x_4173_, 1);
lean_inc(v_snd_4164_);
lean_inc(v_fst_4162_);
v___x_4175_ = l_Lean_mkAppB(v_a_4174_, v_fst_4162_, v_snd_4164_);
v___x_4176_ = ((size_t)1ULL);
v___x_4177_ = lean_usize_add(v_i_4149_, v___x_4176_);
v_i_4149_ = v___x_4177_;
v_b_4150_ = v___x_4175_;
goto _start;
}
else
{
return v___x_4173_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg___boxed(lean_object* v_as_4179_, lean_object* v_sz_4180_, lean_object* v_i_4181_, lean_object* v_b_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_){
_start:
{
size_t v_sz_boxed_4188_; size_t v_i_boxed_4189_; lean_object* v_res_4190_; 
v_sz_boxed_4188_ = lean_unbox_usize(v_sz_4180_);
lean_dec(v_sz_4180_);
v_i_boxed_4189_ = lean_unbox_usize(v_i_4181_);
lean_dec(v_i_4181_);
v_res_4190_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(v_as_4179_, v_sz_boxed_4188_, v_i_boxed_4189_, v_b_4182_, v___y_4183_, v___y_4184_, v___y_4185_, v___y_4186_);
lean_dec(v___y_4186_);
lean_dec_ref(v___y_4185_);
lean_dec(v___y_4184_);
lean_dec_ref(v___y_4183_);
lean_dec_ref(v_as_4179_);
return v_res_4190_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_4191_, lean_object* v_x_4192_, lean_object* v_x_4193_, lean_object* v_x_4194_){
_start:
{
lean_object* v_ks_4195_; lean_object* v_vs_4196_; lean_object* v___x_4198_; uint8_t v_isShared_4199_; uint8_t v_isSharedCheck_4220_; 
v_ks_4195_ = lean_ctor_get(v_x_4191_, 0);
v_vs_4196_ = lean_ctor_get(v_x_4191_, 1);
v_isSharedCheck_4220_ = !lean_is_exclusive(v_x_4191_);
if (v_isSharedCheck_4220_ == 0)
{
v___x_4198_ = v_x_4191_;
v_isShared_4199_ = v_isSharedCheck_4220_;
goto v_resetjp_4197_;
}
else
{
lean_inc(v_vs_4196_);
lean_inc(v_ks_4195_);
lean_dec(v_x_4191_);
v___x_4198_ = lean_box(0);
v_isShared_4199_ = v_isSharedCheck_4220_;
goto v_resetjp_4197_;
}
v_resetjp_4197_:
{
lean_object* v___x_4200_; uint8_t v___x_4201_; 
v___x_4200_ = lean_array_get_size(v_ks_4195_);
v___x_4201_ = lean_nat_dec_lt(v_x_4192_, v___x_4200_);
if (v___x_4201_ == 0)
{
lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4205_; 
lean_dec(v_x_4192_);
v___x_4202_ = lean_array_push(v_ks_4195_, v_x_4193_);
v___x_4203_ = lean_array_push(v_vs_4196_, v_x_4194_);
if (v_isShared_4199_ == 0)
{
lean_ctor_set(v___x_4198_, 1, v___x_4203_);
lean_ctor_set(v___x_4198_, 0, v___x_4202_);
v___x_4205_ = v___x_4198_;
goto v_reusejp_4204_;
}
else
{
lean_object* v_reuseFailAlloc_4206_; 
v_reuseFailAlloc_4206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4206_, 0, v___x_4202_);
lean_ctor_set(v_reuseFailAlloc_4206_, 1, v___x_4203_);
v___x_4205_ = v_reuseFailAlloc_4206_;
goto v_reusejp_4204_;
}
v_reusejp_4204_:
{
return v___x_4205_;
}
}
else
{
lean_object* v_k_x27_4207_; uint8_t v___x_4208_; 
v_k_x27_4207_ = lean_array_fget_borrowed(v_ks_4195_, v_x_4192_);
v___x_4208_ = l_Lean_instBEqMVarId_beq(v_x_4193_, v_k_x27_4207_);
if (v___x_4208_ == 0)
{
lean_object* v___x_4210_; 
if (v_isShared_4199_ == 0)
{
v___x_4210_ = v___x_4198_;
goto v_reusejp_4209_;
}
else
{
lean_object* v_reuseFailAlloc_4214_; 
v_reuseFailAlloc_4214_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4214_, 0, v_ks_4195_);
lean_ctor_set(v_reuseFailAlloc_4214_, 1, v_vs_4196_);
v___x_4210_ = v_reuseFailAlloc_4214_;
goto v_reusejp_4209_;
}
v_reusejp_4209_:
{
lean_object* v___x_4211_; lean_object* v___x_4212_; 
v___x_4211_ = lean_unsigned_to_nat(1u);
v___x_4212_ = lean_nat_add(v_x_4192_, v___x_4211_);
lean_dec(v_x_4192_);
v_x_4191_ = v___x_4210_;
v_x_4192_ = v___x_4212_;
goto _start;
}
}
else
{
lean_object* v___x_4215_; lean_object* v___x_4216_; lean_object* v___x_4218_; 
v___x_4215_ = lean_array_fset(v_ks_4195_, v_x_4192_, v_x_4193_);
v___x_4216_ = lean_array_fset(v_vs_4196_, v_x_4192_, v_x_4194_);
lean_dec(v_x_4192_);
if (v_isShared_4199_ == 0)
{
lean_ctor_set(v___x_4198_, 1, v___x_4216_);
lean_ctor_set(v___x_4198_, 0, v___x_4215_);
v___x_4218_ = v___x_4198_;
goto v_reusejp_4217_;
}
else
{
lean_object* v_reuseFailAlloc_4219_; 
v_reuseFailAlloc_4219_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4219_, 0, v___x_4215_);
lean_ctor_set(v_reuseFailAlloc_4219_, 1, v___x_4216_);
v___x_4218_ = v_reuseFailAlloc_4219_;
goto v_reusejp_4217_;
}
v_reusejp_4217_:
{
return v___x_4218_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4___redArg(lean_object* v_n_4221_, lean_object* v_k_4222_, lean_object* v_v_4223_){
_start:
{
lean_object* v___x_4224_; lean_object* v___x_4225_; 
v___x_4224_ = lean_unsigned_to_nat(0u);
v___x_4225_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_n_4221_, v___x_4224_, v_k_4222_, v_v_4223_);
return v___x_4225_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_4226_; 
v___x_4226_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_4226_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(lean_object* v_x_4227_, size_t v_x_4228_, size_t v_x_4229_, lean_object* v_x_4230_, lean_object* v_x_4231_){
_start:
{
if (lean_ptr_tag(v_x_4227_) == 0)
{
lean_object* v_es_4232_; size_t v___x_4233_; size_t v___x_4234_; lean_object* v_j_4235_; lean_object* v___x_4236_; uint8_t v___x_4237_; 
v_es_4232_ = lean_ctor_get(v_x_4227_, 0);
v___x_4233_ = ((size_t)31ULL);
v___x_4234_ = lean_usize_land(v_x_4228_, v___x_4233_);
v_j_4235_ = lean_usize_to_nat(v___x_4234_);
v___x_4236_ = lean_array_get_size(v_es_4232_);
v___x_4237_ = lean_nat_dec_lt(v_j_4235_, v___x_4236_);
if (v___x_4237_ == 0)
{
lean_dec(v_j_4235_);
lean_dec(v_x_4231_);
lean_dec(v_x_4230_);
return v_x_4227_;
}
else
{
lean_object* v___x_4239_; uint8_t v_isShared_4240_; uint8_t v_isSharedCheck_4277_; 
lean_inc_ref(v_es_4232_);
v_isSharedCheck_4277_ = !lean_is_exclusive(v_x_4227_);
if (v_isSharedCheck_4277_ == 0)
{
lean_object* v_unused_4278_; 
v_unused_4278_ = lean_ctor_get(v_x_4227_, 0);
lean_dec(v_unused_4278_);
v___x_4239_ = v_x_4227_;
v_isShared_4240_ = v_isSharedCheck_4277_;
goto v_resetjp_4238_;
}
else
{
lean_dec(v_x_4227_);
v___x_4239_ = lean_box(0);
v_isShared_4240_ = v_isSharedCheck_4277_;
goto v_resetjp_4238_;
}
v_resetjp_4238_:
{
lean_object* v_xs_4241_; lean_object* v_v_4242_; lean_object* v___x_4243_; lean_object* v_xs_x27_4244_; lean_object* v___y_4246_; 
v_xs_4241_ = lean_ensure_exclusive_array(v_es_4232_);
v_v_4242_ = lean_array_fget_borrowed(v_xs_4241_, v_j_4235_);
v___x_4243_ = lean_box(0);
v_xs_x27_4244_ = lean_array_fset_exclusive_no_dec(v_xs_4241_, v_j_4235_, v___x_4243_);
switch(lean_obj_tag(v_v_4242_))
{
case 0:
{
lean_object* v_key_4251_; lean_object* v_val_4252_; lean_object* v___x_4254_; uint8_t v_isShared_4255_; uint8_t v_isSharedCheck_4262_; 
v_key_4251_ = lean_ctor_get(v_v_4242_, 0);
v_val_4252_ = lean_ctor_get(v_v_4242_, 1);
v_isSharedCheck_4262_ = !lean_is_exclusive(v_v_4242_);
if (v_isSharedCheck_4262_ == 0)
{
v___x_4254_ = v_v_4242_;
v_isShared_4255_ = v_isSharedCheck_4262_;
goto v_resetjp_4253_;
}
else
{
lean_inc(v_val_4252_);
lean_inc(v_key_4251_);
lean_dec(v_v_4242_);
v___x_4254_ = lean_box(0);
v_isShared_4255_ = v_isSharedCheck_4262_;
goto v_resetjp_4253_;
}
v_resetjp_4253_:
{
uint8_t v___x_4256_; 
v___x_4256_ = l_Lean_instBEqMVarId_beq(v_x_4230_, v_key_4251_);
if (v___x_4256_ == 0)
{
lean_object* v___x_4257_; lean_object* v___x_4258_; 
lean_del_object(v___x_4254_);
v___x_4257_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_4251_, v_val_4252_, v_x_4230_, v_x_4231_);
v___x_4258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4258_, 0, v___x_4257_);
v___y_4246_ = v___x_4258_;
goto v___jp_4245_;
}
else
{
lean_object* v___x_4260_; 
lean_dec(v_val_4252_);
lean_dec(v_key_4251_);
if (v_isShared_4255_ == 0)
{
lean_ctor_set(v___x_4254_, 1, v_x_4231_);
lean_ctor_set(v___x_4254_, 0, v_x_4230_);
v___x_4260_ = v___x_4254_;
goto v_reusejp_4259_;
}
else
{
lean_object* v_reuseFailAlloc_4261_; 
v_reuseFailAlloc_4261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4261_, 0, v_x_4230_);
lean_ctor_set(v_reuseFailAlloc_4261_, 1, v_x_4231_);
v___x_4260_ = v_reuseFailAlloc_4261_;
goto v_reusejp_4259_;
}
v_reusejp_4259_:
{
v___y_4246_ = v___x_4260_;
goto v___jp_4245_;
}
}
}
}
case 1:
{
lean_object* v_node_4263_; lean_object* v___x_4265_; uint8_t v_isShared_4266_; uint8_t v_isSharedCheck_4275_; 
v_node_4263_ = lean_ctor_get(v_v_4242_, 0);
v_isSharedCheck_4275_ = !lean_is_exclusive(v_v_4242_);
if (v_isSharedCheck_4275_ == 0)
{
v___x_4265_ = v_v_4242_;
v_isShared_4266_ = v_isSharedCheck_4275_;
goto v_resetjp_4264_;
}
else
{
lean_inc(v_node_4263_);
lean_dec(v_v_4242_);
v___x_4265_ = lean_box(0);
v_isShared_4266_ = v_isSharedCheck_4275_;
goto v_resetjp_4264_;
}
v_resetjp_4264_:
{
size_t v___x_4267_; size_t v___x_4268_; size_t v___x_4269_; size_t v___x_4270_; lean_object* v___x_4271_; lean_object* v___x_4273_; 
v___x_4267_ = ((size_t)5ULL);
v___x_4268_ = lean_usize_shift_right(v_x_4228_, v___x_4267_);
v___x_4269_ = ((size_t)1ULL);
v___x_4270_ = lean_usize_add(v_x_4229_, v___x_4269_);
v___x_4271_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_node_4263_, v___x_4268_, v___x_4270_, v_x_4230_, v_x_4231_);
if (v_isShared_4266_ == 0)
{
lean_ctor_set(v___x_4265_, 0, v___x_4271_);
v___x_4273_ = v___x_4265_;
goto v_reusejp_4272_;
}
else
{
lean_object* v_reuseFailAlloc_4274_; 
v_reuseFailAlloc_4274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4274_, 0, v___x_4271_);
v___x_4273_ = v_reuseFailAlloc_4274_;
goto v_reusejp_4272_;
}
v_reusejp_4272_:
{
v___y_4246_ = v___x_4273_;
goto v___jp_4245_;
}
}
}
case 2:
{
lean_object* v___x_4276_; 
v___x_4276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4276_, 0, v_x_4230_);
lean_ctor_set(v___x_4276_, 1, v_x_4231_);
v___y_4246_ = v___x_4276_;
goto v___jp_4245_;
}
default: LEAN_UNREACHABLE();
}
v___jp_4245_:
{
lean_object* v___x_4247_; lean_object* v___x_4249_; 
v___x_4247_ = lean_array_fset(v_xs_x27_4244_, v_j_4235_, v___y_4246_);
lean_dec(v_j_4235_);
if (v_isShared_4240_ == 0)
{
lean_ctor_set(v___x_4239_, 0, v___x_4247_);
v___x_4249_ = v___x_4239_;
goto v_reusejp_4248_;
}
else
{
lean_object* v_reuseFailAlloc_4250_; 
v_reuseFailAlloc_4250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4250_, 0, v___x_4247_);
v___x_4249_ = v_reuseFailAlloc_4250_;
goto v_reusejp_4248_;
}
v_reusejp_4248_:
{
return v___x_4249_;
}
}
}
}
}
else
{
lean_object* v_ks_4279_; lean_object* v_vs_4280_; lean_object* v___x_4282_; uint8_t v_isShared_4283_; uint8_t v_isSharedCheck_4298_; 
v_ks_4279_ = lean_ctor_get(v_x_4227_, 0);
v_vs_4280_ = lean_ctor_get(v_x_4227_, 1);
v_isSharedCheck_4298_ = !lean_is_exclusive(v_x_4227_);
if (v_isSharedCheck_4298_ == 0)
{
v___x_4282_ = v_x_4227_;
v_isShared_4283_ = v_isSharedCheck_4298_;
goto v_resetjp_4281_;
}
else
{
lean_inc(v_vs_4280_);
lean_inc(v_ks_4279_);
lean_dec(v_x_4227_);
v___x_4282_ = lean_box(0);
v_isShared_4283_ = v_isSharedCheck_4298_;
goto v_resetjp_4281_;
}
v_resetjp_4281_:
{
lean_object* v___x_4285_; 
if (v_isShared_4283_ == 0)
{
v___x_4285_ = v___x_4282_;
goto v_reusejp_4284_;
}
else
{
lean_object* v_reuseFailAlloc_4297_; 
v_reuseFailAlloc_4297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4297_, 0, v_ks_4279_);
lean_ctor_set(v_reuseFailAlloc_4297_, 1, v_vs_4280_);
v___x_4285_ = v_reuseFailAlloc_4297_;
goto v_reusejp_4284_;
}
v_reusejp_4284_:
{
lean_object* v_newNode_4286_; size_t v___x_4287_; uint8_t v___x_4288_; 
v_newNode_4286_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4___redArg(v___x_4285_, v_x_4230_, v_x_4231_);
v___x_4287_ = ((size_t)7ULL);
v___x_4288_ = lean_usize_dec_le(v___x_4287_, v_x_4229_);
if (v___x_4288_ == 0)
{
lean_object* v___x_4289_; lean_object* v___x_4290_; uint8_t v___x_4291_; 
v___x_4289_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_4286_);
v___x_4290_ = lean_unsigned_to_nat(4u);
v___x_4291_ = lean_nat_dec_lt(v___x_4289_, v___x_4290_);
lean_dec(v___x_4289_);
if (v___x_4291_ == 0)
{
lean_object* v_ks_4292_; lean_object* v_vs_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; 
v_ks_4292_ = lean_ctor_get(v_newNode_4286_, 0);
lean_inc_ref(v_ks_4292_);
v_vs_4293_ = lean_ctor_get(v_newNode_4286_, 1);
lean_inc_ref(v_vs_4293_);
lean_dec_ref(v_newNode_4286_);
v___x_4294_ = lean_unsigned_to_nat(0u);
v___x_4295_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_4296_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(v_x_4229_, v_ks_4292_, v_vs_4293_, v___x_4294_, v___x_4295_);
lean_dec_ref(v_vs_4293_);
lean_dec_ref(v_ks_4292_);
return v___x_4296_;
}
else
{
return v_newNode_4286_;
}
}
else
{
return v_newNode_4286_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(size_t v_depth_4299_, lean_object* v_keys_4300_, lean_object* v_vals_4301_, lean_object* v_i_4302_, lean_object* v_entries_4303_){
_start:
{
lean_object* v___x_4304_; uint8_t v___x_4305_; 
v___x_4304_ = lean_array_get_size(v_keys_4300_);
v___x_4305_ = lean_nat_dec_lt(v_i_4302_, v___x_4304_);
if (v___x_4305_ == 0)
{
lean_dec(v_i_4302_);
return v_entries_4303_;
}
else
{
lean_object* v_k_4306_; lean_object* v_v_4307_; uint64_t v___x_4308_; size_t v_h_4309_; size_t v___x_4310_; lean_object* v___x_4311_; size_t v___x_4312_; size_t v___x_4313_; size_t v___x_4314_; size_t v_h_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; 
v_k_4306_ = lean_array_fget_borrowed(v_keys_4300_, v_i_4302_);
v_v_4307_ = lean_array_fget_borrowed(v_vals_4301_, v_i_4302_);
v___x_4308_ = l_Lean_instHashableMVarId_hash(v_k_4306_);
v_h_4309_ = lean_uint64_to_usize(v___x_4308_);
v___x_4310_ = ((size_t)5ULL);
v___x_4311_ = lean_unsigned_to_nat(1u);
v___x_4312_ = ((size_t)1ULL);
v___x_4313_ = lean_usize_sub(v_depth_4299_, v___x_4312_);
v___x_4314_ = lean_usize_mul(v___x_4310_, v___x_4313_);
v_h_4315_ = lean_usize_shift_right(v_h_4309_, v___x_4314_);
v___x_4316_ = lean_nat_add(v_i_4302_, v___x_4311_);
lean_dec(v_i_4302_);
lean_inc(v_v_4307_);
lean_inc(v_k_4306_);
v___x_4317_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_entries_4303_, v_h_4315_, v_depth_4299_, v_k_4306_, v_v_4307_);
v_i_4302_ = v___x_4316_;
v_entries_4303_ = v___x_4317_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_depth_4319_, lean_object* v_keys_4320_, lean_object* v_vals_4321_, lean_object* v_i_4322_, lean_object* v_entries_4323_){
_start:
{
size_t v_depth_boxed_4324_; lean_object* v_res_4325_; 
v_depth_boxed_4324_ = lean_unbox_usize(v_depth_4319_);
lean_dec(v_depth_4319_);
v_res_4325_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_boxed_4324_, v_keys_4320_, v_vals_4321_, v_i_4322_, v_entries_4323_);
lean_dec_ref(v_vals_4321_);
lean_dec_ref(v_keys_4320_);
return v_res_4325_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_4326_, lean_object* v_x_4327_, lean_object* v_x_4328_, lean_object* v_x_4329_, lean_object* v_x_4330_){
_start:
{
size_t v_x_8635__boxed_4331_; size_t v_x_8636__boxed_4332_; lean_object* v_res_4333_; 
v_x_8635__boxed_4331_ = lean_unbox_usize(v_x_4327_);
lean_dec(v_x_4327_);
v_x_8636__boxed_4332_ = lean_unbox_usize(v_x_4328_);
lean_dec(v_x_4328_);
v_res_4333_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_x_4326_, v_x_8635__boxed_4331_, v_x_8636__boxed_4332_, v_x_4329_, v_x_4330_);
return v_res_4333_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1___redArg(lean_object* v_x_4334_, lean_object* v_x_4335_, lean_object* v_x_4336_){
_start:
{
uint64_t v___x_4337_; size_t v___x_4338_; size_t v___x_4339_; lean_object* v___x_4340_; 
v___x_4337_ = l_Lean_instHashableMVarId_hash(v_x_4335_);
v___x_4338_ = lean_uint64_to_usize(v___x_4337_);
v___x_4339_ = ((size_t)1ULL);
v___x_4340_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_x_4334_, v___x_4338_, v___x_4339_, v_x_4335_, v_x_4336_);
return v___x_4340_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(lean_object* v_mvarId_4341_, lean_object* v_val_4342_, lean_object* v___y_4343_){
_start:
{
lean_object* v___x_4345_; lean_object* v_mctx_4346_; lean_object* v_cache_4347_; lean_object* v_zetaDeltaFVarIds_4348_; lean_object* v_postponed_4349_; lean_object* v_diag_4350_; lean_object* v___x_4352_; uint8_t v_isShared_4353_; uint8_t v_isSharedCheck_4379_; 
v___x_4345_ = lean_st_ref_take(v___y_4343_);
v_mctx_4346_ = lean_ctor_get(v___x_4345_, 0);
v_cache_4347_ = lean_ctor_get(v___x_4345_, 1);
v_zetaDeltaFVarIds_4348_ = lean_ctor_get(v___x_4345_, 2);
v_postponed_4349_ = lean_ctor_get(v___x_4345_, 3);
v_diag_4350_ = lean_ctor_get(v___x_4345_, 4);
v_isSharedCheck_4379_ = !lean_is_exclusive(v___x_4345_);
if (v_isSharedCheck_4379_ == 0)
{
v___x_4352_ = v___x_4345_;
v_isShared_4353_ = v_isSharedCheck_4379_;
goto v_resetjp_4351_;
}
else
{
lean_inc(v_diag_4350_);
lean_inc(v_postponed_4349_);
lean_inc(v_zetaDeltaFVarIds_4348_);
lean_inc(v_cache_4347_);
lean_inc(v_mctx_4346_);
lean_dec(v___x_4345_);
v___x_4352_ = lean_box(0);
v_isShared_4353_ = v_isSharedCheck_4379_;
goto v_resetjp_4351_;
}
v_resetjp_4351_:
{
lean_object* v_depth_4354_; lean_object* v_levelAssignDepth_4355_; lean_object* v_lmvarCounter_4356_; lean_object* v_mvarCounter_4357_; lean_object* v_lDecls_4358_; lean_object* v_decls_4359_; lean_object* v_userNames_4360_; lean_object* v_lAssignment_4361_; lean_object* v_eAssignment_4362_; lean_object* v_dAssignment_4363_; lean_object* v_instanceTypedMVars_4364_; lean_object* v___x_4366_; uint8_t v_isShared_4367_; uint8_t v_isSharedCheck_4378_; 
v_depth_4354_ = lean_ctor_get(v_mctx_4346_, 0);
v_levelAssignDepth_4355_ = lean_ctor_get(v_mctx_4346_, 1);
v_lmvarCounter_4356_ = lean_ctor_get(v_mctx_4346_, 2);
v_mvarCounter_4357_ = lean_ctor_get(v_mctx_4346_, 3);
v_lDecls_4358_ = lean_ctor_get(v_mctx_4346_, 4);
v_decls_4359_ = lean_ctor_get(v_mctx_4346_, 5);
v_userNames_4360_ = lean_ctor_get(v_mctx_4346_, 6);
v_lAssignment_4361_ = lean_ctor_get(v_mctx_4346_, 7);
v_eAssignment_4362_ = lean_ctor_get(v_mctx_4346_, 8);
v_dAssignment_4363_ = lean_ctor_get(v_mctx_4346_, 9);
v_instanceTypedMVars_4364_ = lean_ctor_get(v_mctx_4346_, 10);
v_isSharedCheck_4378_ = !lean_is_exclusive(v_mctx_4346_);
if (v_isSharedCheck_4378_ == 0)
{
v___x_4366_ = v_mctx_4346_;
v_isShared_4367_ = v_isSharedCheck_4378_;
goto v_resetjp_4365_;
}
else
{
lean_inc(v_instanceTypedMVars_4364_);
lean_inc(v_dAssignment_4363_);
lean_inc(v_eAssignment_4362_);
lean_inc(v_lAssignment_4361_);
lean_inc(v_userNames_4360_);
lean_inc(v_decls_4359_);
lean_inc(v_lDecls_4358_);
lean_inc(v_mvarCounter_4357_);
lean_inc(v_lmvarCounter_4356_);
lean_inc(v_levelAssignDepth_4355_);
lean_inc(v_depth_4354_);
lean_dec(v_mctx_4346_);
v___x_4366_ = lean_box(0);
v_isShared_4367_ = v_isSharedCheck_4378_;
goto v_resetjp_4365_;
}
v_resetjp_4365_:
{
lean_object* v___x_4368_; lean_object* v___x_4369_; lean_object* v___x_4371_; 
v___x_4368_ = lean_box(0);
v___x_4369_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1___redArg(v_eAssignment_4362_, v_mvarId_4341_, v_val_4342_);
if (v_isShared_4367_ == 0)
{
lean_ctor_set(v___x_4366_, 8, v___x_4369_);
v___x_4371_ = v___x_4366_;
goto v_reusejp_4370_;
}
else
{
lean_object* v_reuseFailAlloc_4377_; 
v_reuseFailAlloc_4377_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_4377_, 0, v_depth_4354_);
lean_ctor_set(v_reuseFailAlloc_4377_, 1, v_levelAssignDepth_4355_);
lean_ctor_set(v_reuseFailAlloc_4377_, 2, v_lmvarCounter_4356_);
lean_ctor_set(v_reuseFailAlloc_4377_, 3, v_mvarCounter_4357_);
lean_ctor_set(v_reuseFailAlloc_4377_, 4, v_lDecls_4358_);
lean_ctor_set(v_reuseFailAlloc_4377_, 5, v_decls_4359_);
lean_ctor_set(v_reuseFailAlloc_4377_, 6, v_userNames_4360_);
lean_ctor_set(v_reuseFailAlloc_4377_, 7, v_lAssignment_4361_);
lean_ctor_set(v_reuseFailAlloc_4377_, 8, v___x_4369_);
lean_ctor_set(v_reuseFailAlloc_4377_, 9, v_dAssignment_4363_);
lean_ctor_set(v_reuseFailAlloc_4377_, 10, v_instanceTypedMVars_4364_);
v___x_4371_ = v_reuseFailAlloc_4377_;
goto v_reusejp_4370_;
}
v_reusejp_4370_:
{
lean_object* v___x_4373_; 
if (v_isShared_4353_ == 0)
{
lean_ctor_set(v___x_4352_, 0, v___x_4371_);
v___x_4373_ = v___x_4352_;
goto v_reusejp_4372_;
}
else
{
lean_object* v_reuseFailAlloc_4376_; 
v_reuseFailAlloc_4376_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4376_, 0, v___x_4371_);
lean_ctor_set(v_reuseFailAlloc_4376_, 1, v_cache_4347_);
lean_ctor_set(v_reuseFailAlloc_4376_, 2, v_zetaDeltaFVarIds_4348_);
lean_ctor_set(v_reuseFailAlloc_4376_, 3, v_postponed_4349_);
lean_ctor_set(v_reuseFailAlloc_4376_, 4, v_diag_4350_);
v___x_4373_ = v_reuseFailAlloc_4376_;
goto v_reusejp_4372_;
}
v_reusejp_4372_:
{
lean_object* v___x_4374_; lean_object* v___x_4375_; 
v___x_4374_ = lean_st_ref_put(v___y_4343_, v___x_4373_);
v___x_4375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4375_, 0, v___x_4368_);
return v___x_4375_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg___boxed(lean_object* v_mvarId_4380_, lean_object* v_val_4381_, lean_object* v___y_4382_, lean_object* v___y_4383_){
_start:
{
lean_object* v_res_4384_; 
v_res_4384_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(v_mvarId_4380_, v_val_4381_, v___y_4382_);
lean_dec(v___y_4382_);
return v_res_4384_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1(lean_object* v_g_4385_, lean_object* v_snd_4386_, lean_object* v_fst_4387_, lean_object* v_name_4388_, lean_object* v_source_4389_, lean_object* v_fst_4390_, lean_object* v_value_4391_, lean_object* v_type_4392_, lean_object* v___y_4393_, lean_object* v___y_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_){
_start:
{
lean_object* v___x_4400_; 
lean_inc(v_g_4385_);
v___x_4400_ = l_Lean_MVarId_getType(v_g_4385_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_);
if (lean_ptr_tag(v___x_4400_) == 0)
{
lean_object* v_a_4401_; lean_object* v___x_4402_; 
v_a_4401_ = lean_ctor_get(v___x_4400_, 0);
lean_inc(v_a_4401_);
lean_dec_ref_known(v___x_4400_, 1);
lean_inc(v_g_4385_);
v___x_4402_ = l_Lean_MVarId_getTag(v_g_4385_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_);
if (lean_ptr_tag(v___x_4402_) == 0)
{
lean_object* v_a_4403_; lean_object* v___x_4404_; 
v_a_4403_ = lean_ctor_get(v___x_4402_, 0);
lean_inc(v_a_4403_);
lean_dec_ref_known(v___x_4402_, 1);
v___x_4404_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_4401_, v_a_4403_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_);
if (lean_ptr_tag(v___x_4404_) == 0)
{
lean_object* v_a_4405_; lean_object* v___x_4406_; lean_object* v___x_4407_; size_t v_sz_4408_; size_t v___x_4409_; lean_object* v___x_4410_; 
v_a_4405_ = lean_ctor_get(v___x_4404_, 0);
lean_inc_n(v_a_4405_, 2);
lean_dec_ref_known(v___x_4404_, 1);
v___x_4406_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip(v_snd_4386_);
v___x_4407_ = l_Array_reverse___redArg(v___x_4406_);
v_sz_4408_ = lean_array_size(v___x_4407_);
v___x_4409_ = ((size_t)0ULL);
v___x_4410_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(v___x_4407_, v_sz_4408_, v___x_4409_, v_a_4405_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_);
lean_dec_ref(v___x_4407_);
if (lean_ptr_tag(v___x_4410_) == 0)
{
lean_object* v_a_4411_; lean_object* v___x_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; 
v_a_4411_ = lean_ctor_get(v___x_4410_, 0);
lean_inc(v_a_4411_);
lean_dec_ref_known(v___x_4410_, 1);
v___x_4412_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(v_g_4385_, v_a_4411_, v___y_4396_);
lean_dec_ref(v___x_4412_);
v___x_4413_ = l_Lean_Expr_mvarId_x21(v_a_4405_);
lean_dec(v_a_4405_);
v___x_4414_ = l_Lean_Meta_Sym_preprocessMVar(v___x_4413_, v___y_4393_, v___y_4394_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_);
if (lean_ptr_tag(v___x_4414_) == 0)
{
lean_object* v_a_4415_; lean_object* v___f_4416_; lean_object* v___x_4417_; 
v_a_4415_ = lean_ctor_get(v___x_4414_, 0);
lean_inc_n(v_a_4415_, 2);
lean_dec_ref_known(v___x_4414_, 1);
v___f_4416_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___boxed), 14, 7);
lean_closure_set(v___f_4416_, 0, v_fst_4387_);
lean_closure_set(v___f_4416_, 1, v_name_4388_);
lean_closure_set(v___f_4416_, 2, v_source_4389_);
lean_closure_set(v___f_4416_, 3, v_a_4415_);
lean_closure_set(v___f_4416_, 4, v_fst_4390_);
lean_closure_set(v___f_4416_, 5, v_value_4391_);
lean_closure_set(v___f_4416_, 6, v_type_4392_);
v___x_4417_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_a_4415_, v___f_4416_, v___y_4393_, v___y_4394_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_);
return v___x_4417_;
}
else
{
lean_object* v_a_4418_; lean_object* v___x_4420_; uint8_t v_isShared_4421_; uint8_t v_isSharedCheck_4425_; 
lean_dec_ref(v_type_4392_);
lean_dec_ref(v_value_4391_);
lean_dec(v_fst_4390_);
lean_dec(v_source_4389_);
lean_dec(v_name_4388_);
lean_dec_ref(v_fst_4387_);
v_a_4418_ = lean_ctor_get(v___x_4414_, 0);
v_isSharedCheck_4425_ = !lean_is_exclusive(v___x_4414_);
if (v_isSharedCheck_4425_ == 0)
{
v___x_4420_ = v___x_4414_;
v_isShared_4421_ = v_isSharedCheck_4425_;
goto v_resetjp_4419_;
}
else
{
lean_inc(v_a_4418_);
lean_dec(v___x_4414_);
v___x_4420_ = lean_box(0);
v_isShared_4421_ = v_isSharedCheck_4425_;
goto v_resetjp_4419_;
}
v_resetjp_4419_:
{
lean_object* v___x_4423_; 
if (v_isShared_4421_ == 0)
{
v___x_4423_ = v___x_4420_;
goto v_reusejp_4422_;
}
else
{
lean_object* v_reuseFailAlloc_4424_; 
v_reuseFailAlloc_4424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4424_, 0, v_a_4418_);
v___x_4423_ = v_reuseFailAlloc_4424_;
goto v_reusejp_4422_;
}
v_reusejp_4422_:
{
return v___x_4423_;
}
}
}
}
else
{
lean_object* v_a_4426_; lean_object* v___x_4428_; uint8_t v_isShared_4429_; uint8_t v_isSharedCheck_4433_; 
lean_dec(v_a_4405_);
lean_dec_ref(v_type_4392_);
lean_dec_ref(v_value_4391_);
lean_dec(v_fst_4390_);
lean_dec(v_source_4389_);
lean_dec(v_name_4388_);
lean_dec_ref(v_fst_4387_);
lean_dec(v_g_4385_);
v_a_4426_ = lean_ctor_get(v___x_4410_, 0);
v_isSharedCheck_4433_ = !lean_is_exclusive(v___x_4410_);
if (v_isSharedCheck_4433_ == 0)
{
v___x_4428_ = v___x_4410_;
v_isShared_4429_ = v_isSharedCheck_4433_;
goto v_resetjp_4427_;
}
else
{
lean_inc(v_a_4426_);
lean_dec(v___x_4410_);
v___x_4428_ = lean_box(0);
v_isShared_4429_ = v_isSharedCheck_4433_;
goto v_resetjp_4427_;
}
v_resetjp_4427_:
{
lean_object* v___x_4431_; 
if (v_isShared_4429_ == 0)
{
v___x_4431_ = v___x_4428_;
goto v_reusejp_4430_;
}
else
{
lean_object* v_reuseFailAlloc_4432_; 
v_reuseFailAlloc_4432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4432_, 0, v_a_4426_);
v___x_4431_ = v_reuseFailAlloc_4432_;
goto v_reusejp_4430_;
}
v_reusejp_4430_:
{
return v___x_4431_;
}
}
}
}
else
{
lean_object* v_a_4434_; lean_object* v___x_4436_; uint8_t v_isShared_4437_; uint8_t v_isSharedCheck_4441_; 
lean_dec_ref(v_type_4392_);
lean_dec_ref(v_value_4391_);
lean_dec(v_fst_4390_);
lean_dec(v_source_4389_);
lean_dec(v_name_4388_);
lean_dec_ref(v_fst_4387_);
lean_dec(v_g_4385_);
v_a_4434_ = lean_ctor_get(v___x_4404_, 0);
v_isSharedCheck_4441_ = !lean_is_exclusive(v___x_4404_);
if (v_isSharedCheck_4441_ == 0)
{
v___x_4436_ = v___x_4404_;
v_isShared_4437_ = v_isSharedCheck_4441_;
goto v_resetjp_4435_;
}
else
{
lean_inc(v_a_4434_);
lean_dec(v___x_4404_);
v___x_4436_ = lean_box(0);
v_isShared_4437_ = v_isSharedCheck_4441_;
goto v_resetjp_4435_;
}
v_resetjp_4435_:
{
lean_object* v___x_4439_; 
if (v_isShared_4437_ == 0)
{
v___x_4439_ = v___x_4436_;
goto v_reusejp_4438_;
}
else
{
lean_object* v_reuseFailAlloc_4440_; 
v_reuseFailAlloc_4440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4440_, 0, v_a_4434_);
v___x_4439_ = v_reuseFailAlloc_4440_;
goto v_reusejp_4438_;
}
v_reusejp_4438_:
{
return v___x_4439_;
}
}
}
}
else
{
lean_object* v_a_4442_; lean_object* v___x_4444_; uint8_t v_isShared_4445_; uint8_t v_isSharedCheck_4449_; 
lean_dec(v_a_4401_);
lean_dec_ref(v_type_4392_);
lean_dec_ref(v_value_4391_);
lean_dec(v_fst_4390_);
lean_dec(v_source_4389_);
lean_dec(v_name_4388_);
lean_dec_ref(v_fst_4387_);
lean_dec(v_g_4385_);
v_a_4442_ = lean_ctor_get(v___x_4402_, 0);
v_isSharedCheck_4449_ = !lean_is_exclusive(v___x_4402_);
if (v_isSharedCheck_4449_ == 0)
{
v___x_4444_ = v___x_4402_;
v_isShared_4445_ = v_isSharedCheck_4449_;
goto v_resetjp_4443_;
}
else
{
lean_inc(v_a_4442_);
lean_dec(v___x_4402_);
v___x_4444_ = lean_box(0);
v_isShared_4445_ = v_isSharedCheck_4449_;
goto v_resetjp_4443_;
}
v_resetjp_4443_:
{
lean_object* v___x_4447_; 
if (v_isShared_4445_ == 0)
{
v___x_4447_ = v___x_4444_;
goto v_reusejp_4446_;
}
else
{
lean_object* v_reuseFailAlloc_4448_; 
v_reuseFailAlloc_4448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4448_, 0, v_a_4442_);
v___x_4447_ = v_reuseFailAlloc_4448_;
goto v_reusejp_4446_;
}
v_reusejp_4446_:
{
return v___x_4447_;
}
}
}
}
else
{
lean_object* v_a_4450_; lean_object* v___x_4452_; uint8_t v_isShared_4453_; uint8_t v_isSharedCheck_4457_; 
lean_dec_ref(v_type_4392_);
lean_dec_ref(v_value_4391_);
lean_dec(v_fst_4390_);
lean_dec(v_source_4389_);
lean_dec(v_name_4388_);
lean_dec_ref(v_fst_4387_);
lean_dec(v_g_4385_);
v_a_4450_ = lean_ctor_get(v___x_4400_, 0);
v_isSharedCheck_4457_ = !lean_is_exclusive(v___x_4400_);
if (v_isSharedCheck_4457_ == 0)
{
v___x_4452_ = v___x_4400_;
v_isShared_4453_ = v_isSharedCheck_4457_;
goto v_resetjp_4451_;
}
else
{
lean_inc(v_a_4450_);
lean_dec(v___x_4400_);
v___x_4452_ = lean_box(0);
v_isShared_4453_ = v_isSharedCheck_4457_;
goto v_resetjp_4451_;
}
v_resetjp_4451_:
{
lean_object* v___x_4455_; 
if (v_isShared_4453_ == 0)
{
v___x_4455_ = v___x_4452_;
goto v_reusejp_4454_;
}
else
{
lean_object* v_reuseFailAlloc_4456_; 
v_reuseFailAlloc_4456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4456_, 0, v_a_4450_);
v___x_4455_ = v_reuseFailAlloc_4456_;
goto v_reusejp_4454_;
}
v_reusejp_4454_:
{
return v___x_4455_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1___boxed(lean_object* v_g_4458_, lean_object* v_snd_4459_, lean_object* v_fst_4460_, lean_object* v_name_4461_, lean_object* v_source_4462_, lean_object* v_fst_4463_, lean_object* v_value_4464_, lean_object* v_type_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_, lean_object* v___y_4470_, lean_object* v___y_4471_, lean_object* v___y_4472_){
_start:
{
lean_object* v_res_4473_; 
v_res_4473_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1(v_g_4458_, v_snd_4459_, v_fst_4460_, v_name_4461_, v_source_4462_, v_fst_4463_, v_value_4464_, v_type_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_, v___y_4470_, v___y_4471_);
lean_dec(v___y_4471_);
lean_dec_ref(v___y_4470_);
lean_dec(v___y_4469_);
lean_dec_ref(v___y_4468_);
lean_dec(v___y_4467_);
lean_dec_ref(v___y_4466_);
lean_dec_ref(v_snd_4459_);
return v_res_4473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize(lean_object* v_g_4474_, lean_object* v_hyp_4475_, lean_object* v_cfg_4476_, lean_object* v_a_4477_, lean_object* v_a_4478_, lean_object* v_a_4479_, lean_object* v_a_4480_, lean_object* v_a_4481_, lean_object* v_a_4482_){
_start:
{
lean_object* v___x_4484_; 
v___x_4484_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize(v_cfg_4476_, v_hyp_4475_, v_a_4477_, v_a_4478_, v_a_4479_, v_a_4480_, v_a_4481_, v_a_4482_);
if (lean_ptr_tag(v___x_4484_) == 0)
{
lean_object* v_a_4485_; lean_object* v_name_4486_; lean_object* v_type_4487_; lean_object* v_value_4488_; lean_object* v_source_4489_; lean_object* v___x_4490_; 
v_a_4485_ = lean_ctor_get(v___x_4484_, 0);
lean_inc(v_a_4485_);
lean_dec_ref_known(v___x_4484_, 1);
v_name_4486_ = lean_ctor_get(v_a_4485_, 0);
lean_inc(v_name_4486_);
v_type_4487_ = lean_ctor_get(v_a_4485_, 1);
lean_inc_ref_n(v_type_4487_, 2);
v_value_4488_ = lean_ctor_get(v_a_4485_, 2);
lean_inc_ref(v_value_4488_);
v_source_4489_ = lean_ctor_get(v_a_4485_, 3);
lean_inc(v_source_4489_);
lean_dec(v_a_4485_);
v___x_4490_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns(v_type_4487_, v_a_4477_, v_a_4478_, v_a_4479_, v_a_4480_, v_a_4481_, v_a_4482_);
if (lean_ptr_tag(v___x_4490_) == 0)
{
lean_object* v_a_4491_; lean_object* v_snd_4492_; lean_object* v_snd_4493_; lean_object* v_fst_4494_; lean_object* v_fst_4495_; lean_object* v_skFnDecls_4496_; lean_object* v_skHypDecls_4497_; lean_object* v___f_4498_; lean_object* v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; 
v_a_4491_ = lean_ctor_get(v___x_4490_, 0);
lean_inc(v_a_4491_);
lean_dec_ref_known(v___x_4490_, 1);
v_snd_4492_ = lean_ctor_get(v_a_4491_, 1);
lean_inc(v_snd_4492_);
v_snd_4493_ = lean_ctor_get(v_snd_4492_, 1);
lean_inc(v_snd_4493_);
v_fst_4494_ = lean_ctor_get(v_a_4491_, 0);
lean_inc(v_fst_4494_);
lean_dec(v_a_4491_);
v_fst_4495_ = lean_ctor_get(v_snd_4492_, 0);
lean_inc(v_fst_4495_);
lean_dec(v_snd_4492_);
v_skFnDecls_4496_ = lean_ctor_get(v_snd_4493_, 0);
lean_inc_ref(v_skFnDecls_4496_);
v_skHypDecls_4497_ = lean_ctor_get(v_snd_4493_, 2);
lean_inc_ref(v_skHypDecls_4497_);
lean_inc(v_g_4474_);
v___f_4498_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1___boxed), 15, 8);
lean_closure_set(v___f_4498_, 0, v_g_4474_);
lean_closure_set(v___f_4498_, 1, v_snd_4493_);
lean_closure_set(v___f_4498_, 2, v_fst_4494_);
lean_closure_set(v___f_4498_, 3, v_name_4486_);
lean_closure_set(v___f_4498_, 4, v_source_4489_);
lean_closure_set(v___f_4498_, 5, v_fst_4495_);
lean_closure_set(v___f_4498_, 6, v_value_4488_);
lean_closure_set(v___f_4498_, 7, v_type_4487_);
v___x_4499_ = l_Array_append___redArg(v_skFnDecls_4496_, v_skHypDecls_4497_);
lean_dec_ref(v_skHypDecls_4497_);
v___x_4500_ = lean_array_to_list(v___x_4499_);
v___x_4501_ = lean_alloc_closure((void*)(l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___boxed), 10, 3);
lean_closure_set(v___x_4501_, 0, lean_box(0));
lean_closure_set(v___x_4501_, 1, v___x_4500_);
lean_closure_set(v___x_4501_, 2, v___f_4498_);
v___x_4502_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_g_4474_, v___x_4501_, v_a_4477_, v_a_4478_, v_a_4479_, v_a_4480_, v_a_4481_, v_a_4482_);
return v___x_4502_;
}
else
{
lean_object* v_a_4503_; lean_object* v___x_4505_; uint8_t v_isShared_4506_; uint8_t v_isSharedCheck_4510_; 
lean_dec(v_source_4489_);
lean_dec_ref(v_value_4488_);
lean_dec_ref(v_type_4487_);
lean_dec(v_name_4486_);
lean_dec(v_g_4474_);
v_a_4503_ = lean_ctor_get(v___x_4490_, 0);
v_isSharedCheck_4510_ = !lean_is_exclusive(v___x_4490_);
if (v_isSharedCheck_4510_ == 0)
{
v___x_4505_ = v___x_4490_;
v_isShared_4506_ = v_isSharedCheck_4510_;
goto v_resetjp_4504_;
}
else
{
lean_inc(v_a_4503_);
lean_dec(v___x_4490_);
v___x_4505_ = lean_box(0);
v_isShared_4506_ = v_isSharedCheck_4510_;
goto v_resetjp_4504_;
}
v_resetjp_4504_:
{
lean_object* v___x_4508_; 
if (v_isShared_4506_ == 0)
{
v___x_4508_ = v___x_4505_;
goto v_reusejp_4507_;
}
else
{
lean_object* v_reuseFailAlloc_4509_; 
v_reuseFailAlloc_4509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4509_, 0, v_a_4503_);
v___x_4508_ = v_reuseFailAlloc_4509_;
goto v_reusejp_4507_;
}
v_reusejp_4507_:
{
return v___x_4508_;
}
}
}
}
else
{
lean_object* v_a_4511_; lean_object* v___x_4513_; uint8_t v_isShared_4514_; uint8_t v_isSharedCheck_4518_; 
lean_dec(v_g_4474_);
v_a_4511_ = lean_ctor_get(v___x_4484_, 0);
v_isSharedCheck_4518_ = !lean_is_exclusive(v___x_4484_);
if (v_isSharedCheck_4518_ == 0)
{
v___x_4513_ = v___x_4484_;
v_isShared_4514_ = v_isSharedCheck_4518_;
goto v_resetjp_4512_;
}
else
{
lean_inc(v_a_4511_);
lean_dec(v___x_4484_);
v___x_4513_ = lean_box(0);
v_isShared_4514_ = v_isSharedCheck_4518_;
goto v_resetjp_4512_;
}
v_resetjp_4512_:
{
lean_object* v___x_4516_; 
if (v_isShared_4514_ == 0)
{
v___x_4516_ = v___x_4513_;
goto v_reusejp_4515_;
}
else
{
lean_object* v_reuseFailAlloc_4517_; 
v_reuseFailAlloc_4517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4517_, 0, v_a_4511_);
v___x_4516_ = v_reuseFailAlloc_4517_;
goto v_reusejp_4515_;
}
v_reusejp_4515_:
{
return v___x_4516_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___boxed(lean_object* v_g_4519_, lean_object* v_hyp_4520_, lean_object* v_cfg_4521_, lean_object* v_a_4522_, lean_object* v_a_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_, lean_object* v_a_4527_, lean_object* v_a_4528_){
_start:
{
lean_object* v_res_4529_; 
v_res_4529_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize(v_g_4519_, v_hyp_4520_, v_cfg_4521_, v_a_4522_, v_a_4523_, v_a_4524_, v_a_4525_, v_a_4526_, v_a_4527_);
lean_dec(v_a_4527_);
lean_dec_ref(v_a_4526_);
lean_dec(v_a_4525_);
lean_dec_ref(v_a_4524_);
lean_dec(v_a_4523_);
lean_dec_ref(v_a_4522_);
lean_dec_ref(v_cfg_4521_);
return v_res_4529_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0(lean_object* v_as_4530_, size_t v_sz_4531_, size_t v_i_4532_, lean_object* v_b_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_){
_start:
{
lean_object* v___x_4541_; 
v___x_4541_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(v_as_4530_, v_sz_4531_, v_i_4532_, v_b_4533_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_);
return v___x_4541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___boxed(lean_object* v_as_4542_, lean_object* v_sz_4543_, lean_object* v_i_4544_, lean_object* v_b_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_){
_start:
{
size_t v_sz_boxed_4553_; size_t v_i_boxed_4554_; lean_object* v_res_4555_; 
v_sz_boxed_4553_ = lean_unbox_usize(v_sz_4543_);
lean_dec(v_sz_4543_);
v_i_boxed_4554_ = lean_unbox_usize(v_i_4544_);
lean_dec(v_i_4544_);
v_res_4555_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0(v_as_4542_, v_sz_boxed_4553_, v_i_boxed_4554_, v_b_4545_, v___y_4546_, v___y_4547_, v___y_4548_, v___y_4549_, v___y_4550_, v___y_4551_);
lean_dec(v___y_4551_);
lean_dec_ref(v___y_4550_);
lean_dec(v___y_4549_);
lean_dec_ref(v___y_4548_);
lean_dec(v___y_4547_);
lean_dec_ref(v___y_4546_);
lean_dec_ref(v_as_4542_);
return v_res_4555_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1(lean_object* v_mvarId_4556_, lean_object* v_val_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_, lean_object* v___y_4560_, lean_object* v___y_4561_, lean_object* v___y_4562_, lean_object* v___y_4563_){
_start:
{
lean_object* v___x_4565_; 
v___x_4565_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(v_mvarId_4556_, v_val_4557_, v___y_4561_);
return v___x_4565_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___boxed(lean_object* v_mvarId_4566_, lean_object* v_val_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_){
_start:
{
lean_object* v_res_4575_; 
v_res_4575_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1(v_mvarId_4566_, v_val_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_);
lean_dec(v___y_4573_);
lean_dec_ref(v___y_4572_);
lean_dec(v___y_4571_);
lean_dec_ref(v___y_4570_);
lean_dec(v___y_4569_);
lean_dec_ref(v___y_4568_);
return v_res_4575_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1(lean_object* v_00_u03b2_4576_, lean_object* v_x_4577_, lean_object* v_x_4578_, lean_object* v_x_4579_){
_start:
{
lean_object* v___x_4580_; 
v___x_4580_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1___redArg(v_x_4577_, v_x_4578_, v_x_4579_);
return v___x_4580_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_4581_, lean_object* v_x_4582_, size_t v_x_4583_, size_t v_x_4584_, lean_object* v_x_4585_, lean_object* v_x_4586_){
_start:
{
lean_object* v___x_4587_; 
v___x_4587_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_x_4582_, v_x_4583_, v_x_4584_, v_x_4585_, v_x_4586_);
return v___x_4587_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_4588_, lean_object* v_x_4589_, lean_object* v_x_4590_, lean_object* v_x_4591_, lean_object* v_x_4592_, lean_object* v_x_4593_){
_start:
{
size_t v_x_9108__boxed_4594_; size_t v_x_9109__boxed_4595_; lean_object* v_res_4596_; 
v_x_9108__boxed_4594_ = lean_unbox_usize(v_x_4590_);
lean_dec(v_x_4590_);
v_x_9109__boxed_4595_ = lean_unbox_usize(v_x_4591_);
lean_dec(v_x_4591_);
v_res_4596_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3(v_00_u03b2_4588_, v_x_4589_, v_x_9108__boxed_4594_, v_x_9109__boxed_4595_, v_x_4592_, v_x_4593_);
return v_res_4596_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_4597_, lean_object* v_n_4598_, lean_object* v_k_4599_, lean_object* v_v_4600_){
_start:
{
lean_object* v___x_4601_; 
v___x_4601_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4___redArg(v_n_4598_, v_k_4599_, v_v_4600_);
return v___x_4601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_4602_, size_t v_depth_4603_, lean_object* v_keys_4604_, lean_object* v_vals_4605_, lean_object* v_heq_4606_, lean_object* v_i_4607_, lean_object* v_entries_4608_){
_start:
{
lean_object* v___x_4609_; 
v___x_4609_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_4603_, v_keys_4604_, v_vals_4605_, v_i_4607_, v_entries_4608_);
return v___x_4609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b2_4610_, lean_object* v_depth_4611_, lean_object* v_keys_4612_, lean_object* v_vals_4613_, lean_object* v_heq_4614_, lean_object* v_i_4615_, lean_object* v_entries_4616_){
_start:
{
size_t v_depth_boxed_4617_; lean_object* v_res_4618_; 
v_depth_boxed_4617_ = lean_unbox_usize(v_depth_4611_);
lean_dec(v_depth_4611_);
v_res_4618_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5(v_00_u03b2_4610_, v_depth_boxed_4617_, v_keys_4612_, v_vals_4613_, v_heq_4614_, v_i_4615_, v_entries_4616_);
lean_dec_ref(v_vals_4613_);
lean_dec_ref(v_keys_4612_);
return v_res_4618_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_4619_, lean_object* v_x_4620_, lean_object* v_x_4621_, lean_object* v_x_4622_, lean_object* v_x_4623_){
_start:
{
lean_object* v___x_4624_; 
v___x_4624_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_x_4620_, v_x_4621_, v_x_4622_, v_x_4623_);
return v___x_4624_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0(lean_object* v_x_4625_, lean_object* v___y_4626_, lean_object* v___y_4627_, lean_object* v___y_4628_, lean_object* v___y_4629_, lean_object* v___y_4630_, lean_object* v___y_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_, lean_object* v___y_4634_){
_start:
{
lean_object* v___x_4636_; 
lean_inc(v___y_4630_);
lean_inc_ref(v___y_4629_);
lean_inc(v___y_4628_);
lean_inc_ref(v___y_4627_);
lean_inc(v___y_4626_);
v___x_4636_ = lean_apply_10(v_x_4625_, v___y_4626_, v___y_4627_, v___y_4628_, v___y_4629_, v___y_4630_, v___y_4631_, v___y_4632_, v___y_4633_, v___y_4634_, lean_box(0));
return v___x_4636_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0___boxed(lean_object* v_x_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_){
_start:
{
lean_object* v_res_4648_; 
v_res_4648_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0(v_x_4637_, v___y_4638_, v___y_4639_, v___y_4640_, v___y_4641_, v___y_4642_, v___y_4643_, v___y_4644_, v___y_4645_, v___y_4646_);
lean_dec(v___y_4642_);
lean_dec_ref(v___y_4641_);
lean_dec(v___y_4640_);
lean_dec_ref(v___y_4639_);
lean_dec(v___y_4638_);
return v_res_4648_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(lean_object* v_mvarId_4649_, lean_object* v_x_4650_, lean_object* v___y_4651_, lean_object* v___y_4652_, lean_object* v___y_4653_, lean_object* v___y_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_){
_start:
{
lean_object* v___f_4661_; lean_object* v___x_4662_; 
lean_inc(v___y_4655_);
lean_inc_ref(v___y_4654_);
lean_inc(v___y_4653_);
lean_inc_ref(v___y_4652_);
lean_inc(v___y_4651_);
v___f_4661_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_4661_, 0, v_x_4650_);
lean_closure_set(v___f_4661_, 1, v___y_4651_);
lean_closure_set(v___f_4661_, 2, v___y_4652_);
lean_closure_set(v___f_4661_, 3, v___y_4653_);
lean_closure_set(v___f_4661_, 4, v___y_4654_);
lean_closure_set(v___f_4661_, 5, v___y_4655_);
v___x_4662_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_4649_, v___f_4661_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_);
if (lean_ptr_tag(v___x_4662_) == 0)
{
return v___x_4662_;
}
else
{
lean_object* v_a_4663_; lean_object* v___x_4665_; uint8_t v_isShared_4666_; uint8_t v_isSharedCheck_4670_; 
v_a_4663_ = lean_ctor_get(v___x_4662_, 0);
v_isSharedCheck_4670_ = !lean_is_exclusive(v___x_4662_);
if (v_isSharedCheck_4670_ == 0)
{
v___x_4665_ = v___x_4662_;
v_isShared_4666_ = v_isSharedCheck_4670_;
goto v_resetjp_4664_;
}
else
{
lean_inc(v_a_4663_);
lean_dec(v___x_4662_);
v___x_4665_ = lean_box(0);
v_isShared_4666_ = v_isSharedCheck_4670_;
goto v_resetjp_4664_;
}
v_resetjp_4664_:
{
lean_object* v___x_4668_; 
if (v_isShared_4666_ == 0)
{
v___x_4668_ = v___x_4665_;
goto v_reusejp_4667_;
}
else
{
lean_object* v_reuseFailAlloc_4669_; 
v_reuseFailAlloc_4669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4669_, 0, v_a_4663_);
v___x_4668_ = v_reuseFailAlloc_4669_;
goto v_reusejp_4667_;
}
v_reusejp_4667_:
{
return v___x_4668_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___boxed(lean_object* v_mvarId_4671_, lean_object* v_x_4672_, lean_object* v___y_4673_, lean_object* v___y_4674_, lean_object* v___y_4675_, lean_object* v___y_4676_, lean_object* v___y_4677_, lean_object* v___y_4678_, lean_object* v___y_4679_, lean_object* v___y_4680_, lean_object* v___y_4681_, lean_object* v___y_4682_){
_start:
{
lean_object* v_res_4683_; 
v_res_4683_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_mvarId_4671_, v_x_4672_, v___y_4673_, v___y_4674_, v___y_4675_, v___y_4676_, v___y_4677_, v___y_4678_, v___y_4679_, v___y_4680_, v___y_4681_);
lean_dec(v___y_4681_);
lean_dec_ref(v___y_4680_);
lean_dec(v___y_4679_);
lean_dec_ref(v___y_4678_);
lean_dec(v___y_4677_);
lean_dec_ref(v___y_4676_);
lean_dec(v___y_4675_);
lean_dec_ref(v___y_4674_);
lean_dec(v___y_4673_);
return v_res_4683_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0(lean_object* v_00_u03b1_4684_, lean_object* v_mvarId_4685_, lean_object* v_x_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_, lean_object* v___y_4689_, lean_object* v___y_4690_, lean_object* v___y_4691_, lean_object* v___y_4692_, lean_object* v___y_4693_, lean_object* v___y_4694_, lean_object* v___y_4695_){
_start:
{
lean_object* v___x_4697_; 
v___x_4697_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_mvarId_4685_, v_x_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
return v___x_4697_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___boxed(lean_object* v_00_u03b1_4698_, lean_object* v_mvarId_4699_, lean_object* v_x_4700_, lean_object* v___y_4701_, lean_object* v___y_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_, lean_object* v___y_4709_, lean_object* v___y_4710_){
_start:
{
lean_object* v_res_4711_; 
v_res_4711_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0(v_00_u03b1_4698_, v_mvarId_4699_, v_x_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_, v___y_4709_);
lean_dec(v___y_4709_);
lean_dec_ref(v___y_4708_);
lean_dec(v___y_4707_);
lean_dec_ref(v___y_4706_);
lean_dec(v___y_4705_);
lean_dec_ref(v___y_4704_);
lean_dec(v___y_4703_);
lean_dec_ref(v___y_4702_);
lean_dec(v___y_4701_);
return v_res_4711_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(lean_object* v_mvarId_4712_, lean_object* v_x_4713_, lean_object* v___y_4714_, lean_object* v___y_4715_, lean_object* v___y_4716_, lean_object* v___y_4717_){
_start:
{
lean_object* v___x_4719_; 
v___x_4719_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_4712_, v_x_4713_, v___y_4714_, v___y_4715_, v___y_4716_, v___y_4717_);
if (lean_ptr_tag(v___x_4719_) == 0)
{
lean_object* v_a_4720_; lean_object* v___x_4722_; uint8_t v_isShared_4723_; uint8_t v_isSharedCheck_4727_; 
v_a_4720_ = lean_ctor_get(v___x_4719_, 0);
v_isSharedCheck_4727_ = !lean_is_exclusive(v___x_4719_);
if (v_isSharedCheck_4727_ == 0)
{
v___x_4722_ = v___x_4719_;
v_isShared_4723_ = v_isSharedCheck_4727_;
goto v_resetjp_4721_;
}
else
{
lean_inc(v_a_4720_);
lean_dec(v___x_4719_);
v___x_4722_ = lean_box(0);
v_isShared_4723_ = v_isSharedCheck_4727_;
goto v_resetjp_4721_;
}
v_resetjp_4721_:
{
lean_object* v___x_4725_; 
if (v_isShared_4723_ == 0)
{
v___x_4725_ = v___x_4722_;
goto v_reusejp_4724_;
}
else
{
lean_object* v_reuseFailAlloc_4726_; 
v_reuseFailAlloc_4726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4726_, 0, v_a_4720_);
v___x_4725_ = v_reuseFailAlloc_4726_;
goto v_reusejp_4724_;
}
v_reusejp_4724_:
{
return v___x_4725_;
}
}
}
else
{
lean_object* v_a_4728_; lean_object* v___x_4730_; uint8_t v_isShared_4731_; uint8_t v_isSharedCheck_4735_; 
v_a_4728_ = lean_ctor_get(v___x_4719_, 0);
v_isSharedCheck_4735_ = !lean_is_exclusive(v___x_4719_);
if (v_isSharedCheck_4735_ == 0)
{
v___x_4730_ = v___x_4719_;
v_isShared_4731_ = v_isSharedCheck_4735_;
goto v_resetjp_4729_;
}
else
{
lean_inc(v_a_4728_);
lean_dec(v___x_4719_);
v___x_4730_ = lean_box(0);
v_isShared_4731_ = v_isSharedCheck_4735_;
goto v_resetjp_4729_;
}
v_resetjp_4729_:
{
lean_object* v___x_4733_; 
if (v_isShared_4731_ == 0)
{
v___x_4733_ = v___x_4730_;
goto v_reusejp_4732_;
}
else
{
lean_object* v_reuseFailAlloc_4734_; 
v_reuseFailAlloc_4734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4734_, 0, v_a_4728_);
v___x_4733_ = v_reuseFailAlloc_4734_;
goto v_reusejp_4732_;
}
v_reusejp_4732_:
{
return v___x_4733_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg___boxed(lean_object* v_mvarId_4736_, lean_object* v_x_4737_, lean_object* v___y_4738_, lean_object* v___y_4739_, lean_object* v___y_4740_, lean_object* v___y_4741_, lean_object* v___y_4742_){
_start:
{
lean_object* v_res_4743_; 
v_res_4743_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(v_mvarId_4736_, v_x_4737_, v___y_4738_, v___y_4739_, v___y_4740_, v___y_4741_);
lean_dec(v___y_4741_);
lean_dec_ref(v___y_4740_);
lean_dec(v___y_4739_);
lean_dec_ref(v___y_4738_);
return v_res_4743_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2(lean_object* v_00_u03b1_4744_, lean_object* v_mvarId_4745_, lean_object* v_x_4746_, lean_object* v___y_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_){
_start:
{
lean_object* v___x_4752_; 
v___x_4752_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(v_mvarId_4745_, v_x_4746_, v___y_4747_, v___y_4748_, v___y_4749_, v___y_4750_);
return v___x_4752_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___boxed(lean_object* v_00_u03b1_4753_, lean_object* v_mvarId_4754_, lean_object* v_x_4755_, lean_object* v___y_4756_, lean_object* v___y_4757_, lean_object* v___y_4758_, lean_object* v___y_4759_, lean_object* v___y_4760_){
_start:
{
lean_object* v_res_4761_; 
v_res_4761_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2(v_00_u03b1_4753_, v_mvarId_4754_, v_x_4755_, v___y_4756_, v___y_4757_, v___y_4758_, v___y_4759_);
lean_dec(v___y_4759_);
lean_dec_ref(v___y_4758_);
lean_dec(v___y_4757_);
lean_dec_ref(v___y_4756_);
return v_res_4761_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2(lean_object* v_snd_4762_, lean_object* v_a_4763_, lean_object* v_cfg_4764_, lean_object* v___y_4765_, lean_object* v___y_4766_, lean_object* v___y_4767_, lean_object* v___y_4768_, lean_object* v___y_4769_, lean_object* v___y_4770_, lean_object* v___y_4771_, lean_object* v___y_4772_, lean_object* v___y_4773_){
_start:
{
lean_object* v___x_4775_; 
v___x_4775_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize(v_snd_4762_, v_a_4763_, v_cfg_4764_, v___y_4768_, v___y_4769_, v___y_4770_, v___y_4771_, v___y_4772_, v___y_4773_);
return v___x_4775_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2___boxed(lean_object* v_snd_4776_, lean_object* v_a_4777_, lean_object* v_cfg_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_, lean_object* v___y_4787_, lean_object* v___y_4788_){
_start:
{
lean_object* v_res_4789_; 
v_res_4789_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2(v_snd_4776_, v_a_4777_, v_cfg_4778_, v___y_4779_, v___y_4780_, v___y_4781_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_, v___y_4786_, v___y_4787_);
lean_dec(v___y_4787_);
lean_dec_ref(v___y_4786_);
lean_dec(v___y_4785_);
lean_dec_ref(v___y_4784_);
lean_dec(v___y_4783_);
lean_dec_ref(v___y_4782_);
lean_dec(v___y_4781_);
lean_dec_ref(v___y_4780_);
lean_dec(v___y_4779_);
lean_dec_ref(v_cfg_4778_);
return v_res_4789_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0(lean_object* v_e_4790_){
_start:
{
lean_object* v___x_4791_; uint8_t v___x_4792_; 
v___x_4791_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__1));
v___x_4792_ = l_Lean_Expr_isConstOf(v_e_4790_, v___x_4791_);
return v___x_4792_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0___boxed(lean_object* v_e_4793_){
_start:
{
uint8_t v_res_4794_; lean_object* v_r_4795_; 
v_res_4794_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0(v_e_4793_);
lean_dec_ref(v_e_4793_);
v_r_4795_ = lean_box(v_res_4794_);
return v_r_4795_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1(lean_object* v_hyp_4796_, lean_object* v_cfg_4797_, lean_object* v___y_4798_, lean_object* v___y_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_, lean_object* v___y_4804_, lean_object* v___y_4805_, lean_object* v___y_4806_){
_start:
{
lean_object* v___x_4808_; 
v___x_4808_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall(v_hyp_4796_, v_cfg_4797_, v___y_4801_, v___y_4802_, v___y_4803_, v___y_4804_, v___y_4805_, v___y_4806_);
return v___x_4808_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1___boxed(lean_object* v_hyp_4809_, lean_object* v_cfg_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_, lean_object* v___y_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_, lean_object* v___y_4816_, lean_object* v___y_4817_, lean_object* v___y_4818_, lean_object* v___y_4819_, lean_object* v___y_4820_){
_start:
{
lean_object* v_res_4821_; 
v_res_4821_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1(v_hyp_4809_, v_cfg_4810_, v___y_4811_, v___y_4812_, v___y_4813_, v___y_4814_, v___y_4815_, v___y_4816_, v___y_4817_, v___y_4818_, v___y_4819_);
lean_dec(v___y_4819_);
lean_dec_ref(v___y_4818_);
lean_dec(v___y_4817_);
lean_dec_ref(v___y_4816_);
lean_dec(v___y_4815_);
lean_dec_ref(v___y_4814_);
lean_dec(v___y_4813_);
lean_dec_ref(v___y_4812_);
lean_dec(v___y_4811_);
lean_dec_ref(v_cfg_4810_);
return v_res_4821_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1(lean_object* v_cfg_4823_, lean_object* v_as_4824_, size_t v_sz_4825_, size_t v_i_4826_, lean_object* v_b_4827_, lean_object* v___y_4828_, lean_object* v___y_4829_, lean_object* v___y_4830_, lean_object* v___y_4831_, lean_object* v___y_4832_, lean_object* v___y_4833_, lean_object* v___y_4834_, lean_object* v___y_4835_, lean_object* v___y_4836_){
_start:
{
uint8_t v___x_4838_; 
v___x_4838_ = lean_usize_dec_lt(v_i_4826_, v_sz_4825_);
if (v___x_4838_ == 0)
{
lean_object* v___x_4839_; 
lean_dec_ref(v_cfg_4823_);
v___x_4839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4839_, 0, v_b_4827_);
return v___x_4839_;
}
else
{
lean_object* v_fst_4840_; lean_object* v_snd_4841_; lean_object* v___x_4843_; uint8_t v_isShared_4844_; uint8_t v_isSharedCheck_4892_; 
v_fst_4840_ = lean_ctor_get(v_b_4827_, 0);
v_snd_4841_ = lean_ctor_get(v_b_4827_, 1);
v_isSharedCheck_4892_ = !lean_is_exclusive(v_b_4827_);
if (v_isSharedCheck_4892_ == 0)
{
v___x_4843_ = v_b_4827_;
v_isShared_4844_ = v_isSharedCheck_4892_;
goto v_resetjp_4842_;
}
else
{
lean_inc(v_snd_4841_);
lean_inc(v_fst_4840_);
lean_dec(v_b_4827_);
v___x_4843_ = lean_box(0);
v_isShared_4844_ = v_isSharedCheck_4892_;
goto v_resetjp_4842_;
}
v_resetjp_4842_:
{
lean_object* v_g_4846_; lean_object* v_hyp_4847_; lean_object* v___y_4848_; lean_object* v___y_4849_; lean_object* v___y_4850_; lean_object* v___y_4851_; lean_object* v___y_4852_; lean_object* v___y_4853_; lean_object* v___y_4854_; lean_object* v___y_4855_; lean_object* v___y_4856_; lean_object* v_a_4875_; lean_object* v_type_4876_; lean_object* v___f_4877_; lean_object* v___x_4878_; 
v_a_4875_ = lean_array_uget_borrowed(v_as_4824_, v_i_4826_);
v_type_4876_ = lean_ctor_get(v_a_4875_, 1);
v___f_4877_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___closed__0));
v___x_4878_ = lean_find_expr(v___f_4877_, v_type_4876_);
if (!lean_is_scalar(v___x_4878_))
{
lean_object* v___f_4879_; lean_object* v___x_4880_; 
lean_dec_ref_known(v___x_4878_, 1);
lean_inc_ref(v_cfg_4823_);
lean_inc(v_a_4875_);
lean_inc(v_snd_4841_);
v___f_4879_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2___boxed), 13, 3);
lean_closure_set(v___f_4879_, 0, v_snd_4841_);
lean_closure_set(v___f_4879_, 1, v_a_4875_);
lean_closure_set(v___f_4879_, 2, v_cfg_4823_);
v___x_4880_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_snd_4841_, v___f_4879_, v___y_4828_, v___y_4829_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_, v___y_4834_, v___y_4835_, v___y_4836_);
if (lean_ptr_tag(v___x_4880_) == 0)
{
lean_object* v_a_4881_; lean_object* v_fst_4882_; lean_object* v_snd_4883_; 
v_a_4881_ = lean_ctor_get(v___x_4880_, 0);
lean_inc(v_a_4881_);
lean_dec_ref_known(v___x_4880_, 1);
v_fst_4882_ = lean_ctor_get(v_a_4881_, 0);
lean_inc(v_fst_4882_);
v_snd_4883_ = lean_ctor_get(v_a_4881_, 1);
lean_inc(v_snd_4883_);
lean_dec(v_a_4881_);
v_g_4846_ = v_fst_4882_;
v_hyp_4847_ = v_snd_4883_;
v___y_4848_ = v___y_4828_;
v___y_4849_ = v___y_4829_;
v___y_4850_ = v___y_4830_;
v___y_4851_ = v___y_4831_;
v___y_4852_ = v___y_4832_;
v___y_4853_ = v___y_4833_;
v___y_4854_ = v___y_4834_;
v___y_4855_ = v___y_4835_;
v___y_4856_ = v___y_4836_;
goto v___jp_4845_;
}
else
{
lean_object* v_a_4884_; lean_object* v___x_4886_; uint8_t v_isShared_4887_; uint8_t v_isSharedCheck_4891_; 
lean_del_object(v___x_4843_);
lean_dec(v_fst_4840_);
lean_dec_ref(v_cfg_4823_);
v_a_4884_ = lean_ctor_get(v___x_4880_, 0);
v_isSharedCheck_4891_ = !lean_is_exclusive(v___x_4880_);
if (v_isSharedCheck_4891_ == 0)
{
v___x_4886_ = v___x_4880_;
v_isShared_4887_ = v_isSharedCheck_4891_;
goto v_resetjp_4885_;
}
else
{
lean_inc(v_a_4884_);
lean_dec(v___x_4880_);
v___x_4886_ = lean_box(0);
v_isShared_4887_ = v_isSharedCheck_4891_;
goto v_resetjp_4885_;
}
v_resetjp_4885_:
{
lean_object* v___x_4889_; 
if (v_isShared_4887_ == 0)
{
v___x_4889_ = v___x_4886_;
goto v_reusejp_4888_;
}
else
{
lean_object* v_reuseFailAlloc_4890_; 
v_reuseFailAlloc_4890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4890_, 0, v_a_4884_);
v___x_4889_ = v_reuseFailAlloc_4890_;
goto v_reusejp_4888_;
}
v_reusejp_4888_:
{
return v___x_4889_;
}
}
}
}
else
{
lean_inc(v_a_4875_);
v_g_4846_ = v_snd_4841_;
v_hyp_4847_ = v_a_4875_;
v___y_4848_ = v___y_4828_;
v___y_4849_ = v___y_4829_;
v___y_4850_ = v___y_4830_;
v___y_4851_ = v___y_4831_;
v___y_4852_ = v___y_4832_;
v___y_4853_ = v___y_4833_;
v___y_4854_ = v___y_4834_;
v___y_4855_ = v___y_4835_;
v___y_4856_ = v___y_4836_;
goto v___jp_4845_;
}
v___jp_4845_:
{
lean_object* v___f_4857_; lean_object* v___x_4858_; 
lean_inc_ref(v_cfg_4823_);
v___f_4857_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1___boxed), 12, 2);
lean_closure_set(v___f_4857_, 0, v_hyp_4847_);
lean_closure_set(v___f_4857_, 1, v_cfg_4823_);
lean_inc(v_g_4846_);
v___x_4858_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_g_4846_, v___f_4857_, v___y_4848_, v___y_4849_, v___y_4850_, v___y_4851_, v___y_4852_, v___y_4853_, v___y_4854_, v___y_4855_, v___y_4856_);
if (lean_ptr_tag(v___x_4858_) == 0)
{
lean_object* v_a_4859_; lean_object* v___x_4860_; lean_object* v___x_4862_; 
v_a_4859_ = lean_ctor_get(v___x_4858_, 0);
lean_inc(v_a_4859_);
lean_dec_ref_known(v___x_4858_, 1);
v___x_4860_ = lean_array_push(v_fst_4840_, v_a_4859_);
if (v_isShared_4844_ == 0)
{
lean_ctor_set(v___x_4843_, 1, v_g_4846_);
lean_ctor_set(v___x_4843_, 0, v___x_4860_);
v___x_4862_ = v___x_4843_;
goto v_reusejp_4861_;
}
else
{
lean_object* v_reuseFailAlloc_4866_; 
v_reuseFailAlloc_4866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4866_, 0, v___x_4860_);
lean_ctor_set(v_reuseFailAlloc_4866_, 1, v_g_4846_);
v___x_4862_ = v_reuseFailAlloc_4866_;
goto v_reusejp_4861_;
}
v_reusejp_4861_:
{
size_t v___x_4863_; size_t v___x_4864_; 
v___x_4863_ = ((size_t)1ULL);
v___x_4864_ = lean_usize_add(v_i_4826_, v___x_4863_);
v_i_4826_ = v___x_4864_;
v_b_4827_ = v___x_4862_;
goto _start;
}
}
else
{
lean_object* v_a_4867_; lean_object* v___x_4869_; uint8_t v_isShared_4870_; uint8_t v_isSharedCheck_4874_; 
lean_dec(v_g_4846_);
lean_del_object(v___x_4843_);
lean_dec(v_fst_4840_);
lean_dec_ref(v_cfg_4823_);
v_a_4867_ = lean_ctor_get(v___x_4858_, 0);
v_isSharedCheck_4874_ = !lean_is_exclusive(v___x_4858_);
if (v_isSharedCheck_4874_ == 0)
{
v___x_4869_ = v___x_4858_;
v_isShared_4870_ = v_isSharedCheck_4874_;
goto v_resetjp_4868_;
}
else
{
lean_inc(v_a_4867_);
lean_dec(v___x_4858_);
v___x_4869_ = lean_box(0);
v_isShared_4870_ = v_isSharedCheck_4874_;
goto v_resetjp_4868_;
}
v_resetjp_4868_:
{
lean_object* v___x_4872_; 
if (v_isShared_4870_ == 0)
{
v___x_4872_ = v___x_4869_;
goto v_reusejp_4871_;
}
else
{
lean_object* v_reuseFailAlloc_4873_; 
v_reuseFailAlloc_4873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4873_, 0, v_a_4867_);
v___x_4872_ = v_reuseFailAlloc_4873_;
goto v_reusejp_4871_;
}
v_reusejp_4871_:
{
return v___x_4872_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___boxed(lean_object* v_cfg_4893_, lean_object* v_as_4894_, lean_object* v_sz_4895_, lean_object* v_i_4896_, lean_object* v_b_4897_, lean_object* v___y_4898_, lean_object* v___y_4899_, lean_object* v___y_4900_, lean_object* v___y_4901_, lean_object* v___y_4902_, lean_object* v___y_4903_, lean_object* v___y_4904_, lean_object* v___y_4905_, lean_object* v___y_4906_, lean_object* v___y_4907_){
_start:
{
size_t v_sz_boxed_4908_; size_t v_i_boxed_4909_; lean_object* v_res_4910_; 
v_sz_boxed_4908_ = lean_unbox_usize(v_sz_4895_);
lean_dec(v_sz_4895_);
v_i_boxed_4909_ = lean_unbox_usize(v_i_4896_);
lean_dec(v_i_4896_);
v_res_4910_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1(v_cfg_4893_, v_as_4894_, v_sz_boxed_4908_, v_i_boxed_4909_, v_b_4897_, v___y_4898_, v___y_4899_, v___y_4900_, v___y_4901_, v___y_4902_, v___y_4903_, v___y_4904_, v___y_4905_, v___y_4906_);
lean_dec(v___y_4906_);
lean_dec_ref(v___y_4905_);
lean_dec(v___y_4904_);
lean_dec_ref(v___y_4903_);
lean_dec(v___y_4902_);
lean_dec_ref(v___y_4901_);
lean_dec(v___y_4900_);
lean_dec_ref(v___y_4899_);
lean_dec(v___y_4898_);
lean_dec_ref(v_as_4894_);
return v_res_4910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__0(lean_object* v_fst_4911_, lean_object* v_cfg_4912_, lean_object* v_snd_4913_, lean_object* v___y_4914_, lean_object* v___y_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_, lean_object* v___y_4918_, lean_object* v___y_4919_, lean_object* v___y_4920_, lean_object* v___y_4921_, lean_object* v___y_4922_){
_start:
{
lean_object* v___x_4924_; 
v___x_4924_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf(v_fst_4911_, v_cfg_4912_, v___y_4917_, v___y_4918_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_);
if (lean_ptr_tag(v___x_4924_) == 0)
{
lean_object* v_a_4925_; lean_object* v___x_4926_; 
v_a_4925_ = lean_ctor_get(v___x_4924_, 0);
lean_inc(v_a_4925_);
lean_dec_ref_known(v___x_4924_, 1);
v___x_4926_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten(v_a_4925_, v___y_4917_, v___y_4918_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_);
lean_dec(v_a_4925_);
if (lean_ptr_tag(v___x_4926_) == 0)
{
lean_object* v_a_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; lean_object* v___x_4930_; size_t v_sz_4931_; size_t v___x_4932_; lean_object* v___x_4933_; 
v_a_4927_ = lean_ctor_get(v___x_4926_, 0);
lean_inc(v_a_4927_);
lean_dec_ref_known(v___x_4926_, 1);
v___x_4928_ = lean_array_get_size(v_a_4927_);
v___x_4929_ = lean_mk_empty_array_with_capacity(v___x_4928_);
v___x_4930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4930_, 0, v___x_4929_);
lean_ctor_set(v___x_4930_, 1, v_snd_4913_);
v_sz_4931_ = lean_array_size(v_a_4927_);
v___x_4932_ = ((size_t)0ULL);
lean_inc_ref(v_cfg_4912_);
v___x_4933_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1(v_cfg_4912_, v_a_4927_, v_sz_4931_, v___x_4932_, v___x_4930_, v___y_4914_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_);
lean_dec(v_a_4927_);
if (lean_ptr_tag(v___x_4933_) == 0)
{
lean_object* v_a_4934_; lean_object* v_fst_4935_; lean_object* v_snd_4936_; lean_object* v___x_4938_; uint8_t v_isShared_4939_; uint8_t v_isSharedCheck_4961_; 
v_a_4934_ = lean_ctor_get(v___x_4933_, 0);
lean_inc(v_a_4934_);
lean_dec_ref_known(v___x_4933_, 1);
v_fst_4935_ = lean_ctor_get(v_a_4934_, 0);
v_snd_4936_ = lean_ctor_get(v_a_4934_, 1);
v_isSharedCheck_4961_ = !lean_is_exclusive(v_a_4934_);
if (v_isSharedCheck_4961_ == 0)
{
v___x_4938_ = v_a_4934_;
v_isShared_4939_ = v_isSharedCheck_4961_;
goto v_resetjp_4937_;
}
else
{
lean_inc(v_snd_4936_);
lean_inc(v_fst_4935_);
lean_dec(v_a_4934_);
v___x_4938_ = lean_box(0);
v_isShared_4939_ = v_isSharedCheck_4961_;
goto v_resetjp_4937_;
}
v_resetjp_4937_:
{
lean_object* v___x_4941_; 
if (v_isShared_4939_ == 0)
{
lean_ctor_set(v___x_4938_, 1, v_fst_4935_);
lean_ctor_set(v___x_4938_, 0, v_snd_4936_);
v___x_4941_ = v___x_4938_;
goto v_reusejp_4940_;
}
else
{
lean_object* v_reuseFailAlloc_4960_; 
v_reuseFailAlloc_4960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4960_, 0, v_snd_4936_);
lean_ctor_set(v_reuseFailAlloc_4960_, 1, v_fst_4935_);
v___x_4941_ = v_reuseFailAlloc_4960_;
goto v_reusejp_4940_;
}
v_reusejp_4940_:
{
lean_object* v___x_4942_; lean_object* v___x_4943_; 
v___x_4942_ = lean_box(0);
v___x_4943_ = l_Lean_Meta_Tactic_BVDecide_bvDecide(v___x_4941_, v_cfg_4912_, v___y_4914_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_);
if (lean_ptr_tag(v___x_4943_) == 0)
{
lean_object* v___x_4945_; uint8_t v_isShared_4946_; uint8_t v_isSharedCheck_4950_; 
v_isSharedCheck_4950_ = !lean_is_exclusive(v___x_4943_);
if (v_isSharedCheck_4950_ == 0)
{
lean_object* v_unused_4951_; 
v_unused_4951_ = lean_ctor_get(v___x_4943_, 0);
lean_dec(v_unused_4951_);
v___x_4945_ = v___x_4943_;
v_isShared_4946_ = v_isSharedCheck_4950_;
goto v_resetjp_4944_;
}
else
{
lean_dec(v___x_4943_);
v___x_4945_ = lean_box(0);
v_isShared_4946_ = v_isSharedCheck_4950_;
goto v_resetjp_4944_;
}
v_resetjp_4944_:
{
lean_object* v___x_4948_; 
if (v_isShared_4946_ == 0)
{
lean_ctor_set(v___x_4945_, 0, v___x_4942_);
v___x_4948_ = v___x_4945_;
goto v_reusejp_4947_;
}
else
{
lean_object* v_reuseFailAlloc_4949_; 
v_reuseFailAlloc_4949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4949_, 0, v___x_4942_);
v___x_4948_ = v_reuseFailAlloc_4949_;
goto v_reusejp_4947_;
}
v_reusejp_4947_:
{
return v___x_4948_;
}
}
}
else
{
lean_object* v_a_4952_; lean_object* v___x_4954_; uint8_t v_isShared_4955_; uint8_t v_isSharedCheck_4959_; 
v_a_4952_ = lean_ctor_get(v___x_4943_, 0);
v_isSharedCheck_4959_ = !lean_is_exclusive(v___x_4943_);
if (v_isSharedCheck_4959_ == 0)
{
v___x_4954_ = v___x_4943_;
v_isShared_4955_ = v_isSharedCheck_4959_;
goto v_resetjp_4953_;
}
else
{
lean_inc(v_a_4952_);
lean_dec(v___x_4943_);
v___x_4954_ = lean_box(0);
v_isShared_4955_ = v_isSharedCheck_4959_;
goto v_resetjp_4953_;
}
v_resetjp_4953_:
{
lean_object* v___x_4957_; 
if (v_isShared_4955_ == 0)
{
v___x_4957_ = v___x_4954_;
goto v_reusejp_4956_;
}
else
{
lean_object* v_reuseFailAlloc_4958_; 
v_reuseFailAlloc_4958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4958_, 0, v_a_4952_);
v___x_4957_ = v_reuseFailAlloc_4958_;
goto v_reusejp_4956_;
}
v_reusejp_4956_:
{
return v___x_4957_;
}
}
}
}
}
}
else
{
lean_object* v_a_4962_; lean_object* v___x_4964_; uint8_t v_isShared_4965_; uint8_t v_isSharedCheck_4969_; 
lean_dec_ref(v_cfg_4912_);
v_a_4962_ = lean_ctor_get(v___x_4933_, 0);
v_isSharedCheck_4969_ = !lean_is_exclusive(v___x_4933_);
if (v_isSharedCheck_4969_ == 0)
{
v___x_4964_ = v___x_4933_;
v_isShared_4965_ = v_isSharedCheck_4969_;
goto v_resetjp_4963_;
}
else
{
lean_inc(v_a_4962_);
lean_dec(v___x_4933_);
v___x_4964_ = lean_box(0);
v_isShared_4965_ = v_isSharedCheck_4969_;
goto v_resetjp_4963_;
}
v_resetjp_4963_:
{
lean_object* v___x_4967_; 
if (v_isShared_4965_ == 0)
{
v___x_4967_ = v___x_4964_;
goto v_reusejp_4966_;
}
else
{
lean_object* v_reuseFailAlloc_4968_; 
v_reuseFailAlloc_4968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4968_, 0, v_a_4962_);
v___x_4967_ = v_reuseFailAlloc_4968_;
goto v_reusejp_4966_;
}
v_reusejp_4966_:
{
return v___x_4967_;
}
}
}
}
else
{
lean_object* v_a_4970_; lean_object* v___x_4972_; uint8_t v_isShared_4973_; uint8_t v_isSharedCheck_4977_; 
lean_dec(v_snd_4913_);
lean_dec_ref(v_cfg_4912_);
v_a_4970_ = lean_ctor_get(v___x_4926_, 0);
v_isSharedCheck_4977_ = !lean_is_exclusive(v___x_4926_);
if (v_isSharedCheck_4977_ == 0)
{
v___x_4972_ = v___x_4926_;
v_isShared_4973_ = v_isSharedCheck_4977_;
goto v_resetjp_4971_;
}
else
{
lean_inc(v_a_4970_);
lean_dec(v___x_4926_);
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
lean_dec(v_snd_4913_);
lean_dec_ref(v_cfg_4912_);
v_a_4978_ = lean_ctor_get(v___x_4924_, 0);
v_isSharedCheck_4985_ = !lean_is_exclusive(v___x_4924_);
if (v_isSharedCheck_4985_ == 0)
{
v___x_4980_ = v___x_4924_;
v_isShared_4981_ = v_isSharedCheck_4985_;
goto v_resetjp_4979_;
}
else
{
lean_inc(v_a_4978_);
lean_dec(v___x_4924_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__0___boxed(lean_object* v_fst_4986_, lean_object* v_cfg_4987_, lean_object* v_snd_4988_, lean_object* v___y_4989_, lean_object* v___y_4990_, lean_object* v___y_4991_, lean_object* v___y_4992_, lean_object* v___y_4993_, lean_object* v___y_4994_, lean_object* v___y_4995_, lean_object* v___y_4996_, lean_object* v___y_4997_, lean_object* v___y_4998_){
_start:
{
lean_object* v_res_4999_; 
v_res_4999_ = l_Lean_Meta_Tactic_epr___lam__0(v_fst_4986_, v_cfg_4987_, v_snd_4988_, v___y_4989_, v___y_4990_, v___y_4991_, v___y_4992_, v___y_4993_, v___y_4994_, v___y_4995_, v___y_4996_, v___y_4997_);
lean_dec(v___y_4997_);
lean_dec_ref(v___y_4996_);
lean_dec(v___y_4995_);
lean_dec_ref(v___y_4994_);
lean_dec(v___y_4993_);
lean_dec_ref(v___y_4992_);
lean_dec(v___y_4991_);
lean_dec_ref(v___y_4990_);
lean_dec(v___y_4989_);
return v_res_4999_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__1(lean_object* v_g_5000_, lean_object* v_cfg_5001_, lean_object* v___y_5002_, lean_object* v___y_5003_, lean_object* v___y_5004_, lean_object* v___y_5005_, lean_object* v___y_5006_, lean_object* v___y_5007_, lean_object* v___y_5008_, lean_object* v___y_5009_, lean_object* v___y_5010_){
_start:
{
lean_object* v___x_5012_; 
v___x_5012_ = l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps(v_g_5000_, v___y_5005_, v___y_5006_, v___y_5007_, v___y_5008_, v___y_5009_, v___y_5010_);
if (lean_ptr_tag(v___x_5012_) == 0)
{
lean_object* v_a_5013_; lean_object* v_fst_5014_; lean_object* v_snd_5015_; lean_object* v___f_5016_; lean_object* v___x_5017_; 
v_a_5013_ = lean_ctor_get(v___x_5012_, 0);
lean_inc(v_a_5013_);
lean_dec_ref_known(v___x_5012_, 1);
v_fst_5014_ = lean_ctor_get(v_a_5013_, 0);
lean_inc(v_fst_5014_);
v_snd_5015_ = lean_ctor_get(v_a_5013_, 1);
lean_inc_n(v_snd_5015_, 3);
lean_dec(v_a_5013_);
v___f_5016_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_epr___lam__0___boxed), 13, 3);
lean_closure_set(v___f_5016_, 0, v_fst_5014_);
lean_closure_set(v___f_5016_, 1, v_cfg_5001_);
lean_closure_set(v___f_5016_, 2, v_snd_5015_);
v___x_5017_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty(v_snd_5015_, v___y_5005_, v___y_5006_, v___y_5007_, v___y_5008_, v___y_5009_, v___y_5010_);
if (lean_ptr_tag(v___x_5017_) == 0)
{
lean_object* v___x_5018_; 
lean_dec_ref_known(v___x_5017_, 1);
v___x_5018_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_snd_5015_, v___f_5016_, v___y_5002_, v___y_5003_, v___y_5004_, v___y_5005_, v___y_5006_, v___y_5007_, v___y_5008_, v___y_5009_, v___y_5010_);
return v___x_5018_;
}
else
{
lean_dec_ref(v___f_5016_);
lean_dec(v_snd_5015_);
return v___x_5017_;
}
}
else
{
lean_object* v_a_5019_; lean_object* v___x_5021_; uint8_t v_isShared_5022_; uint8_t v_isSharedCheck_5026_; 
lean_dec_ref(v_cfg_5001_);
v_a_5019_ = lean_ctor_get(v___x_5012_, 0);
v_isSharedCheck_5026_ = !lean_is_exclusive(v___x_5012_);
if (v_isSharedCheck_5026_ == 0)
{
v___x_5021_ = v___x_5012_;
v_isShared_5022_ = v_isSharedCheck_5026_;
goto v_resetjp_5020_;
}
else
{
lean_inc(v_a_5019_);
lean_dec(v___x_5012_);
v___x_5021_ = lean_box(0);
v_isShared_5022_ = v_isSharedCheck_5026_;
goto v_resetjp_5020_;
}
v_resetjp_5020_:
{
lean_object* v___x_5024_; 
if (v_isShared_5022_ == 0)
{
v___x_5024_ = v___x_5021_;
goto v_reusejp_5023_;
}
else
{
lean_object* v_reuseFailAlloc_5025_; 
v_reuseFailAlloc_5025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5025_, 0, v_a_5019_);
v___x_5024_ = v_reuseFailAlloc_5025_;
goto v_reusejp_5023_;
}
v_reusejp_5023_:
{
return v___x_5024_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__1___boxed(lean_object* v_g_5027_, lean_object* v_cfg_5028_, lean_object* v___y_5029_, lean_object* v___y_5030_, lean_object* v___y_5031_, lean_object* v___y_5032_, lean_object* v___y_5033_, lean_object* v___y_5034_, lean_object* v___y_5035_, lean_object* v___y_5036_, lean_object* v___y_5037_, lean_object* v___y_5038_){
_start:
{
lean_object* v_res_5039_; 
v_res_5039_ = l_Lean_Meta_Tactic_epr___lam__1(v_g_5027_, v_cfg_5028_, v___y_5029_, v___y_5030_, v___y_5031_, v___y_5032_, v___y_5033_, v___y_5034_, v___y_5035_, v___y_5036_, v___y_5037_);
lean_dec(v___y_5037_);
lean_dec_ref(v___y_5036_);
lean_dec(v___y_5035_);
lean_dec_ref(v___y_5034_);
lean_dec(v___y_5033_);
lean_dec_ref(v___y_5032_);
lean_dec(v___y_5031_);
lean_dec_ref(v___y_5030_);
lean_dec(v___y_5029_);
return v_res_5039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__2(lean_object* v___x_5040_, lean_object* v___f_5041_, lean_object* v___y_5042_, lean_object* v___y_5043_, lean_object* v___y_5044_, lean_object* v___y_5045_){
_start:
{
lean_object* v___x_5047_; 
v___x_5047_ = l_Lean_Meta_Grind_mkDefaultParams(v___x_5040_, v___y_5042_, v___y_5043_, v___y_5044_, v___y_5045_);
if (lean_ptr_tag(v___x_5047_) == 0)
{
lean_object* v_a_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; 
v_a_5048_ = lean_ctor_get(v___x_5047_, 0);
lean_inc(v_a_5048_);
lean_dec_ref_known(v___x_5047_, 1);
v___x_5049_ = lean_box(0);
v___x_5050_ = l_Lean_Meta_Grind_GrindM_run___redArg(v___f_5041_, v_a_5048_, v___x_5049_, v___y_5042_, v___y_5043_, v___y_5044_, v___y_5045_);
return v___x_5050_;
}
else
{
lean_object* v_a_5051_; lean_object* v___x_5053_; uint8_t v_isShared_5054_; uint8_t v_isSharedCheck_5058_; 
lean_dec_ref(v___f_5041_);
v_a_5051_ = lean_ctor_get(v___x_5047_, 0);
v_isSharedCheck_5058_ = !lean_is_exclusive(v___x_5047_);
if (v_isSharedCheck_5058_ == 0)
{
v___x_5053_ = v___x_5047_;
v_isShared_5054_ = v_isSharedCheck_5058_;
goto v_resetjp_5052_;
}
else
{
lean_inc(v_a_5051_);
lean_dec(v___x_5047_);
v___x_5053_ = lean_box(0);
v_isShared_5054_ = v_isSharedCheck_5058_;
goto v_resetjp_5052_;
}
v_resetjp_5052_:
{
lean_object* v___x_5056_; 
if (v_isShared_5054_ == 0)
{
v___x_5056_ = v___x_5053_;
goto v_reusejp_5055_;
}
else
{
lean_object* v_reuseFailAlloc_5057_; 
v_reuseFailAlloc_5057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5057_, 0, v_a_5051_);
v___x_5056_ = v_reuseFailAlloc_5057_;
goto v_reusejp_5055_;
}
v_reusejp_5055_:
{
return v___x_5056_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__2___boxed(lean_object* v___x_5059_, lean_object* v___f_5060_, lean_object* v___y_5061_, lean_object* v___y_5062_, lean_object* v___y_5063_, lean_object* v___y_5064_, lean_object* v___y_5065_){
_start:
{
lean_object* v_res_5066_; 
v_res_5066_ = l_Lean_Meta_Tactic_epr___lam__2(v___x_5059_, v___f_5060_, v___y_5061_, v___y_5062_, v___y_5063_, v___y_5064_);
lean_dec(v___y_5064_);
lean_dec_ref(v___y_5063_);
lean_dec(v___y_5062_);
lean_dec_ref(v___y_5061_);
return v_res_5066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr(lean_object* v_g_5083_, lean_object* v_cfg_5084_, lean_object* v_a_5085_, lean_object* v_a_5086_, lean_object* v_a_5087_, lean_object* v_a_5088_){
_start:
{
lean_object* v___f_5090_; lean_object* v___x_5091_; lean_object* v___f_5092_; lean_object* v___x_5093_; 
lean_inc(v_g_5083_);
v___f_5090_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_epr___lam__1___boxed), 12, 2);
lean_closure_set(v___f_5090_, 0, v_g_5083_);
lean_closure_set(v___f_5090_, 1, v_cfg_5084_);
v___x_5091_ = ((lean_object*)(l_Lean_Meta_Tactic_epr___closed__0));
v___f_5092_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_epr___lam__2___boxed), 7, 2);
lean_closure_set(v___f_5092_, 0, v___x_5091_);
lean_closure_set(v___f_5092_, 1, v___f_5090_);
v___x_5093_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(v_g_5083_, v___f_5092_, v_a_5085_, v_a_5086_, v_a_5087_, v_a_5088_);
return v___x_5093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___boxed(lean_object* v_g_5094_, lean_object* v_cfg_5095_, lean_object* v_a_5096_, lean_object* v_a_5097_, lean_object* v_a_5098_, lean_object* v_a_5099_, lean_object* v_a_5100_){
_start:
{
lean_object* v_res_5101_; 
v_res_5101_ = l_Lean_Meta_Tactic_epr(v_g_5094_, v_cfg_5095_, v_a_5096_, v_a_5097_, v_a_5098_, v_a_5099_);
lean_dec(v_a_5099_);
lean_dec_ref(v_a_5098_);
lean_dec(v_a_5097_);
lean_dec_ref(v_a_5096_);
return v_res_5101_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_NNF(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Prenex(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_TacticContext(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Apply(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Intro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Init_Sym_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Epr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_NNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Prenex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_TacticContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Epr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_Syntax(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_NNF(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Prenex(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_TacticContext(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Apply(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Intro(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* initialize_Init_Sym_Lemmas(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Epr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_NNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Prenex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_TacticContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Epr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Epr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Epr(builtin);
}
#ifdef __cplusplus
}
#endif
