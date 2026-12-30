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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_registerInstance___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Expr_collectFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_preprocessMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkDefaultParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_GrindM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sym_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_minscope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_pullExists___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_nnf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_bvDecide(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_nnf___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__1_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed__const__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_pullForall___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__0_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(lean_object*, lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "pi_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 59, 165, 47, 128, 36, 68, 242)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_minscope___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__0_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_pullExists___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__2_value),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_epr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_epr___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_epr___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Tactic_epr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*19 + 40, .m_other = 19, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(9) << 1) | 1)),((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(100000) << 1) | 1)),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(10000) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(16) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1048576) << 1) | 1)),((lean_object*)(((size_t)(10) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 1, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 1, 1, 0, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 1, 1, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Tactic_epr___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_epr___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_epr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(lean_object* v_fvarId_1_, lean_object* v___y_2_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = l_Lean_Expr_fvar___override(v_fvarId_1_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_4_, v___y_2_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg___boxed(lean_object* v_fvarId_7_, lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
lean_object* v_res_10_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_7_, v___y_8_);
v_res_10_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_10_, 0, _res.v0);
}
lean_dec(v___y_8_);
return v_res_10_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1(lean_object* v_fvarId_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_11_, v___y_13_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___boxed(lean_object* v_fvarId_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1(v_fvarId_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(lean_object* v_declName_30_, lean_object* v_us_31_, lean_object* v___y_32_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_Expr_const___override(v_declName_30_, v_us_31_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_34_, v___y_32_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg___boxed(lean_object* v_declName_37_, lean_object* v_us_38_, lean_object* v___y_39_, lean_object* v___y_40_){
_start:
{
lean_object* v_res_41_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v_declName_37_, v_us_38_, v___y_39_);
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
lean_dec(v___y_39_);
return v_res_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2(lean_object* v_declName_42_, lean_object* v_us_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v_declName_42_, v_us_43_, v___y_45_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___boxed(lean_object* v_declName_53_, lean_object* v_us_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_){
_start:
{
lean_object* v_res_62_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2(v_declName_53_, v_us_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_, v___y_60_);
v_res_62_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_62_, 0, _res.v0);
}
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
lean_dec(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec(v___y_56_);
lean_dec_ref(v___y_55_);
return v_res_62_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(lean_object* v_f_63_, lean_object* v_a_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
lean_object* v___y_73_; lean_object* v___x_77_; uint8_t v_debug_78_; 
v___x_77_ = lean_st_ref_get(v___y_66_);
v_debug_78_ = lean_ctor_get_uint8(v___x_77_, sizeof(void*)*13);
lean_dec(v___x_77_);
if (v_debug_78_ == 0)
{
v___y_73_ = v___y_66_;
goto v___jp_72_;
}
else
{
lean_object* v___y_79_; uint8_t v___y_80_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_63_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
v___y_79_ = _res.v0;
v___y_80_ = _res.v1;
}
if (v___y_80_ == 0)
{
lean_object* v___y_81_; uint8_t v___y_82_; 
lean_dec(v___y_79_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
v___y_81_ = _res.v0;
v___y_82_ = _res.v1;
}
if (v___y_82_ == 0)
{
lean_dec(v___y_81_);
v___y_73_ = v___y_66_;
goto v___jp_72_;
}
else
{
uint8_t v_tag_83_; 
lean_dec_ref(v_a_64_);
lean_dec_ref(v_f_63_);
v_tag_83_ = 1;
struct lean_results_1 _res = {v___y_81_, v_tag_83_};
return _res;
}
}
else
{
uint8_t v_tag_84_; 
lean_dec_ref(v_a_64_);
lean_dec_ref(v_f_63_);
v_tag_84_ = 1;
struct lean_results_1 _res = {v___y_79_, v_tag_84_};
return _res;
}
}
v___jp_72_:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_Expr_app___override(v_f_63_, v_a_64_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_74_, v___y_73_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3___boxed(lean_object* v_f_85_, lean_object* v_a_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
lean_object* v_res_94_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_f_85_, v_a_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
v_res_94_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_94_, 0, _res.v0);
}
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
return v_res_94_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0(lean_object* v_x_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
lean_object* v___x_103_; 
lean_inc(v___y_97_);
lean_inc_ref(v___y_96_);
v___x_103_ = lean_apply_7(v_x_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_103_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_103_);
lean_dec_ref(v___x_103_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0___boxed(lean_object* v_x_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
lean_object* v_res_112_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0(v_x_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
return v_res_112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(lean_object* v_mvarId_113_, lean_object* v_x_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
lean_object* v___f_122_; lean_object* v___y_123_; uint8_t v___y_124_; 
lean_inc(v___y_116_);
lean_inc_ref(v___y_115_);
v___f_122_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_122_, 0, v_x_114_);
lean_closure_set(v___f_122_, 1, v___y_115_);
lean_closure_set(v___f_122_, 2, v___y_116_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_113_, v___f_122_, v___y_117_, v___y_118_, v___y_119_, v___y_120_);
v___y_123_ = _res.v0;
v___y_124_ = _res.v1;
}
if (v___y_124_ == 0)
{
struct lean_results_1 _res = {v___y_123_, v___y_124_};
return _res;
}
else
{
uint8_t v_tag_125_; 
v_tag_125_ = 1;
struct lean_results_1 _res = {v___y_123_, v_tag_125_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___boxed(lean_object* v_mvarId_126_, lean_object* v_x_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_){
_start:
{
lean_object* v_res_135_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_mvarId_126_, v_x_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_);
v_res_135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_135_, 0, _res.v0);
}
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
return v_res_135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8(lean_object* v_00_u03b1_136_, lean_object* v_mvarId_137_, lean_object* v_x_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_mvarId_137_, v_x_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___boxed(lean_object* v_00_u03b1_148_, lean_object* v_mvarId_149_, lean_object* v_x_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
lean_object* v_res_158_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8(v_00_u03b1_148_, v_mvarId_149_, v_x_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v_res_158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_158_, 0, _res.v0);
}
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
lean_dec(v___y_152_);
lean_dec_ref(v___y_151_);
return v_res_158_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(lean_object* v_a_159_, lean_object* v_x_160_){
_start:
{
if (!lean_is_scalar(v_x_160_))
{
lean_object* v_key_162_; lean_object* v_tail_163_; uint8_t v___x_164_; 
v_key_162_ = lean_ctor_get(v_x_160_, 0);
v_tail_163_ = lean_ctor_get(v_x_160_, 2);
v___x_164_ = l_Lean_instBEqFVarId_beq(v_key_162_, v_a_159_);
if (v___x_164_ == 0)
{
v_x_160_ = v_tail_163_;
goto _start;
}
else
{
return v___x_164_;
}
}
else
{
uint8_t v___x_161_; 
v___x_161_ = 0;
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg___boxed(lean_object* v_a_166_, lean_object* v_x_167_){
_start:
{
uint8_t v_res_168_; lean_object* v_r_169_; 
v_res_168_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_166_, v_x_167_);
lean_dec(v_x_167_);
lean_dec(v_a_166_);
v_r_169_ = lean_box(v_res_168_);
return v_r_169_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(lean_object* v_m_170_, lean_object* v_a_171_){
_start:
{
lean_object* v_buckets_172_; lean_object* v___x_173_; uint64_t v___x_174_; uint64_t v___x_175_; uint64_t v___x_176_; uint64_t v_fold_177_; uint64_t v___x_178_; uint64_t v___x_179_; uint64_t v___x_180_; size_t v___x_181_; size_t v___x_182_; size_t v___x_183_; size_t v___x_184_; size_t v___x_185_; lean_object* v___x_186_; uint8_t v___x_187_; 
v_buckets_172_ = lean_ctor_get(v_m_170_, 1);
v___x_173_ = lean_array_get_size(v_buckets_172_);
v___x_174_ = l_Lean_instHashableFVarId_hash(v_a_171_);
v___x_175_ = 32ULL;
v___x_176_ = lean_uint64_shift_right(v___x_174_, v___x_175_);
v_fold_177_ = lean_uint64_xor(v___x_174_, v___x_176_);
v___x_178_ = 16ULL;
v___x_179_ = lean_uint64_shift_right(v_fold_177_, v___x_178_);
v___x_180_ = lean_uint64_xor(v_fold_177_, v___x_179_);
v___x_181_ = lean_uint64_to_usize(v___x_180_);
v___x_182_ = lean_usize_of_nat(v___x_173_);
v___x_183_ = ((size_t)1ULL);
v___x_184_ = lean_usize_sub(v___x_182_, v___x_183_);
v___x_185_ = lean_usize_land(v___x_181_, v___x_184_);
v___x_186_ = lean_array_uget_borrowed(v_buckets_172_, v___x_185_);
v___x_187_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_171_, v___x_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg___boxed(lean_object* v_m_188_, lean_object* v_a_189_){
_start:
{
uint8_t v_res_190_; lean_object* v_r_191_; 
v_res_190_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_m_188_, v_a_189_);
lean_dec(v_a_189_);
lean_dec_ref(v_m_188_);
v_r_191_ = lean_box(v_res_190_);
return v_r_191_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(lean_object* v_f_192_, lean_object* v_a_u2081_193_, lean_object* v_a_u2082_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_){
_start:
{
lean_object* v___y_202_; uint8_t v___y_203_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_f_192_, v_a_u2081_193_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_);
v___y_202_ = _res.v0;
v___y_203_ = _res.v1;
}
if (v___y_203_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v___y_202_, v_a_u2082_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_);
}
else
{
lean_dec_ref(v_a_u2082_194_);
struct lean_results_1 _res = {v___y_202_, v___y_203_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4___boxed(lean_object* v_f_206_, lean_object* v_a_u2081_207_, lean_object* v_a_u2082_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_){
_start:
{
lean_object* v_res_216_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v_f_206_, v_a_u2081_207_, v_a_u2082_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
v_res_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_216_, 0, _res.v0);
}
lean_dec(v___y_214_);
lean_dec_ref(v___y_213_);
lean_dec(v___y_212_);
lean_dec_ref(v___y_211_);
lean_dec(v___y_210_);
lean_dec_ref(v___y_209_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(lean_object* v_a_217_, lean_object* v_x_218_){
_start:
{
if (!lean_is_scalar(v_x_218_))
{
lean_object* v_key_219_; lean_object* v_value_220_; lean_object* v_tail_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_230_; 
v_key_219_ = lean_ctor_get(v_x_218_, 0);
v_value_220_ = lean_ctor_get(v_x_218_, 1);
v_tail_221_ = lean_ctor_get(v_x_218_, 2);
v_isSharedCheck_230_ = !lean_is_exclusive(v_x_218_);
if (v_isSharedCheck_230_ == 0)
{
v___x_223_ = v_x_218_;
v_isShared_224_ = v_isSharedCheck_230_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_tail_221_);
lean_inc(v_value_220_);
lean_inc(v_key_219_);
lean_dec(v_x_218_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_230_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
uint8_t v___x_225_; 
v___x_225_ = l_Lean_instBEqFVarId_beq(v_key_219_, v_a_217_);
if (v___x_225_ == 0)
{
lean_object* v___x_226_; lean_object* v___x_228_; 
v___x_226_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(v_a_217_, v_tail_221_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 2, v___x_226_);
v___x_228_ = v___x_223_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v_key_219_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v_value_220_);
lean_ctor_set(v_reuseFailAlloc_229_, 2, v___x_226_);
v___x_228_ = v_reuseFailAlloc_229_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
return v___x_228_;
}
}
else
{
lean_del_object(v___x_223_);
lean_dec(v_value_220_);
lean_dec(v_key_219_);
return v_tail_221_;
}
}
}
else
{
return v_x_218_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg___boxed(lean_object* v_a_231_, lean_object* v_x_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(v_a_231_, v_x_232_);
lean_dec(v_a_231_);
return v_res_233_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(lean_object* v_m_234_, lean_object* v_a_235_){
_start:
{
lean_object* v_size_236_; lean_object* v_buckets_237_; lean_object* v___x_238_; uint64_t v___x_239_; uint64_t v___x_240_; uint64_t v___x_241_; uint64_t v_fold_242_; uint64_t v___x_243_; uint64_t v___x_244_; uint64_t v___x_245_; size_t v___x_246_; size_t v___x_247_; size_t v___x_248_; size_t v___x_249_; size_t v___x_250_; lean_object* v_bkt_251_; uint8_t v___x_252_; 
v_size_236_ = lean_ctor_get(v_m_234_, 0);
v_buckets_237_ = lean_ctor_get(v_m_234_, 1);
v___x_238_ = lean_array_get_size(v_buckets_237_);
v___x_239_ = l_Lean_instHashableFVarId_hash(v_a_235_);
v___x_240_ = 32ULL;
v___x_241_ = lean_uint64_shift_right(v___x_239_, v___x_240_);
v_fold_242_ = lean_uint64_xor(v___x_239_, v___x_241_);
v___x_243_ = 16ULL;
v___x_244_ = lean_uint64_shift_right(v_fold_242_, v___x_243_);
v___x_245_ = lean_uint64_xor(v_fold_242_, v___x_244_);
v___x_246_ = lean_uint64_to_usize(v___x_245_);
v___x_247_ = lean_usize_of_nat(v___x_238_);
v___x_248_ = ((size_t)1ULL);
v___x_249_ = lean_usize_sub(v___x_247_, v___x_248_);
v___x_250_ = lean_usize_land(v___x_246_, v___x_249_);
v_bkt_251_ = lean_array_uget_borrowed(v_buckets_237_, v___x_250_);
v___x_252_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_235_, v_bkt_251_);
if (v___x_252_ == 0)
{
return v_m_234_;
}
else
{
lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_265_; 
lean_inc(v_bkt_251_);
lean_inc_ref(v_buckets_237_);
lean_inc(v_size_236_);
v_isSharedCheck_265_ = !lean_is_exclusive(v_m_234_);
if (v_isSharedCheck_265_ == 0)
{
lean_object* v_unused_266_; lean_object* v_unused_267_; 
v_unused_266_ = lean_ctor_get(v_m_234_, 1);
lean_dec(v_unused_266_);
v_unused_267_ = lean_ctor_get(v_m_234_, 0);
lean_dec(v_unused_267_);
v___x_254_ = v_m_234_;
v_isShared_255_ = v_isSharedCheck_265_;
goto v_resetjp_253_;
}
else
{
lean_dec(v_m_234_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_265_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v___x_256_; lean_object* v_buckets_x27_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_256_ = lean_box(0);
v_buckets_x27_257_ = lean_array_uset(v_buckets_237_, v___x_250_, v___x_256_);
v___x_258_ = lean_unsigned_to_nat(1u);
v___x_259_ = lean_nat_sub(v_size_236_, v___x_258_);
lean_dec(v_size_236_);
v___x_260_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(v_a_235_, v_bkt_251_);
v___x_261_ = lean_array_uset(v_buckets_x27_257_, v___x_250_, v___x_260_);
if (v_isShared_255_ == 0)
{
lean_ctor_set(v___x_254_, 1, v___x_261_);
lean_ctor_set(v___x_254_, 0, v___x_259_);
v___x_263_ = v___x_254_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v___x_259_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v___x_261_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg___boxed(lean_object* v_m_268_, lean_object* v_a_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_m_268_, v_a_269_);
lean_dec(v_a_269_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12___redArg(lean_object* v_x_271_, lean_object* v_x_272_){
_start:
{
if (!lean_is_scalar(v_x_272_))
{
lean_object* v_key_273_; lean_object* v_value_274_; lean_object* v_tail_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_298_; 
v_key_273_ = lean_ctor_get(v_x_272_, 0);
v_value_274_ = lean_ctor_get(v_x_272_, 1);
v_tail_275_ = lean_ctor_get(v_x_272_, 2);
v_isSharedCheck_298_ = !lean_is_exclusive(v_x_272_);
if (v_isSharedCheck_298_ == 0)
{
v___x_277_ = v_x_272_;
v_isShared_278_ = v_isSharedCheck_298_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_tail_275_);
lean_inc(v_value_274_);
lean_inc(v_key_273_);
lean_dec(v_x_272_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_298_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_279_; uint64_t v___x_280_; uint64_t v___x_281_; uint64_t v___x_282_; uint64_t v_fold_283_; uint64_t v___x_284_; uint64_t v___x_285_; uint64_t v___x_286_; size_t v___x_287_; size_t v___x_288_; size_t v___x_289_; size_t v___x_290_; size_t v___x_291_; lean_object* v___x_292_; lean_object* v___x_294_; 
v___x_279_ = lean_array_get_size(v_x_271_);
v___x_280_ = l_Lean_instHashableFVarId_hash(v_key_273_);
v___x_281_ = 32ULL;
v___x_282_ = lean_uint64_shift_right(v___x_280_, v___x_281_);
v_fold_283_ = lean_uint64_xor(v___x_280_, v___x_282_);
v___x_284_ = 16ULL;
v___x_285_ = lean_uint64_shift_right(v_fold_283_, v___x_284_);
v___x_286_ = lean_uint64_xor(v_fold_283_, v___x_285_);
v___x_287_ = lean_uint64_to_usize(v___x_286_);
v___x_288_ = lean_usize_of_nat(v___x_279_);
v___x_289_ = ((size_t)1ULL);
v___x_290_ = lean_usize_sub(v___x_288_, v___x_289_);
v___x_291_ = lean_usize_land(v___x_287_, v___x_290_);
v___x_292_ = lean_array_uget_borrowed(v_x_271_, v___x_291_);
lean_inc(v___x_292_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 2, v___x_292_);
v___x_294_ = v___x_277_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_key_273_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_value_274_);
lean_ctor_set(v_reuseFailAlloc_297_, 2, v___x_292_);
v___x_294_ = v_reuseFailAlloc_297_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
lean_object* v___x_295_; 
v___x_295_ = lean_array_uset(v_x_271_, v___x_291_, v___x_294_);
v_x_271_ = v___x_295_;
v_x_272_ = v_tail_275_;
goto _start;
}
}
}
else
{
return v_x_271_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10___redArg(lean_object* v_i_299_, lean_object* v_source_300_, lean_object* v_target_301_){
_start:
{
lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_302_ = lean_array_get_size(v_source_300_);
v___x_303_ = lean_nat_dec_lt(v_i_299_, v___x_302_);
if (v___x_303_ == 0)
{
lean_dec_ref(v_source_300_);
lean_dec(v_i_299_);
return v_target_301_;
}
else
{
lean_object* v_xs_304_; lean_object* v_es_305_; lean_object* v___x_306_; lean_object* v_source_307_; lean_object* v_target_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v_xs_304_ = lean_ensure_exclusive_array(v_source_300_);
v_es_305_ = lean_array_fget_borrowed(v_xs_304_, v_i_299_);
v___x_306_ = lean_box(0);
v_source_307_ = lean_array_fset_exclusive_no_dec(v_xs_304_, v_i_299_, v___x_306_);
v_target_308_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12___redArg(v_target_301_, v_es_305_);
v___x_309_ = lean_unsigned_to_nat(1u);
v___x_310_ = lean_nat_add(v_i_299_, v___x_309_);
lean_dec(v_i_299_);
v_i_299_ = v___x_310_;
v_source_300_ = v_source_307_;
v_target_301_ = v_target_308_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8___redArg(lean_object* v_data_312_){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v_nbuckets_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_313_ = lean_array_get_size(v_data_312_);
v___x_314_ = lean_unsigned_to_nat(2u);
v_nbuckets_315_ = lean_nat_mul(v___x_313_, v___x_314_);
v___x_316_ = lean_unsigned_to_nat(0u);
v___x_317_ = lean_box(0);
v___x_318_ = lean_mk_array(v_nbuckets_315_, v___x_317_);
v___x_319_ = lean_array_propagate_mark(v_data_312_, v___x_318_);
v___x_320_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10___redArg(v___x_316_, v_data_312_, v___x_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(lean_object* v_m_321_, lean_object* v_a_322_, lean_object* v_b_323_){
_start:
{
lean_object* v_size_324_; lean_object* v_buckets_325_; lean_object* v___x_326_; uint64_t v___x_327_; uint64_t v___x_328_; uint64_t v___x_329_; uint64_t v_fold_330_; uint64_t v___x_331_; uint64_t v___x_332_; uint64_t v___x_333_; size_t v___x_334_; size_t v___x_335_; size_t v___x_336_; size_t v___x_337_; size_t v___x_338_; lean_object* v_bkt_339_; uint8_t v___x_340_; 
v_size_324_ = lean_ctor_get(v_m_321_, 0);
v_buckets_325_ = lean_ctor_get(v_m_321_, 1);
v___x_326_ = lean_array_get_size(v_buckets_325_);
v___x_327_ = l_Lean_instHashableFVarId_hash(v_a_322_);
v___x_328_ = 32ULL;
v___x_329_ = lean_uint64_shift_right(v___x_327_, v___x_328_);
v_fold_330_ = lean_uint64_xor(v___x_327_, v___x_329_);
v___x_331_ = 16ULL;
v___x_332_ = lean_uint64_shift_right(v_fold_330_, v___x_331_);
v___x_333_ = lean_uint64_xor(v_fold_330_, v___x_332_);
v___x_334_ = lean_uint64_to_usize(v___x_333_);
v___x_335_ = lean_usize_of_nat(v___x_326_);
v___x_336_ = ((size_t)1ULL);
v___x_337_ = lean_usize_sub(v___x_335_, v___x_336_);
v___x_338_ = lean_usize_land(v___x_334_, v___x_337_);
v_bkt_339_ = lean_array_uget_borrowed(v_buckets_325_, v___x_338_);
v___x_340_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_322_, v_bkt_339_);
if (v___x_340_ == 0)
{
lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_361_; 
lean_inc_ref(v_buckets_325_);
lean_inc(v_size_324_);
v_isSharedCheck_361_ = !lean_is_exclusive(v_m_321_);
if (v_isSharedCheck_361_ == 0)
{
lean_object* v_unused_362_; lean_object* v_unused_363_; 
v_unused_362_ = lean_ctor_get(v_m_321_, 1);
lean_dec(v_unused_362_);
v_unused_363_ = lean_ctor_get(v_m_321_, 0);
lean_dec(v_unused_363_);
v___x_342_ = v_m_321_;
v_isShared_343_ = v_isSharedCheck_361_;
goto v_resetjp_341_;
}
else
{
lean_dec(v_m_321_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_361_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_344_; lean_object* v_size_x27_345_; lean_object* v___x_346_; lean_object* v_buckets_x27_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_344_ = lean_unsigned_to_nat(1u);
v_size_x27_345_ = lean_nat_add(v_size_324_, v___x_344_);
lean_dec(v_size_324_);
lean_inc(v_bkt_339_);
v___x_346_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_346_, 0, v_a_322_);
lean_ctor_set(v___x_346_, 1, v_b_323_);
lean_ctor_set(v___x_346_, 2, v_bkt_339_);
v_buckets_x27_347_ = lean_array_uset(v_buckets_325_, v___x_338_, v___x_346_);
v___x_348_ = lean_unsigned_to_nat(4u);
v___x_349_ = lean_nat_mul(v_size_x27_345_, v___x_348_);
v___x_350_ = lean_unsigned_to_nat(3u);
v___x_351_ = lean_nat_div(v___x_349_, v___x_350_);
lean_dec(v___x_349_);
v___x_352_ = lean_array_get_size(v_buckets_x27_347_);
v___x_353_ = lean_nat_dec_le(v___x_351_, v___x_352_);
lean_dec(v___x_351_);
if (v___x_353_ == 0)
{
lean_object* v_val_354_; lean_object* v___x_356_; 
v_val_354_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8___redArg(v_buckets_x27_347_);
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 1, v_val_354_);
lean_ctor_set(v___x_342_, 0, v_size_x27_345_);
v___x_356_ = v___x_342_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v_size_x27_345_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v_val_354_);
v___x_356_ = v_reuseFailAlloc_357_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
return v___x_356_;
}
}
else
{
lean_object* v___x_359_; 
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 1, v_buckets_x27_347_);
lean_ctor_set(v___x_342_, 0, v_size_x27_345_);
v___x_359_ = v___x_342_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v_size_x27_345_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v_buckets_x27_347_);
v___x_359_ = v_reuseFailAlloc_360_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
return v___x_359_;
}
}
}
}
else
{
lean_dec(v_b_323_);
lean_dec(v_a_322_);
return v_m_321_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16(lean_object* v_as_371_, size_t v_sz_372_, size_t v_i_373_, lean_object* v_b_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_){
_start:
{
uint8_t v___x_382_; 
v___x_382_ = lean_usize_dec_lt(v_i_373_, v_sz_372_);
if (v___x_382_ == 0)
{
uint8_t v_tag_383_; 
v_tag_383_ = 0;
struct lean_results_1 _res = {v_b_374_, v_tag_383_};
return _res;
}
else
{
lean_object* v_snd_384_; lean_object* v___x_386_; uint8_t v_isShared_387_; uint8_t v_isSharedCheck_465_; 
v_snd_384_ = lean_ctor_get(v_b_374_, 1);
v_isSharedCheck_465_ = !lean_is_exclusive(v_b_374_);
if (v_isSharedCheck_465_ == 0)
{
lean_object* v_unused_466_; 
v_unused_466_ = lean_ctor_get(v_b_374_, 0);
lean_dec(v_unused_466_);
v___x_386_ = v_b_374_;
v_isShared_387_ = v_isSharedCheck_465_;
goto v_resetjp_385_;
}
else
{
lean_inc(v_snd_384_);
lean_dec(v_b_374_);
v___x_386_ = lean_box(0);
v_isShared_387_ = v_isSharedCheck_465_;
goto v_resetjp_385_;
}
v_resetjp_385_:
{
lean_object* v___x_388_; lean_object* v_a_390_; lean_object* v_a_398_; 
v___x_388_ = lean_box(0);
v_a_398_ = lean_array_uget_borrowed(v_as_371_, v_i_373_);
if (!lean_is_scalar(v_a_398_))
{
lean_object* v_val_399_; uint8_t v___x_400_; 
v_val_399_ = lean_ctor_get(v_a_398_, 0);
v___x_400_ = l_Lean_LocalDecl_isImplementationDetail(v_val_399_);
if (v___x_400_ == 0)
{
uint8_t v___x_401_; 
v___x_401_ = l_Lean_LocalDecl_isLet(v_val_399_, v___x_400_);
if (v___x_401_ == 0)
{
lean_object* v___x_402_; lean_object* v___y_403_; uint8_t v___y_404_; 
v___x_402_ = l_Lean_LocalDecl_type(v_val_399_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v___x_402_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_);
v___y_403_ = _res.v0;
v___y_404_ = _res.v1;
}
if (v___y_404_ == 0)
{
lean_object* v___y_406_; lean_object* v___y_407_; lean_object* v___y_408_; lean_object* v___y_409_; lean_object* v___y_410_; lean_object* v___y_411_; 
if (lean_obj_tag(v___y_403_) == 3)
{
lean_object* v_u_444_; 
v_u_444_ = lean_ctor_get(v___y_403_, 0);
if (lean_obj_tag(v_u_444_) == 1)
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___y_448_; uint8_t v___y_449_; 
lean_inc_ref(v_u_444_);
lean_dec_ref_known(v___y_403_, 1);
v___x_445_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_446_ = lean_box(0);
v___x_447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_447_, 0, v_u_444_);
lean_ctor_set(v___x_447_, 1, v___x_446_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_445_, v___x_447_, v___y_376_);
v___y_448_ = _res.v0;
v___y_449_ = _res.v1;
}
if (v___y_449_ == 0)
{
lean_object* v___x_450_; lean_object* v___y_451_; uint8_t v___y_452_; 
lean_inc(v_val_399_);
v___x_450_ = l_Lean_LocalDecl_toExpr(v_val_399_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_450_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
lean_object* v___y_453_; uint8_t v___y_454_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v___y_448_, v___y_451_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_);
v___y_453_ = _res.v0;
v___y_454_ = _res.v1;
}
if (v___y_454_ == 0)
{
lean_object* v___y_455_; uint8_t v___y_456_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___y_453_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_);
v___y_455_ = _res.v0;
v___y_456_ = _res.v1;
}
if (v___y_456_ == 0)
{
if (!lean_is_scalar(v___y_455_))
{
lean_dec_ref_known(v___y_455_, 1);
v_a_390_ = v_snd_384_;
goto v___jp_389_;
}
else
{
lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_457_ = l_Lean_LocalDecl_fvarId(v_val_399_);
v___x_458_ = lean_box(0);
v___x_459_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_384_, v___x_457_, v___x_458_);
v_a_390_ = v___x_459_;
goto v___jp_389_;
}
}
else
{
uint8_t v_tag_460_; 
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_460_ = 1;
struct lean_results_1 _res = {v___y_455_, v_tag_460_};
return _res;
}
}
else
{
uint8_t v_tag_461_; 
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_461_ = 1;
struct lean_results_1 _res = {v___y_453_, v_tag_461_};
return _res;
}
}
else
{
uint8_t v_tag_462_; 
lean_dec(v___y_448_);
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_462_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_462_};
return _res;
}
}
else
{
uint8_t v_tag_463_; 
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_463_ = 1;
struct lean_results_1 _res = {v___y_448_, v_tag_463_};
return _res;
}
}
else
{
v___y_406_ = v___y_375_;
v___y_407_ = v___y_376_;
v___y_408_ = v___y_377_;
v___y_409_ = v___y_378_;
v___y_410_ = v___y_379_;
v___y_411_ = v___y_380_;
goto v___jp_405_;
}
}
else
{
v___y_406_ = v___y_375_;
v___y_407_ = v___y_376_;
v___y_408_ = v___y_377_;
v___y_409_ = v___y_378_;
v___y_410_ = v___y_379_;
v___y_411_ = v___y_380_;
goto v___jp_405_;
}
v___jp_405_:
{
if (lean_obj_tag(v___y_403_) == 1)
{
lean_object* v_fvarId_412_; uint8_t v___x_413_; 
v_fvarId_412_ = lean_ctor_get(v___y_403_, 0);
lean_inc(v_fvarId_412_);
lean_dec_ref_known(v___y_403_, 1);
v___x_413_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_384_, v_fvarId_412_);
if (v___x_413_ == 0)
{
lean_dec(v_fvarId_412_);
v_a_390_ = v_snd_384_;
goto v___jp_389_;
}
else
{
lean_object* v___y_414_; uint8_t v___y_415_; 
lean_inc(v_fvarId_412_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_412_, v___y_407_);
v___y_414_ = _res.v0;
v___y_415_ = _res.v1;
}
if (v___y_415_ == 0)
{
lean_object* v___y_416_; uint8_t v___y_417_; 
lean_inc(v___y_414_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_414_, v___y_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_);
v___y_416_ = _res.v0;
v___y_417_ = _res.v1;
}
if (v___y_417_ == 0)
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___y_421_; uint8_t v___y_422_; 
v___x_418_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_419_ = lean_box(0);
v___x_420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_420_, 0, v___y_416_);
lean_ctor_set(v___x_420_, 1, v___x_419_);
lean_inc_ref(v___x_420_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_418_, v___x_420_, v___y_407_);
v___y_421_ = _res.v0;
v___y_422_ = _res.v1;
}
if (v___y_422_ == 0)
{
lean_object* v___y_423_; uint8_t v___y_424_; 
lean_inc(v___y_414_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v___y_421_, v___y_414_, v___y_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_);
v___y_423_ = _res.v0;
v___y_424_ = _res.v1;
}
if (v___y_424_ == 0)
{
lean_object* v___x_425_; lean_object* v___y_426_; uint8_t v___y_427_; 
v___x_425_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_425_, v___x_420_, v___y_407_);
v___y_426_ = _res.v0;
v___y_427_ = _res.v1;
}
if (v___y_427_ == 0)
{
lean_object* v___x_428_; lean_object* v___y_429_; uint8_t v___y_430_; 
lean_inc(v_val_399_);
v___x_428_ = l_Lean_LocalDecl_toExpr(v_val_399_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_428_, v___y_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_);
v___y_429_ = _res.v0;
v___y_430_ = _res.v1;
}
if (v___y_430_ == 0)
{
lean_object* v___y_431_; uint8_t v___y_432_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v___y_426_, v___y_414_, v___y_429_, v___y_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_);
v___y_431_ = _res.v0;
v___y_432_ = _res.v1;
}
if (v___y_432_ == 0)
{
lean_object* v___y_433_; uint8_t v___y_434_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___y_423_, v___y_431_, v___y_407_);
v___y_433_ = _res.v0;
v___y_434_ = _res.v1;
}
if (v___y_434_ == 0)
{
lean_object* v___x_435_; 
lean_dec(v___y_433_);
v___x_435_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_384_, v_fvarId_412_);
lean_dec(v_fvarId_412_);
v_a_390_ = v___x_435_;
goto v___jp_389_;
}
else
{
uint8_t v_tag_436_; 
lean_dec(v_fvarId_412_);
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_436_ = 1;
struct lean_results_1 _res = {v___y_433_, v_tag_436_};
return _res;
}
}
else
{
uint8_t v_tag_437_; 
lean_dec(v___y_423_);
lean_dec(v_fvarId_412_);
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_437_ = 1;
struct lean_results_1 _res = {v___y_431_, v_tag_437_};
return _res;
}
}
else
{
uint8_t v_tag_438_; 
lean_dec(v___y_426_);
lean_dec(v___y_423_);
lean_dec(v___y_414_);
lean_dec(v_fvarId_412_);
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_438_ = 1;
struct lean_results_1 _res = {v___y_429_, v_tag_438_};
return _res;
}
}
else
{
uint8_t v_tag_439_; 
lean_dec(v___y_423_);
lean_dec(v___y_414_);
lean_dec(v_fvarId_412_);
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_439_ = 1;
struct lean_results_1 _res = {v___y_426_, v_tag_439_};
return _res;
}
}
else
{
uint8_t v_tag_440_; 
lean_dec_ref_known(v___x_420_, 2);
lean_dec(v___y_414_);
lean_dec(v_fvarId_412_);
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_440_ = 1;
struct lean_results_1 _res = {v___y_423_, v_tag_440_};
return _res;
}
}
else
{
uint8_t v_tag_441_; 
lean_dec_ref_known(v___x_420_, 2);
lean_dec(v___y_414_);
lean_dec(v_fvarId_412_);
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_441_ = 1;
struct lean_results_1 _res = {v___y_421_, v_tag_441_};
return _res;
}
}
else
{
uint8_t v_tag_442_; 
lean_dec(v___y_414_);
lean_dec(v_fvarId_412_);
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_442_ = 1;
struct lean_results_1 _res = {v___y_416_, v_tag_442_};
return _res;
}
}
else
{
uint8_t v_tag_443_; 
lean_dec(v_fvarId_412_);
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_443_ = 1;
struct lean_results_1 _res = {v___y_414_, v_tag_443_};
return _res;
}
}
}
else
{
lean_dec(v___y_403_);
v_a_390_ = v_snd_384_;
goto v___jp_389_;
}
}
}
else
{
uint8_t v_tag_464_; 
lean_del_object(v___x_386_);
lean_dec(v_snd_384_);
v_tag_464_ = 1;
struct lean_results_1 _res = {v___y_403_, v_tag_464_};
return _res;
}
}
else
{
v_a_390_ = v_snd_384_;
goto v___jp_389_;
}
}
else
{
v_a_390_ = v_snd_384_;
goto v___jp_389_;
}
}
else
{
v_a_390_ = v_snd_384_;
goto v___jp_389_;
}
v___jp_389_:
{
lean_object* v___x_392_; 
if (v_isShared_387_ == 0)
{
lean_ctor_set(v___x_386_, 1, v_a_390_);
lean_ctor_set(v___x_386_, 0, v___x_388_);
v___x_392_ = v___x_386_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v_a_390_);
v___x_392_ = v_reuseFailAlloc_397_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
size_t v___x_393_; size_t v___x_394_; 
v___x_393_ = ((size_t)1ULL);
v___x_394_ = lean_usize_add(v_i_373_, v___x_393_);
v_i_373_ = v___x_394_;
v_b_374_ = v___x_392_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___boxed(lean_object* v_as_467_, lean_object* v_sz_468_, lean_object* v_i_469_, lean_object* v_b_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_){
_start:
{
size_t v_sz_boxed_478_; size_t v_i_boxed_479_; lean_object* v_res_480_; 
v_sz_boxed_478_ = lean_unbox_usize(v_sz_468_);
lean_dec(v_sz_468_);
v_i_boxed_479_ = lean_unbox_usize(v_i_469_);
lean_dec(v_i_469_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16(v_as_467_, v_sz_boxed_478_, v_i_boxed_479_, v_b_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_);
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec(v___y_472_);
lean_dec_ref(v___y_471_);
lean_dec_ref(v_as_467_);
return v_res_480_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11(lean_object* v_as_481_, size_t v_sz_482_, size_t v_i_483_, lean_object* v_b_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_){
_start:
{
uint8_t v___x_492_; 
v___x_492_ = lean_usize_dec_lt(v_i_483_, v_sz_482_);
if (v___x_492_ == 0)
{
uint8_t v_tag_493_; 
v_tag_493_ = 0;
struct lean_results_1 _res = {v_b_484_, v_tag_493_};
return _res;
}
else
{
lean_object* v_snd_494_; lean_object* v___x_496_; uint8_t v_isShared_497_; uint8_t v_isSharedCheck_575_; 
v_snd_494_ = lean_ctor_get(v_b_484_, 1);
v_isSharedCheck_575_ = !lean_is_exclusive(v_b_484_);
if (v_isSharedCheck_575_ == 0)
{
lean_object* v_unused_576_; 
v_unused_576_ = lean_ctor_get(v_b_484_, 0);
lean_dec(v_unused_576_);
v___x_496_ = v_b_484_;
v_isShared_497_ = v_isSharedCheck_575_;
goto v_resetjp_495_;
}
else
{
lean_inc(v_snd_494_);
lean_dec(v_b_484_);
v___x_496_ = lean_box(0);
v_isShared_497_ = v_isSharedCheck_575_;
goto v_resetjp_495_;
}
v_resetjp_495_:
{
lean_object* v___x_498_; lean_object* v_a_500_; lean_object* v_a_508_; 
v___x_498_ = lean_box(0);
v_a_508_ = lean_array_uget_borrowed(v_as_481_, v_i_483_);
if (!lean_is_scalar(v_a_508_))
{
lean_object* v_val_509_; uint8_t v___x_510_; 
v_val_509_ = lean_ctor_get(v_a_508_, 0);
v___x_510_ = l_Lean_LocalDecl_isImplementationDetail(v_val_509_);
if (v___x_510_ == 0)
{
uint8_t v___x_511_; 
v___x_511_ = l_Lean_LocalDecl_isLet(v_val_509_, v___x_510_);
if (v___x_511_ == 0)
{
lean_object* v___x_512_; lean_object* v___y_513_; uint8_t v___y_514_; 
v___x_512_ = l_Lean_LocalDecl_type(v_val_509_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v___x_512_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v___y_513_ = _res.v0;
v___y_514_ = _res.v1;
}
if (v___y_514_ == 0)
{
lean_object* v___y_516_; lean_object* v___y_517_; lean_object* v___y_518_; lean_object* v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; 
if (lean_obj_tag(v___y_513_) == 3)
{
lean_object* v_u_554_; 
v_u_554_ = lean_ctor_get(v___y_513_, 0);
if (lean_obj_tag(v_u_554_) == 1)
{
lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___y_558_; uint8_t v___y_559_; 
lean_inc_ref(v_u_554_);
lean_dec_ref_known(v___y_513_, 1);
v___x_555_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_556_ = lean_box(0);
v___x_557_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_557_, 0, v_u_554_);
lean_ctor_set(v___x_557_, 1, v___x_556_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_555_, v___x_557_, v___y_486_);
v___y_558_ = _res.v0;
v___y_559_ = _res.v1;
}
if (v___y_559_ == 0)
{
lean_object* v___x_560_; lean_object* v___y_561_; uint8_t v___y_562_; 
lean_inc(v_val_509_);
v___x_560_ = l_Lean_LocalDecl_toExpr(v_val_509_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_560_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v___y_561_ = _res.v0;
v___y_562_ = _res.v1;
}
if (v___y_562_ == 0)
{
lean_object* v___y_563_; uint8_t v___y_564_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v___y_558_, v___y_561_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v___y_563_ = _res.v0;
v___y_564_ = _res.v1;
}
if (v___y_564_ == 0)
{
lean_object* v___y_565_; uint8_t v___y_566_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___y_563_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
if (!lean_is_scalar(v___y_565_))
{
lean_dec_ref_known(v___y_565_, 1);
v_a_500_ = v_snd_494_;
goto v___jp_499_;
}
else
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_567_ = l_Lean_LocalDecl_fvarId(v_val_509_);
v___x_568_ = lean_box(0);
v___x_569_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_494_, v___x_567_, v___x_568_);
v_a_500_ = v___x_569_;
goto v___jp_499_;
}
}
else
{
uint8_t v_tag_570_; 
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_570_ = 1;
struct lean_results_1 _res = {v___y_565_, v_tag_570_};
return _res;
}
}
else
{
uint8_t v_tag_571_; 
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_571_ = 1;
struct lean_results_1 _res = {v___y_563_, v_tag_571_};
return _res;
}
}
else
{
uint8_t v_tag_572_; 
lean_dec(v___y_558_);
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_572_ = 1;
struct lean_results_1 _res = {v___y_561_, v_tag_572_};
return _res;
}
}
else
{
uint8_t v_tag_573_; 
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_573_ = 1;
struct lean_results_1 _res = {v___y_558_, v_tag_573_};
return _res;
}
}
else
{
v___y_516_ = v___y_485_;
v___y_517_ = v___y_486_;
v___y_518_ = v___y_487_;
v___y_519_ = v___y_488_;
v___y_520_ = v___y_489_;
v___y_521_ = v___y_490_;
goto v___jp_515_;
}
}
else
{
v___y_516_ = v___y_485_;
v___y_517_ = v___y_486_;
v___y_518_ = v___y_487_;
v___y_519_ = v___y_488_;
v___y_520_ = v___y_489_;
v___y_521_ = v___y_490_;
goto v___jp_515_;
}
v___jp_515_:
{
if (lean_obj_tag(v___y_513_) == 1)
{
lean_object* v_fvarId_522_; uint8_t v___x_523_; 
v_fvarId_522_ = lean_ctor_get(v___y_513_, 0);
lean_inc(v_fvarId_522_);
lean_dec_ref_known(v___y_513_, 1);
v___x_523_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_494_, v_fvarId_522_);
if (v___x_523_ == 0)
{
lean_dec(v_fvarId_522_);
v_a_500_ = v_snd_494_;
goto v___jp_499_;
}
else
{
lean_object* v___y_524_; uint8_t v___y_525_; 
lean_inc(v_fvarId_522_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_522_, v___y_517_);
v___y_524_ = _res.v0;
v___y_525_ = _res.v1;
}
if (v___y_525_ == 0)
{
lean_object* v___y_526_; uint8_t v___y_527_; 
lean_inc(v___y_524_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_524_, v___y_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_);
v___y_526_ = _res.v0;
v___y_527_ = _res.v1;
}
if (v___y_527_ == 0)
{
lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___y_531_; uint8_t v___y_532_; 
v___x_528_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_529_ = lean_box(0);
v___x_530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_530_, 0, v___y_526_);
lean_ctor_set(v___x_530_, 1, v___x_529_);
lean_inc_ref(v___x_530_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_528_, v___x_530_, v___y_517_);
v___y_531_ = _res.v0;
v___y_532_ = _res.v1;
}
if (v___y_532_ == 0)
{
lean_object* v___y_533_; uint8_t v___y_534_; 
lean_inc(v___y_524_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v___y_531_, v___y_524_, v___y_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_);
v___y_533_ = _res.v0;
v___y_534_ = _res.v1;
}
if (v___y_534_ == 0)
{
lean_object* v___x_535_; lean_object* v___y_536_; uint8_t v___y_537_; 
v___x_535_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_535_, v___x_530_, v___y_517_);
v___y_536_ = _res.v0;
v___y_537_ = _res.v1;
}
if (v___y_537_ == 0)
{
lean_object* v___x_538_; lean_object* v___y_539_; uint8_t v___y_540_; 
lean_inc(v_val_509_);
v___x_538_ = l_Lean_LocalDecl_toExpr(v_val_509_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_538_, v___y_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_);
v___y_539_ = _res.v0;
v___y_540_ = _res.v1;
}
if (v___y_540_ == 0)
{
lean_object* v___y_541_; uint8_t v___y_542_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v___y_536_, v___y_524_, v___y_539_, v___y_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_);
v___y_541_ = _res.v0;
v___y_542_ = _res.v1;
}
if (v___y_542_ == 0)
{
lean_object* v___y_543_; uint8_t v___y_544_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___y_533_, v___y_541_, v___y_517_);
v___y_543_ = _res.v0;
v___y_544_ = _res.v1;
}
if (v___y_544_ == 0)
{
lean_object* v___x_545_; 
lean_dec(v___y_543_);
v___x_545_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_494_, v_fvarId_522_);
lean_dec(v_fvarId_522_);
v_a_500_ = v___x_545_;
goto v___jp_499_;
}
else
{
uint8_t v_tag_546_; 
lean_dec(v_fvarId_522_);
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_546_ = 1;
struct lean_results_1 _res = {v___y_543_, v_tag_546_};
return _res;
}
}
else
{
uint8_t v_tag_547_; 
lean_dec(v___y_533_);
lean_dec(v_fvarId_522_);
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_547_ = 1;
struct lean_results_1 _res = {v___y_541_, v_tag_547_};
return _res;
}
}
else
{
uint8_t v_tag_548_; 
lean_dec(v___y_536_);
lean_dec(v___y_533_);
lean_dec(v___y_524_);
lean_dec(v_fvarId_522_);
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_548_ = 1;
struct lean_results_1 _res = {v___y_539_, v_tag_548_};
return _res;
}
}
else
{
uint8_t v_tag_549_; 
lean_dec(v___y_533_);
lean_dec(v___y_524_);
lean_dec(v_fvarId_522_);
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_549_ = 1;
struct lean_results_1 _res = {v___y_536_, v_tag_549_};
return _res;
}
}
else
{
uint8_t v_tag_550_; 
lean_dec_ref_known(v___x_530_, 2);
lean_dec(v___y_524_);
lean_dec(v_fvarId_522_);
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_550_ = 1;
struct lean_results_1 _res = {v___y_533_, v_tag_550_};
return _res;
}
}
else
{
uint8_t v_tag_551_; 
lean_dec_ref_known(v___x_530_, 2);
lean_dec(v___y_524_);
lean_dec(v_fvarId_522_);
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_551_ = 1;
struct lean_results_1 _res = {v___y_531_, v_tag_551_};
return _res;
}
}
else
{
uint8_t v_tag_552_; 
lean_dec(v___y_524_);
lean_dec(v_fvarId_522_);
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_552_ = 1;
struct lean_results_1 _res = {v___y_526_, v_tag_552_};
return _res;
}
}
else
{
uint8_t v_tag_553_; 
lean_dec(v_fvarId_522_);
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_553_ = 1;
struct lean_results_1 _res = {v___y_524_, v_tag_553_};
return _res;
}
}
}
else
{
lean_dec(v___y_513_);
v_a_500_ = v_snd_494_;
goto v___jp_499_;
}
}
}
else
{
uint8_t v_tag_574_; 
lean_del_object(v___x_496_);
lean_dec(v_snd_494_);
v_tag_574_ = 1;
struct lean_results_1 _res = {v___y_513_, v_tag_574_};
return _res;
}
}
else
{
v_a_500_ = v_snd_494_;
goto v___jp_499_;
}
}
else
{
v_a_500_ = v_snd_494_;
goto v___jp_499_;
}
}
else
{
v_a_500_ = v_snd_494_;
goto v___jp_499_;
}
v___jp_499_:
{
lean_object* v___x_502_; 
if (v_isShared_497_ == 0)
{
lean_ctor_set(v___x_496_, 1, v_a_500_);
lean_ctor_set(v___x_496_, 0, v___x_498_);
v___x_502_ = v___x_496_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v___x_498_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v_a_500_);
v___x_502_ = v_reuseFailAlloc_507_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
size_t v___x_503_; size_t v___x_504_; 
v___x_503_ = ((size_t)1ULL);
v___x_504_ = lean_usize_add(v_i_483_, v___x_503_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16(v_as_481_, v_sz_482_, v___x_504_, v___x_502_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11___boxed(lean_object* v_as_577_, lean_object* v_sz_578_, lean_object* v_i_579_, lean_object* v_b_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
size_t v_sz_boxed_588_; size_t v_i_boxed_589_; lean_object* v_res_590_; 
v_sz_boxed_588_ = lean_unbox_usize(v_sz_578_);
lean_dec(v_sz_578_);
v_i_boxed_589_ = lean_unbox_usize(v_i_579_);
lean_dec(v_i_579_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11(v_as_577_, v_sz_boxed_588_, v_i_boxed_589_, v_b_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_);
v_res_590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_590_, 0, _res.v0);
}
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec(v___y_582_);
lean_dec_ref(v___y_581_);
lean_dec_ref(v_as_577_);
return v_res_590_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16(lean_object* v_as_591_, size_t v_sz_592_, size_t v_i_593_, lean_object* v_b_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_){
_start:
{
uint8_t v___x_602_; 
v___x_602_ = lean_usize_dec_lt(v_i_593_, v_sz_592_);
if (v___x_602_ == 0)
{
uint8_t v_tag_603_; 
v_tag_603_ = 0;
struct lean_results_1 _res = {v_b_594_, v_tag_603_};
return _res;
}
else
{
lean_object* v_snd_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_685_; 
v_snd_604_ = lean_ctor_get(v_b_594_, 1);
v_isSharedCheck_685_ = !lean_is_exclusive(v_b_594_);
if (v_isSharedCheck_685_ == 0)
{
lean_object* v_unused_686_; 
v_unused_686_ = lean_ctor_get(v_b_594_, 0);
lean_dec(v_unused_686_);
v___x_606_ = v_b_594_;
v_isShared_607_ = v_isSharedCheck_685_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_snd_604_);
lean_dec(v_b_594_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_685_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v___x_608_; lean_object* v_a_610_; lean_object* v_a_618_; 
v___x_608_ = lean_box(0);
v_a_618_ = lean_array_uget_borrowed(v_as_591_, v_i_593_);
if (!lean_is_scalar(v_a_618_))
{
lean_object* v_val_619_; uint8_t v___x_620_; 
v_val_619_ = lean_ctor_get(v_a_618_, 0);
v___x_620_ = l_Lean_LocalDecl_isImplementationDetail(v_val_619_);
if (v___x_620_ == 0)
{
uint8_t v___x_621_; 
v___x_621_ = l_Lean_LocalDecl_isLet(v_val_619_, v___x_620_);
if (v___x_621_ == 0)
{
lean_object* v___x_622_; lean_object* v___y_623_; uint8_t v___y_624_; 
v___x_622_ = l_Lean_LocalDecl_type(v_val_619_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v___x_622_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
if (v___y_624_ == 0)
{
lean_object* v___y_626_; lean_object* v___y_627_; lean_object* v___y_628_; lean_object* v___y_629_; lean_object* v___y_630_; lean_object* v___y_631_; 
if (lean_obj_tag(v___y_623_) == 3)
{
lean_object* v_u_664_; 
v_u_664_ = lean_ctor_get(v___y_623_, 0);
if (lean_obj_tag(v_u_664_) == 1)
{
lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___y_668_; uint8_t v___y_669_; 
lean_inc_ref(v_u_664_);
lean_dec_ref_known(v___y_623_, 1);
v___x_665_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_666_ = lean_box(0);
v___x_667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_667_, 0, v_u_664_);
lean_ctor_set(v___x_667_, 1, v___x_666_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_665_, v___x_667_, v___y_596_);
v___y_668_ = _res.v0;
v___y_669_ = _res.v1;
}
if (v___y_669_ == 0)
{
lean_object* v___x_670_; lean_object* v___y_671_; uint8_t v___y_672_; 
lean_inc(v_val_619_);
v___x_670_ = l_Lean_LocalDecl_toExpr(v_val_619_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_670_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_);
v___y_671_ = _res.v0;
v___y_672_ = _res.v1;
}
if (v___y_672_ == 0)
{
lean_object* v___y_673_; uint8_t v___y_674_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v___y_668_, v___y_671_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_);
v___y_673_ = _res.v0;
v___y_674_ = _res.v1;
}
if (v___y_674_ == 0)
{
lean_object* v___y_675_; uint8_t v___y_676_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___y_673_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_);
v___y_675_ = _res.v0;
v___y_676_ = _res.v1;
}
if (v___y_676_ == 0)
{
if (!lean_is_scalar(v___y_675_))
{
lean_dec_ref_known(v___y_675_, 1);
v_a_610_ = v_snd_604_;
goto v___jp_609_;
}
else
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_677_ = l_Lean_LocalDecl_fvarId(v_val_619_);
v___x_678_ = lean_box(0);
v___x_679_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_604_, v___x_677_, v___x_678_);
v_a_610_ = v___x_679_;
goto v___jp_609_;
}
}
else
{
uint8_t v_tag_680_; 
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_680_ = 1;
struct lean_results_1 _res = {v___y_675_, v_tag_680_};
return _res;
}
}
else
{
uint8_t v_tag_681_; 
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_681_ = 1;
struct lean_results_1 _res = {v___y_673_, v_tag_681_};
return _res;
}
}
else
{
uint8_t v_tag_682_; 
lean_dec(v___y_668_);
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_682_ = 1;
struct lean_results_1 _res = {v___y_671_, v_tag_682_};
return _res;
}
}
else
{
uint8_t v_tag_683_; 
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_683_ = 1;
struct lean_results_1 _res = {v___y_668_, v_tag_683_};
return _res;
}
}
else
{
v___y_626_ = v___y_595_;
v___y_627_ = v___y_596_;
v___y_628_ = v___y_597_;
v___y_629_ = v___y_598_;
v___y_630_ = v___y_599_;
v___y_631_ = v___y_600_;
goto v___jp_625_;
}
}
else
{
v___y_626_ = v___y_595_;
v___y_627_ = v___y_596_;
v___y_628_ = v___y_597_;
v___y_629_ = v___y_598_;
v___y_630_ = v___y_599_;
v___y_631_ = v___y_600_;
goto v___jp_625_;
}
v___jp_625_:
{
if (lean_obj_tag(v___y_623_) == 1)
{
lean_object* v_fvarId_632_; uint8_t v___x_633_; 
v_fvarId_632_ = lean_ctor_get(v___y_623_, 0);
lean_inc(v_fvarId_632_);
lean_dec_ref_known(v___y_623_, 1);
v___x_633_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_604_, v_fvarId_632_);
if (v___x_633_ == 0)
{
lean_dec(v_fvarId_632_);
v_a_610_ = v_snd_604_;
goto v___jp_609_;
}
else
{
lean_object* v___y_634_; uint8_t v___y_635_; 
lean_inc(v_fvarId_632_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_632_, v___y_627_);
v___y_634_ = _res.v0;
v___y_635_ = _res.v1;
}
if (v___y_635_ == 0)
{
lean_object* v___y_636_; uint8_t v___y_637_; 
lean_inc(v___y_634_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_634_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_);
v___y_636_ = _res.v0;
v___y_637_ = _res.v1;
}
if (v___y_637_ == 0)
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___y_641_; uint8_t v___y_642_; 
v___x_638_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_639_ = lean_box(0);
v___x_640_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_640_, 0, v___y_636_);
lean_ctor_set(v___x_640_, 1, v___x_639_);
lean_inc_ref(v___x_640_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_638_, v___x_640_, v___y_627_);
v___y_641_ = _res.v0;
v___y_642_ = _res.v1;
}
if (v___y_642_ == 0)
{
lean_object* v___y_643_; uint8_t v___y_644_; 
lean_inc(v___y_634_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v___y_641_, v___y_634_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_);
v___y_643_ = _res.v0;
v___y_644_ = _res.v1;
}
if (v___y_644_ == 0)
{
lean_object* v___x_645_; lean_object* v___y_646_; uint8_t v___y_647_; 
v___x_645_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_645_, v___x_640_, v___y_627_);
v___y_646_ = _res.v0;
v___y_647_ = _res.v1;
}
if (v___y_647_ == 0)
{
lean_object* v___x_648_; lean_object* v___y_649_; uint8_t v___y_650_; 
lean_inc(v_val_619_);
v___x_648_ = l_Lean_LocalDecl_toExpr(v_val_619_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_648_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_);
v___y_649_ = _res.v0;
v___y_650_ = _res.v1;
}
if (v___y_650_ == 0)
{
lean_object* v___y_651_; uint8_t v___y_652_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v___y_646_, v___y_634_, v___y_649_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_);
v___y_651_ = _res.v0;
v___y_652_ = _res.v1;
}
if (v___y_652_ == 0)
{
lean_object* v___y_653_; uint8_t v___y_654_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___y_643_, v___y_651_, v___y_627_);
v___y_653_ = _res.v0;
v___y_654_ = _res.v1;
}
if (v___y_654_ == 0)
{
lean_object* v___x_655_; 
lean_dec(v___y_653_);
v___x_655_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_604_, v_fvarId_632_);
lean_dec(v_fvarId_632_);
v_a_610_ = v___x_655_;
goto v___jp_609_;
}
else
{
uint8_t v_tag_656_; 
lean_dec(v_fvarId_632_);
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_656_ = 1;
struct lean_results_1 _res = {v___y_653_, v_tag_656_};
return _res;
}
}
else
{
uint8_t v_tag_657_; 
lean_dec(v___y_643_);
lean_dec(v_fvarId_632_);
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_657_ = 1;
struct lean_results_1 _res = {v___y_651_, v_tag_657_};
return _res;
}
}
else
{
uint8_t v_tag_658_; 
lean_dec(v___y_646_);
lean_dec(v___y_643_);
lean_dec(v___y_634_);
lean_dec(v_fvarId_632_);
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_658_ = 1;
struct lean_results_1 _res = {v___y_649_, v_tag_658_};
return _res;
}
}
else
{
uint8_t v_tag_659_; 
lean_dec(v___y_643_);
lean_dec(v___y_634_);
lean_dec(v_fvarId_632_);
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_659_ = 1;
struct lean_results_1 _res = {v___y_646_, v_tag_659_};
return _res;
}
}
else
{
uint8_t v_tag_660_; 
lean_dec_ref_known(v___x_640_, 2);
lean_dec(v___y_634_);
lean_dec(v_fvarId_632_);
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_660_ = 1;
struct lean_results_1 _res = {v___y_643_, v_tag_660_};
return _res;
}
}
else
{
uint8_t v_tag_661_; 
lean_dec_ref_known(v___x_640_, 2);
lean_dec(v___y_634_);
lean_dec(v_fvarId_632_);
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_661_ = 1;
struct lean_results_1 _res = {v___y_641_, v_tag_661_};
return _res;
}
}
else
{
uint8_t v_tag_662_; 
lean_dec(v___y_634_);
lean_dec(v_fvarId_632_);
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_662_ = 1;
struct lean_results_1 _res = {v___y_636_, v_tag_662_};
return _res;
}
}
else
{
uint8_t v_tag_663_; 
lean_dec(v_fvarId_632_);
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_663_ = 1;
struct lean_results_1 _res = {v___y_634_, v_tag_663_};
return _res;
}
}
}
else
{
lean_dec(v___y_623_);
v_a_610_ = v_snd_604_;
goto v___jp_609_;
}
}
}
else
{
uint8_t v_tag_684_; 
lean_del_object(v___x_606_);
lean_dec(v_snd_604_);
v_tag_684_ = 1;
struct lean_results_1 _res = {v___y_623_, v_tag_684_};
return _res;
}
}
else
{
v_a_610_ = v_snd_604_;
goto v___jp_609_;
}
}
else
{
v_a_610_ = v_snd_604_;
goto v___jp_609_;
}
}
else
{
v_a_610_ = v_snd_604_;
goto v___jp_609_;
}
v___jp_609_:
{
lean_object* v___x_612_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 1, v_a_610_);
lean_ctor_set(v___x_606_, 0, v___x_608_);
v___x_612_ = v___x_606_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_617_, 1, v_a_610_);
v___x_612_ = v_reuseFailAlloc_617_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
size_t v___x_613_; size_t v___x_614_; 
v___x_613_ = ((size_t)1ULL);
v___x_614_ = lean_usize_add(v_i_593_, v___x_613_);
v_i_593_ = v___x_614_;
v_b_594_ = v___x_612_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16___boxed(lean_object* v_as_687_, lean_object* v_sz_688_, lean_object* v_i_689_, lean_object* v_b_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
size_t v_sz_boxed_698_; size_t v_i_boxed_699_; lean_object* v_res_700_; 
v_sz_boxed_698_ = lean_unbox_usize(v_sz_688_);
lean_dec(v_sz_688_);
v_i_boxed_699_ = lean_unbox_usize(v_i_689_);
lean_dec(v_i_689_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16(v_as_687_, v_sz_boxed_698_, v_i_boxed_699_, v_b_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
v_res_700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_700_, 0, _res.v0);
}
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec_ref(v_as_687_);
return v_res_700_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14(lean_object* v_as_701_, size_t v_sz_702_, size_t v_i_703_, lean_object* v_b_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_){
_start:
{
uint8_t v___x_712_; 
v___x_712_ = lean_usize_dec_lt(v_i_703_, v_sz_702_);
if (v___x_712_ == 0)
{
uint8_t v_tag_713_; 
v_tag_713_ = 0;
struct lean_results_1 _res = {v_b_704_, v_tag_713_};
return _res;
}
else
{
lean_object* v_snd_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_795_; 
v_snd_714_ = lean_ctor_get(v_b_704_, 1);
v_isSharedCheck_795_ = !lean_is_exclusive(v_b_704_);
if (v_isSharedCheck_795_ == 0)
{
lean_object* v_unused_796_; 
v_unused_796_ = lean_ctor_get(v_b_704_, 0);
lean_dec(v_unused_796_);
v___x_716_ = v_b_704_;
v_isShared_717_ = v_isSharedCheck_795_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_snd_714_);
lean_dec(v_b_704_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_795_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_718_; lean_object* v_a_720_; lean_object* v_a_728_; 
v___x_718_ = lean_box(0);
v_a_728_ = lean_array_uget_borrowed(v_as_701_, v_i_703_);
if (!lean_is_scalar(v_a_728_))
{
lean_object* v_val_729_; uint8_t v___x_730_; 
v_val_729_ = lean_ctor_get(v_a_728_, 0);
v___x_730_ = l_Lean_LocalDecl_isImplementationDetail(v_val_729_);
if (v___x_730_ == 0)
{
uint8_t v___x_731_; 
v___x_731_ = l_Lean_LocalDecl_isLet(v_val_729_, v___x_730_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; lean_object* v___y_733_; uint8_t v___y_734_; 
v___x_732_ = l_Lean_LocalDecl_type(v_val_729_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v___x_732_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
v___y_733_ = _res.v0;
v___y_734_ = _res.v1;
}
if (v___y_734_ == 0)
{
lean_object* v___y_736_; lean_object* v___y_737_; lean_object* v___y_738_; lean_object* v___y_739_; lean_object* v___y_740_; lean_object* v___y_741_; 
if (lean_obj_tag(v___y_733_) == 3)
{
lean_object* v_u_774_; 
v_u_774_ = lean_ctor_get(v___y_733_, 0);
if (lean_obj_tag(v_u_774_) == 1)
{
lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___y_778_; uint8_t v___y_779_; 
lean_inc_ref(v_u_774_);
lean_dec_ref_known(v___y_733_, 1);
v___x_775_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_776_ = lean_box(0);
v___x_777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_777_, 0, v_u_774_);
lean_ctor_set(v___x_777_, 1, v___x_776_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_775_, v___x_777_, v___y_706_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
if (v___y_779_ == 0)
{
lean_object* v___x_780_; lean_object* v___y_781_; uint8_t v___y_782_; 
lean_inc(v_val_729_);
v___x_780_ = l_Lean_LocalDecl_toExpr(v_val_729_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_780_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
v___y_781_ = _res.v0;
v___y_782_ = _res.v1;
}
if (v___y_782_ == 0)
{
lean_object* v___y_783_; uint8_t v___y_784_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v___y_778_, v___y_781_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
v___y_783_ = _res.v0;
v___y_784_ = _res.v1;
}
if (v___y_784_ == 0)
{
lean_object* v___y_785_; uint8_t v___y_786_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___y_783_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
v___y_785_ = _res.v0;
v___y_786_ = _res.v1;
}
if (v___y_786_ == 0)
{
if (!lean_is_scalar(v___y_785_))
{
lean_dec_ref_known(v___y_785_, 1);
v_a_720_ = v_snd_714_;
goto v___jp_719_;
}
else
{
lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; 
v___x_787_ = l_Lean_LocalDecl_fvarId(v_val_729_);
v___x_788_ = lean_box(0);
v___x_789_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_714_, v___x_787_, v___x_788_);
v_a_720_ = v___x_789_;
goto v___jp_719_;
}
}
else
{
uint8_t v_tag_790_; 
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_790_ = 1;
struct lean_results_1 _res = {v___y_785_, v_tag_790_};
return _res;
}
}
else
{
uint8_t v_tag_791_; 
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_791_ = 1;
struct lean_results_1 _res = {v___y_783_, v_tag_791_};
return _res;
}
}
else
{
uint8_t v_tag_792_; 
lean_dec(v___y_778_);
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_792_ = 1;
struct lean_results_1 _res = {v___y_781_, v_tag_792_};
return _res;
}
}
else
{
uint8_t v_tag_793_; 
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_793_ = 1;
struct lean_results_1 _res = {v___y_778_, v_tag_793_};
return _res;
}
}
else
{
v___y_736_ = v___y_705_;
v___y_737_ = v___y_706_;
v___y_738_ = v___y_707_;
v___y_739_ = v___y_708_;
v___y_740_ = v___y_709_;
v___y_741_ = v___y_710_;
goto v___jp_735_;
}
}
else
{
v___y_736_ = v___y_705_;
v___y_737_ = v___y_706_;
v___y_738_ = v___y_707_;
v___y_739_ = v___y_708_;
v___y_740_ = v___y_709_;
v___y_741_ = v___y_710_;
goto v___jp_735_;
}
v___jp_735_:
{
if (lean_obj_tag(v___y_733_) == 1)
{
lean_object* v_fvarId_742_; uint8_t v___x_743_; 
v_fvarId_742_ = lean_ctor_get(v___y_733_, 0);
lean_inc(v_fvarId_742_);
lean_dec_ref_known(v___y_733_, 1);
v___x_743_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_714_, v_fvarId_742_);
if (v___x_743_ == 0)
{
lean_dec(v_fvarId_742_);
v_a_720_ = v_snd_714_;
goto v___jp_719_;
}
else
{
lean_object* v___y_744_; uint8_t v___y_745_; 
lean_inc(v_fvarId_742_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_742_, v___y_737_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
if (v___y_745_ == 0)
{
lean_object* v___y_746_; uint8_t v___y_747_; 
lean_inc(v___y_744_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_744_, v___y_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
v___y_746_ = _res.v0;
v___y_747_ = _res.v1;
}
if (v___y_747_ == 0)
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___y_751_; uint8_t v___y_752_; 
v___x_748_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_749_ = lean_box(0);
v___x_750_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_750_, 0, v___y_746_);
lean_ctor_set(v___x_750_, 1, v___x_749_);
lean_inc_ref(v___x_750_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_748_, v___x_750_, v___y_737_);
v___y_751_ = _res.v0;
v___y_752_ = _res.v1;
}
if (v___y_752_ == 0)
{
lean_object* v___y_753_; uint8_t v___y_754_; 
lean_inc(v___y_744_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v___y_751_, v___y_744_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
v___y_753_ = _res.v0;
v___y_754_ = _res.v1;
}
if (v___y_754_ == 0)
{
lean_object* v___x_755_; lean_object* v___y_756_; uint8_t v___y_757_; 
v___x_755_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_755_, v___x_750_, v___y_737_);
v___y_756_ = _res.v0;
v___y_757_ = _res.v1;
}
if (v___y_757_ == 0)
{
lean_object* v___x_758_; lean_object* v___y_759_; uint8_t v___y_760_; 
lean_inc(v_val_729_);
v___x_758_ = l_Lean_LocalDecl_toExpr(v_val_729_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_758_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
v___y_759_ = _res.v0;
v___y_760_ = _res.v1;
}
if (v___y_760_ == 0)
{
lean_object* v___y_761_; uint8_t v___y_762_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v___y_756_, v___y_744_, v___y_759_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
v___y_761_ = _res.v0;
v___y_762_ = _res.v1;
}
if (v___y_762_ == 0)
{
lean_object* v___y_763_; uint8_t v___y_764_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___y_753_, v___y_761_, v___y_737_);
v___y_763_ = _res.v0;
v___y_764_ = _res.v1;
}
if (v___y_764_ == 0)
{
lean_object* v___x_765_; 
lean_dec(v___y_763_);
v___x_765_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_714_, v_fvarId_742_);
lean_dec(v_fvarId_742_);
v_a_720_ = v___x_765_;
goto v___jp_719_;
}
else
{
uint8_t v_tag_766_; 
lean_dec(v_fvarId_742_);
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_766_ = 1;
struct lean_results_1 _res = {v___y_763_, v_tag_766_};
return _res;
}
}
else
{
uint8_t v_tag_767_; 
lean_dec(v___y_753_);
lean_dec(v_fvarId_742_);
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_767_ = 1;
struct lean_results_1 _res = {v___y_761_, v_tag_767_};
return _res;
}
}
else
{
uint8_t v_tag_768_; 
lean_dec(v___y_756_);
lean_dec(v___y_753_);
lean_dec(v___y_744_);
lean_dec(v_fvarId_742_);
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_768_ = 1;
struct lean_results_1 _res = {v___y_759_, v_tag_768_};
return _res;
}
}
else
{
uint8_t v_tag_769_; 
lean_dec(v___y_753_);
lean_dec(v___y_744_);
lean_dec(v_fvarId_742_);
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_769_ = 1;
struct lean_results_1 _res = {v___y_756_, v_tag_769_};
return _res;
}
}
else
{
uint8_t v_tag_770_; 
lean_dec_ref_known(v___x_750_, 2);
lean_dec(v___y_744_);
lean_dec(v_fvarId_742_);
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_770_ = 1;
struct lean_results_1 _res = {v___y_753_, v_tag_770_};
return _res;
}
}
else
{
uint8_t v_tag_771_; 
lean_dec_ref_known(v___x_750_, 2);
lean_dec(v___y_744_);
lean_dec(v_fvarId_742_);
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_771_ = 1;
struct lean_results_1 _res = {v___y_751_, v_tag_771_};
return _res;
}
}
else
{
uint8_t v_tag_772_; 
lean_dec(v___y_744_);
lean_dec(v_fvarId_742_);
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_772_ = 1;
struct lean_results_1 _res = {v___y_746_, v_tag_772_};
return _res;
}
}
else
{
uint8_t v_tag_773_; 
lean_dec(v_fvarId_742_);
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_773_ = 1;
struct lean_results_1 _res = {v___y_744_, v_tag_773_};
return _res;
}
}
}
else
{
lean_dec(v___y_733_);
v_a_720_ = v_snd_714_;
goto v___jp_719_;
}
}
}
else
{
uint8_t v_tag_794_; 
lean_del_object(v___x_716_);
lean_dec(v_snd_714_);
v_tag_794_ = 1;
struct lean_results_1 _res = {v___y_733_, v_tag_794_};
return _res;
}
}
else
{
v_a_720_ = v_snd_714_;
goto v___jp_719_;
}
}
else
{
v_a_720_ = v_snd_714_;
goto v___jp_719_;
}
}
else
{
v_a_720_ = v_snd_714_;
goto v___jp_719_;
}
v___jp_719_:
{
lean_object* v___x_722_; 
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 1, v_a_720_);
lean_ctor_set(v___x_716_, 0, v___x_718_);
v___x_722_ = v___x_716_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_727_, 1, v_a_720_);
v___x_722_ = v_reuseFailAlloc_727_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
size_t v___x_723_; size_t v___x_724_; 
v___x_723_ = ((size_t)1ULL);
v___x_724_ = lean_usize_add(v_i_703_, v___x_723_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16(v_as_701_, v_sz_702_, v___x_724_, v___x_722_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14___boxed(lean_object* v_as_797_, lean_object* v_sz_798_, lean_object* v_i_799_, lean_object* v_b_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
size_t v_sz_boxed_808_; size_t v_i_boxed_809_; lean_object* v_res_810_; 
v_sz_boxed_808_ = lean_unbox_usize(v_sz_798_);
lean_dec(v_sz_798_);
v_i_boxed_809_ = lean_unbox_usize(v_i_799_);
lean_dec(v_i_799_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14(v_as_797_, v_sz_boxed_808_, v_i_boxed_809_, v_b_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_);
v_res_810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_810_, 0, _res.v0);
}
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
lean_dec_ref(v_as_797_);
return v_res_810_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(lean_object* v_init_811_, lean_object* v_n_812_, lean_object* v_b_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
if (lean_ptr_tag(v_n_812_) == 0)
{
lean_object* v_cs_821_; lean_object* v___x_822_; lean_object* v___x_823_; size_t v_sz_824_; size_t v___x_825_; lean_object* v___y_826_; uint8_t v___y_827_; 
v_cs_821_ = lean_ctor_get(v_n_812_, 0);
v___x_822_ = lean_box(0);
v___x_823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_823_, 0, v___x_822_);
lean_ctor_set(v___x_823_, 1, v_b_813_);
v_sz_824_ = lean_array_size(v_cs_821_);
v___x_825_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13(v_init_811_, v_cs_821_, v_sz_824_, v___x_825_, v___x_823_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
v___y_826_ = _res.v0;
v___y_827_ = _res.v1;
}
if (v___y_827_ == 0)
{
lean_object* v_fst_828_; 
v_fst_828_ = lean_ctor_get(v___y_826_, 0);
if (!lean_is_scalar(v_fst_828_))
{
lean_object* v_val_832_; uint8_t v_tag_833_; 
lean_inc_ref(v_fst_828_);
lean_dec(v___y_826_);
v_val_832_ = lean_ctor_get(v_fst_828_, 0);
lean_inc(v_val_832_);
lean_dec_ref_known(v_fst_828_, 1);
v_tag_833_ = 0;
struct lean_results_1 _res = {v_val_832_, v_tag_833_};
return _res;
}
else
{
lean_object* v_snd_829_; lean_object* v___x_830_; uint8_t v_tag_831_; 
v_snd_829_ = lean_ctor_get(v___y_826_, 1);
lean_inc(v_snd_829_);
lean_dec(v___y_826_);
v___x_830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_830_, 0, v_snd_829_);
v_tag_831_ = 0;
struct lean_results_1 _res = {v___x_830_, v_tag_831_};
return _res;
}
}
else
{
uint8_t v_tag_834_; 
v_tag_834_ = 1;
struct lean_results_1 _res = {v___y_826_, v_tag_834_};
return _res;
}
}
else
{
lean_object* v_vs_835_; lean_object* v___x_836_; lean_object* v___x_837_; size_t v_sz_838_; size_t v___x_839_; lean_object* v___y_840_; uint8_t v___y_841_; 
v_vs_835_ = lean_ctor_get(v_n_812_, 0);
v___x_836_ = lean_box(0);
v___x_837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_836_);
lean_ctor_set(v___x_837_, 1, v_b_813_);
v_sz_838_ = lean_array_size(v_vs_835_);
v___x_839_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14(v_vs_835_, v_sz_838_, v___x_839_, v___x_837_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
v___y_840_ = _res.v0;
v___y_841_ = _res.v1;
}
if (v___y_841_ == 0)
{
lean_object* v_fst_842_; 
v_fst_842_ = lean_ctor_get(v___y_840_, 0);
if (!lean_is_scalar(v_fst_842_))
{
lean_object* v_val_846_; uint8_t v_tag_847_; 
lean_inc_ref(v_fst_842_);
lean_dec(v___y_840_);
v_val_846_ = lean_ctor_get(v_fst_842_, 0);
lean_inc(v_val_846_);
lean_dec_ref_known(v_fst_842_, 1);
v_tag_847_ = 0;
struct lean_results_1 _res = {v_val_846_, v_tag_847_};
return _res;
}
else
{
lean_object* v_snd_843_; lean_object* v___x_844_; uint8_t v_tag_845_; 
v_snd_843_ = lean_ctor_get(v___y_840_, 1);
lean_inc(v_snd_843_);
lean_dec(v___y_840_);
v___x_844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_844_, 0, v_snd_843_);
v_tag_845_ = 0;
struct lean_results_1 _res = {v___x_844_, v_tag_845_};
return _res;
}
}
else
{
uint8_t v_tag_848_; 
v_tag_848_ = 1;
struct lean_results_1 _res = {v___y_840_, v_tag_848_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13(lean_object* v_init_849_, lean_object* v_as_850_, size_t v_sz_851_, size_t v_i_852_, lean_object* v_b_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_){
_start:
{
uint8_t v___x_861_; 
v___x_861_ = lean_usize_dec_lt(v_i_852_, v_sz_851_);
if (v___x_861_ == 0)
{
uint8_t v_tag_862_; 
v_tag_862_ = 0;
struct lean_results_1 _res = {v_b_853_, v_tag_862_};
return _res;
}
else
{
lean_object* v_snd_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_885_; 
v_snd_863_ = lean_ctor_get(v_b_853_, 1);
v_isSharedCheck_885_ = !lean_is_exclusive(v_b_853_);
if (v_isSharedCheck_885_ == 0)
{
lean_object* v_unused_886_; 
v_unused_886_ = lean_ctor_get(v_b_853_, 0);
lean_dec(v_unused_886_);
v___x_865_ = v_b_853_;
v_isShared_866_ = v_isSharedCheck_885_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_snd_863_);
lean_dec(v_b_853_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_885_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v___x_867_; lean_object* v_a_868_; lean_object* v___y_869_; uint8_t v___y_870_; 
v___x_867_ = lean_box(0);
v_a_868_ = lean_array_uget_borrowed(v_as_850_, v_i_852_);
lean_inc(v_snd_863_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(v_init_849_, v_a_868_, v_snd_863_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_);
v___y_869_ = _res.v0;
v___y_870_ = _res.v1;
}
if (v___y_870_ == 0)
{
if (lean_obj_tag(v___y_869_) == 0)
{
lean_object* v___x_871_; lean_object* v___x_873_; 
v___x_871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_871_, 0, v___y_869_);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 0, v___x_871_);
v___x_873_ = v___x_865_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v___x_871_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v_snd_863_);
v___x_873_ = v_reuseFailAlloc_875_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
uint8_t v_tag_874_; 
v_tag_874_ = 0;
struct lean_results_1 _res = {v___x_873_, v_tag_874_};
return _res;
}
}
else
{
lean_object* v_a_876_; lean_object* v___x_878_; 
lean_dec(v_snd_863_);
v_a_876_ = lean_ctor_get(v___y_869_, 0);
lean_inc(v_a_876_);
lean_dec_ref_known(v___y_869_, 1);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 1, v_a_876_);
lean_ctor_set(v___x_865_, 0, v___x_867_);
v___x_878_ = v___x_865_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v___x_867_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v_a_876_);
v___x_878_ = v_reuseFailAlloc_883_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
size_t v___x_879_; size_t v___x_880_; 
v___x_879_ = ((size_t)1ULL);
v___x_880_ = lean_usize_add(v_i_852_, v___x_879_);
v_i_852_ = v___x_880_;
v_b_853_ = v___x_878_;
goto _start;
}
}
}
else
{
uint8_t v_tag_884_; 
lean_del_object(v___x_865_);
lean_dec(v_snd_863_);
v_tag_884_ = 1;
struct lean_results_1 _res = {v___y_869_, v_tag_884_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13___boxed(lean_object* v_init_887_, lean_object* v_as_888_, lean_object* v_sz_889_, lean_object* v_i_890_, lean_object* v_b_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_){
_start:
{
size_t v_sz_boxed_899_; size_t v_i_boxed_900_; lean_object* v_res_901_; 
v_sz_boxed_899_ = lean_unbox_usize(v_sz_889_);
lean_dec(v_sz_889_);
v_i_boxed_900_ = lean_unbox_usize(v_i_890_);
lean_dec(v_i_890_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13(v_init_887_, v_as_888_, v_sz_boxed_899_, v_i_boxed_900_, v_b_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_, v___y_896_, v___y_897_);
v_res_901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_901_, 0, _res.v0);
}
lean_dec(v___y_897_);
lean_dec_ref(v___y_896_);
lean_dec(v___y_895_);
lean_dec_ref(v___y_894_);
lean_dec(v___y_893_);
lean_dec_ref(v___y_892_);
lean_dec_ref(v_as_888_);
lean_dec_ref(v_init_887_);
return v_res_901_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10___boxed(lean_object* v_init_902_, lean_object* v_n_903_, lean_object* v_b_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_){
_start:
{
lean_object* v_res_912_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(v_init_902_, v_n_903_, v_b_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_);
v_res_912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_912_, 0, _res.v0);
}
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec(v___y_908_);
lean_dec_ref(v___y_907_);
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec_ref(v_n_903_);
lean_dec_ref(v_init_902_);
return v_res_912_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7(lean_object* v_t_913_, lean_object* v_init_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_){
_start:
{
lean_object* v_root_922_; lean_object* v_tail_923_; lean_object* v___y_924_; uint8_t v___y_925_; 
v_root_922_ = lean_ctor_get(v_t_913_, 0);
v_tail_923_ = lean_ctor_get(v_t_913_, 1);
lean_inc_ref(v_init_914_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(v_init_914_, v_root_922_, v_init_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_);
v___y_924_ = _res.v0;
v___y_925_ = _res.v1;
}
lean_dec_ref(v_init_914_);
if (v___y_925_ == 0)
{
if (lean_obj_tag(v___y_924_) == 0)
{
lean_object* v_a_926_; uint8_t v_tag_927_; 
v_a_926_ = lean_ctor_get(v___y_924_, 0);
lean_inc(v_a_926_);
lean_dec_ref_known(v___y_924_, 1);
v_tag_927_ = 0;
struct lean_results_1 _res = {v_a_926_, v_tag_927_};
return _res;
}
else
{
lean_object* v_a_928_; lean_object* v___x_929_; lean_object* v___x_930_; size_t v_sz_931_; size_t v___x_932_; lean_object* v___y_933_; uint8_t v___y_934_; 
v_a_928_ = lean_ctor_get(v___y_924_, 0);
lean_inc(v_a_928_);
lean_dec_ref_known(v___y_924_, 1);
v___x_929_ = lean_box(0);
v___x_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_930_, 0, v___x_929_);
lean_ctor_set(v___x_930_, 1, v_a_928_);
v_sz_931_ = lean_array_size(v_tail_923_);
v___x_932_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11(v_tail_923_, v_sz_931_, v___x_932_, v___x_930_, v___y_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
if (v___y_934_ == 0)
{
lean_object* v_fst_935_; 
v_fst_935_ = lean_ctor_get(v___y_933_, 0);
if (!lean_is_scalar(v_fst_935_))
{
lean_object* v_val_938_; uint8_t v_tag_939_; 
lean_inc_ref(v_fst_935_);
lean_dec(v___y_933_);
v_val_938_ = lean_ctor_get(v_fst_935_, 0);
lean_inc(v_val_938_);
lean_dec_ref_known(v_fst_935_, 1);
v_tag_939_ = 0;
struct lean_results_1 _res = {v_val_938_, v_tag_939_};
return _res;
}
else
{
lean_object* v_snd_936_; uint8_t v_tag_937_; 
v_snd_936_ = lean_ctor_get(v___y_933_, 1);
lean_inc(v_snd_936_);
lean_dec(v___y_933_);
v_tag_937_ = 0;
struct lean_results_1 _res = {v_snd_936_, v_tag_937_};
return _res;
}
}
else
{
uint8_t v_tag_940_; 
v_tag_940_ = 1;
struct lean_results_1 _res = {v___y_933_, v_tag_940_};
return _res;
}
}
}
else
{
uint8_t v_tag_941_; 
v_tag_941_ = 1;
struct lean_results_1 _res = {v___y_924_, v_tag_941_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7___boxed(lean_object* v_t_942_, lean_object* v_init_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
lean_object* v_res_951_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7(v_t_942_, v_init_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_);
v_res_951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_951_, 0, _res.v0);
}
lean_dec(v___y_949_);
lean_dec_ref(v___y_948_);
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec_ref(v_t_942_);
return v_res_951_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0(lean_object* v_todo_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_){
_start:
{
lean_object* v_lctx_960_; lean_object* v_decls_961_; lean_object* v___y_962_; uint8_t v___y_963_; 
v_lctx_960_ = lean_ctor_get(v___y_955_, 2);
v_decls_961_ = lean_ctor_get(v_lctx_960_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7(v_decls_961_, v_todo_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
v___y_962_ = _res.v0;
v___y_963_ = _res.v1;
}
if (v___y_963_ == 0)
{
lean_object* v___x_964_; uint8_t v_tag_965_; 
lean_dec(v___y_962_);
v___x_964_ = lean_box(0);
v_tag_965_ = 0;
struct lean_results_1 _res = {v___x_964_, v_tag_965_};
return _res;
}
else
{
uint8_t v_tag_966_; 
v_tag_966_ = 1;
struct lean_results_1 _res = {v___y_962_, v_tag_966_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0___boxed(lean_object* v_todo_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_){
_start:
{
lean_object* v_res_975_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0(v_todo_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_);
v_res_975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_975_, 0, _res.v0);
}
lean_dec(v___y_973_);
lean_dec_ref(v___y_972_);
lean_dec(v___y_971_);
lean_dec_ref(v___y_970_);
lean_dec(v___y_969_);
lean_dec_ref(v___y_968_);
return v_res_975_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0(void){
_start:
{
lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_976_ = lean_box(0);
v___x_977_ = lean_unsigned_to_nat(16u);
v___x_978_ = lean_mk_array(v___x_977_, v___x_976_);
return v___x_978_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1(void){
_start:
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v_todo_981_; 
v___x_979_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0);
v___x_980_ = lean_unsigned_to_nat(0u);
v_todo_981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_todo_981_, 0, v___x_980_);
lean_ctor_set(v_todo_981_, 1, v___x_979_);
return v_todo_981_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2(void){
_start:
{
lean_object* v_todo_982_; lean_object* v___f_983_; 
v_todo_982_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1);
v___f_983_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0___boxed), 8, 1);
lean_closure_set(v___f_983_, 0, v_todo_982_);
return v___f_983_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty(lean_object* v_g_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_){
_start:
{
lean_object* v___f_992_; 
v___f_992_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_g_984_, v___f_992_, v_a_985_, v_a_986_, v_a_987_, v_a_988_, v_a_989_, v_a_990_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___boxed(lean_object* v_g_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_){
_start:
{
lean_object* v_res_1003_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty(v_g_995_, v_a_996_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_);
v_res_1003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1003_, 0, _res.v0);
}
lean_dec(v_a_1001_);
lean_dec_ref(v_a_1000_);
lean_dec(v_a_999_);
lean_dec_ref(v_a_998_);
lean_dec(v_a_997_);
lean_dec_ref(v_a_996_);
return v_res_1003_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0(lean_object* v_00_u03b2_1004_, lean_object* v_m_1005_, lean_object* v_a_1006_){
_start:
{
uint8_t v___x_1007_; 
v___x_1007_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_m_1005_, v_a_1006_);
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___boxed(lean_object* v_00_u03b2_1008_, lean_object* v_m_1009_, lean_object* v_a_1010_){
_start:
{
uint8_t v_res_1011_; lean_object* v_r_1012_; 
v_res_1011_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0(v_00_u03b2_1008_, v_m_1009_, v_a_1010_);
lean_dec(v_a_1010_);
lean_dec_ref(v_m_1009_);
v_r_1012_ = lean_box(v_res_1011_);
return v_r_1012_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5(lean_object* v_00_u03b2_1013_, lean_object* v_m_1014_, lean_object* v_a_1015_){
_start:
{
lean_object* v___x_1016_; 
v___x_1016_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_m_1014_, v_a_1015_);
return v___x_1016_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___boxed(lean_object* v_00_u03b2_1017_, lean_object* v_m_1018_, lean_object* v_a_1019_){
_start:
{
lean_object* v_res_1020_; 
v_res_1020_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5(v_00_u03b2_1017_, v_m_1018_, v_a_1019_);
lean_dec(v_a_1019_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6(lean_object* v_00_u03b2_1021_, lean_object* v_m_1022_, lean_object* v_a_1023_, lean_object* v_b_1024_){
_start:
{
lean_object* v___x_1025_; 
v___x_1025_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_m_1022_, v_a_1023_, v_b_1024_);
return v___x_1025_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0(lean_object* v_00_u03b2_1026_, lean_object* v_a_1027_, lean_object* v_x_1028_){
_start:
{
uint8_t v___x_1029_; 
v___x_1029_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_1027_, v_x_1028_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1030_, lean_object* v_a_1031_, lean_object* v_x_1032_){
_start:
{
uint8_t v_res_1033_; lean_object* v_r_1034_; 
v_res_1033_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0(v_00_u03b2_1030_, v_a_1031_, v_x_1032_);
lean_dec(v_x_1032_);
lean_dec(v_a_1031_);
v_r_1034_ = lean_box(v_res_1033_);
return v_r_1034_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6(lean_object* v_00_u03b2_1035_, lean_object* v_a_1036_, lean_object* v_x_1037_){
_start:
{
lean_object* v___x_1038_; 
v___x_1038_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(v_a_1036_, v_x_1037_);
return v___x_1038_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___boxed(lean_object* v_00_u03b2_1039_, lean_object* v_a_1040_, lean_object* v_x_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6(v_00_u03b2_1039_, v_a_1040_, v_x_1041_);
lean_dec(v_a_1040_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8(lean_object* v_00_u03b2_1043_, lean_object* v_data_1044_){
_start:
{
lean_object* v___x_1045_; 
v___x_1045_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8___redArg(v_data_1044_);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10(lean_object* v_00_u03b2_1046_, lean_object* v_i_1047_, lean_object* v_source_1048_, lean_object* v_target_1049_){
_start:
{
lean_object* v___x_1050_; 
v___x_1050_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10___redArg(v_i_1047_, v_source_1048_, v_target_1049_);
return v___x_1050_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12(lean_object* v_00_u03b2_1051_, lean_object* v_x_1052_, lean_object* v_x_1053_){
_start:
{
lean_object* v___x_1054_; 
v___x_1054_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12___redArg(v_x_1052_, v_x_1053_);
return v___x_1054_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0(lean_object* v_x_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_){
_start:
{
lean_object* v___x_1068_; uint8_t v_tag_1069_; 
v___x_1068_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___closed__0));
v_tag_1069_ = 0;
struct lean_results_1 _res = {v___x_1068_, v_tag_1069_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___boxed(lean_object* v_x_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v_res_1081_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0(v_x_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
v_res_1081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1081_, 0, _res.v0);
}
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
lean_dec(v___y_1071_);
lean_dec_ref(v_x_1070_);
return v_res_1081_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0(size_t v_sz_1082_, size_t v_i_1083_, lean_object* v_bs_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
uint8_t v___x_1095_; 
v___x_1095_ = lean_usize_dec_lt(v_i_1083_, v_sz_1082_);
if (v___x_1095_ == 0)
{
uint8_t v_tag_1096_; 
v_tag_1096_ = 0;
struct lean_results_1 _res = {v_bs_1084_, v_tag_1096_};
return _res;
}
else
{
lean_object* v_v_1097_; lean_object* v_type_1098_; lean_object* v___x_1099_; lean_object* v_bs_x27_1100_; lean_object* v___x_1101_; 
v_v_1097_ = lean_array_uget(v_bs_1084_, v_i_1083_);
v_type_1098_ = lean_ctor_get(v_v_1097_, 1);
v___x_1099_ = lean_unsigned_to_nat(0u);
v_bs_x27_1100_ = lean_array_uset(v_bs_1084_, v_i_1083_, v___x_1099_);
lean_inc_ref(v_type_1098_);
v___x_1101_ = lean_sym_simp(v_type_1098_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
if (lean_ptr_tag(v___x_1101_) == 0)
{
lean_object* v_a_1102_; lean_object* v___y_1103_; uint8_t v___y_1104_; 
v_a_1102_ = lean_ctor_get(v___x_1101_, 0);
lean_inc(v_a_1102_);
lean_dec_ref_known(v___x_1101_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_v_1097_, v_a_1102_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
if (v___y_1104_ == 0)
{
size_t v___x_1105_; size_t v___x_1106_; lean_object* v___x_1107_; 
v___x_1105_ = ((size_t)1ULL);
v___x_1106_ = lean_usize_add(v_i_1083_, v___x_1105_);
v___x_1107_ = lean_array_uset(v_bs_x27_1100_, v_i_1083_, v___y_1103_);
v_i_1083_ = v___x_1106_;
v_bs_1084_ = v___x_1107_;
goto _start;
}
else
{
uint8_t v_tag_1110_; 
lean_dec_ref(v_bs_x27_1100_);
v_tag_1110_ = 1;
struct lean_results_1 _res = {v___y_1103_, v_tag_1110_};
return _res;
}
}
else
{
lean_object* v_a_1111_; uint8_t v_tag_1112_; 
lean_dec_ref(v_bs_x27_1100_);
lean_dec(v_v_1097_);
v_a_1111_ = lean_ctor_get(v___x_1101_, 0);
lean_inc(v_a_1111_);
lean_dec_ref_known(v___x_1101_, 1);
v_tag_1112_ = 1;
struct lean_results_1 _res = {v_a_1111_, v_tag_1112_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0___boxed(lean_object* v_sz_1113_, lean_object* v_i_1114_, lean_object* v_bs_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
size_t v_sz_boxed_1126_; size_t v_i_boxed_1127_; lean_object* v_res_1128_; 
v_sz_boxed_1126_ = lean_unbox_usize(v_sz_1113_);
lean_dec(v_sz_1113_);
v_i_boxed_1127_ = lean_unbox_usize(v_i_1114_);
lean_dec(v_i_1114_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0(v_sz_boxed_1126_, v_i_boxed_1127_, v_bs_1115_, v___y_1116_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_);
v_res_1128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1128_, 0, _res.v0);
}
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1122_);
lean_dec_ref(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec_ref(v___y_1119_);
lean_dec(v___y_1118_);
lean_dec_ref(v___y_1117_);
lean_dec(v___y_1116_);
return v_res_1128_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf(lean_object* v_hyps_1136_, lean_object* v_cfg_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_){
_start:
{
lean_object* v_config_1145_; lean_object* v_maxSteps_1146_; size_t v_sz_1147_; lean_object* v_methods_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; 
v_config_1145_ = lean_ctor_get(v_cfg_1137_, 5);
v_maxSteps_1146_ = lean_ctor_get(v_config_1145_, 1);
v_sz_1147_ = lean_array_size(v_hyps_1136_);
v_methods_1148_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__2));
v___x_1149_ = lean_box_usize(v_sz_1147_);
v___x_1150_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed__const__1));
v___x_1151_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0___boxed), 13, 3);
lean_closure_set(v___x_1151_, 0, v___x_1149_);
lean_closure_set(v___x_1151_, 1, v___x_1150_);
lean_closure_set(v___x_1151_, 2, v_hyps_1136_);
v___x_1152_ = lean_unsigned_to_nat(2u);
lean_inc(v_maxSteps_1146_);
v___x_1153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1153_, 0, v_maxSteps_1146_);
lean_ctor_set(v___x_1153_, 1, v___x_1152_);
return l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_1151_, v_methods_1148_, v___x_1153_, v_a_1138_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_, v_a_1143_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed(lean_object* v_hyps_1156_, lean_object* v_cfg_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_){
_start:
{
lean_object* v_res_1165_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf(v_hyps_1156_, v_cfg_1157_, v_a_1158_, v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_);
v_res_1165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1165_, 0, _res.v0);
}
lean_dec(v_a_1163_);
lean_dec_ref(v_a_1162_);
lean_dec(v_a_1161_);
lean_dec_ref(v_a_1160_);
lean_dec(v_a_1159_);
lean_dec_ref(v_a_1158_);
lean_dec_ref(v_cfg_1157_);
return v_res_1165_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4(void){
_start:
{
lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1173_ = lean_box(0);
v___x_1174_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__3));
v___x_1175_ = l_Lean_mkConst(v___x_1174_, v___x_1173_);
return v___x_1175_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7(void){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; 
v___x_1180_ = lean_box(0);
v___x_1181_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__6));
v___x_1182_ = l_Lean_mkConst(v___x_1181_, v___x_1180_);
return v___x_1182_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne(lean_object* v_worklist_1183_, lean_object* v_acc_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_){
_start:
{
if (!lean_is_scalar(v_worklist_1183_))
{
lean_object* v_head_1193_; lean_object* v_tail_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1247_; 
v_head_1193_ = lean_ctor_get(v_worklist_1183_, 0);
v_tail_1194_ = lean_ctor_get(v_worklist_1183_, 1);
v_isSharedCheck_1247_ = !lean_is_exclusive(v_worklist_1183_);
if (v_isSharedCheck_1247_ == 0)
{
v___x_1196_ = v_worklist_1183_;
v_isShared_1197_ = v_isSharedCheck_1247_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_tail_1194_);
lean_inc(v_head_1193_);
lean_dec(v_worklist_1183_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1247_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___y_1199_; lean_object* v___y_1200_; lean_object* v___y_1201_; lean_object* v___y_1202_; lean_object* v___y_1203_; lean_object* v___y_1204_; lean_object* v_name_1208_; lean_object* v_type_1209_; lean_object* v_value_1210_; lean_object* v_source_1211_; lean_object* v___y_1212_; uint8_t v___y_1213_; 
v_name_1208_ = lean_ctor_get(v_head_1193_, 0);
v_type_1209_ = lean_ctor_get(v_head_1193_, 1);
v_value_1210_ = lean_ctor_get(v_head_1193_, 2);
v_source_1211_ = lean_ctor_get(v_head_1193_, 3);
lean_inc_ref(v_type_1209_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_type_1209_, v_a_1188_);
v___y_1212_ = _res.v0;
v___y_1213_ = _res.v1;
}
if (v___y_1213_ == 0)
{
lean_object* v___x_1214_; uint8_t v___x_1215_; 
v___x_1214_ = l_Lean_Expr_cleanupAnnotations(v___y_1212_);
lean_dec(v___y_1212_);
v___x_1215_ = l_Lean_Expr_isApp(v___x_1214_);
if (v___x_1215_ == 0)
{
lean_dec_ref(v___x_1214_);
lean_del_object(v___x_1196_);
v___y_1199_ = v_a_1185_;
v___y_1200_ = v_a_1186_;
v___y_1201_ = v_a_1187_;
v___y_1202_ = v_a_1188_;
v___y_1203_ = v_a_1189_;
v___y_1204_ = v_a_1190_;
goto v___jp_1198_;
}
else
{
lean_object* v___x_1216_; uint8_t v___x_1217_; 
v___x_1216_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1214_);
v___x_1217_ = l_Lean_Expr_isApp(v___x_1216_);
if (v___x_1217_ == 0)
{
lean_dec_ref(v___x_1216_);
lean_dec_ref(v___x_1214_);
lean_del_object(v___x_1196_);
v___y_1199_ = v_a_1185_;
v___y_1200_ = v_a_1186_;
v___y_1201_ = v_a_1187_;
v___y_1202_ = v_a_1188_;
v___y_1203_ = v_a_1189_;
v___y_1204_ = v_a_1190_;
goto v___jp_1198_;
}
else
{
lean_object* v___x_1218_; lean_object* v___x_1219_; uint8_t v___x_1220_; 
v___x_1218_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1216_);
v___x_1219_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1));
v___x_1220_ = l_Lean_Expr_isConstOf(v___x_1218_, v___x_1219_);
lean_dec_ref(v___x_1218_);
if (v___x_1220_ == 0)
{
lean_dec_ref(v___x_1216_);
lean_dec_ref(v___x_1214_);
lean_del_object(v___x_1196_);
v___y_1199_ = v_a_1185_;
v___y_1200_ = v_a_1186_;
v___y_1201_ = v_a_1187_;
v___y_1202_ = v_a_1188_;
v___y_1203_ = v_a_1189_;
v___y_1204_ = v_a_1190_;
goto v___jp_1198_;
}
else
{
lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1241_; 
lean_inc(v_source_1211_);
lean_inc_ref(v_value_1210_);
lean_inc(v_name_1208_);
v_isSharedCheck_1241_ = !lean_is_exclusive(v_head_1193_);
if (v_isSharedCheck_1241_ == 0)
{
lean_object* v_unused_1242_; lean_object* v_unused_1243_; lean_object* v_unused_1244_; lean_object* v_unused_1245_; 
v_unused_1242_ = lean_ctor_get(v_head_1193_, 3);
lean_dec(v_unused_1242_);
v_unused_1243_ = lean_ctor_get(v_head_1193_, 2);
lean_dec(v_unused_1243_);
v_unused_1244_ = lean_ctor_get(v_head_1193_, 1);
lean_dec(v_unused_1244_);
v_unused_1245_ = lean_ctor_get(v_head_1193_, 0);
lean_dec(v_unused_1245_);
v___x_1222_ = v_head_1193_;
v_isShared_1223_ = v_isSharedCheck_1241_;
goto v_resetjp_1221_;
}
else
{
lean_dec(v_head_1193_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1241_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
lean_object* v_arg_1224_; lean_object* v_arg_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1230_; 
v_arg_1224_ = lean_ctor_get(v___x_1214_, 1);
lean_inc_ref_n(v_arg_1224_, 2);
lean_dec_ref(v___x_1214_);
v_arg_1225_ = lean_ctor_get(v___x_1216_, 1);
lean_inc_ref_n(v_arg_1225_, 3);
lean_dec_ref(v___x_1216_);
v___x_1226_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4);
lean_inc_ref(v_value_1210_);
v___x_1227_ = l_Lean_mkApp3(v___x_1226_, v_arg_1225_, v_arg_1224_, v_value_1210_);
v___x_1228_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1228_, 0, v_source_1211_);
lean_inc_ref(v___x_1228_);
lean_inc(v_name_1208_);
if (v_isShared_1223_ == 0)
{
lean_ctor_set(v___x_1222_, 3, v___x_1228_);
lean_ctor_set(v___x_1222_, 2, v___x_1227_);
lean_ctor_set(v___x_1222_, 1, v_arg_1225_);
v___x_1230_ = v___x_1222_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1240_; 
v_reuseFailAlloc_1240_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1240_, 0, v_name_1208_);
lean_ctor_set(v_reuseFailAlloc_1240_, 1, v_arg_1225_);
lean_ctor_set(v_reuseFailAlloc_1240_, 2, v___x_1227_);
lean_ctor_set(v_reuseFailAlloc_1240_, 3, v___x_1228_);
v___x_1230_ = v_reuseFailAlloc_1240_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1235_; 
v___x_1231_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7);
lean_inc_ref(v_arg_1224_);
v___x_1232_ = l_Lean_mkApp3(v___x_1231_, v_arg_1225_, v_arg_1224_, v_value_1210_);
v___x_1233_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1233_, 0, v_name_1208_);
lean_ctor_set(v___x_1233_, 1, v_arg_1224_);
lean_ctor_set(v___x_1233_, 2, v___x_1232_);
lean_ctor_set(v___x_1233_, 3, v___x_1228_);
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 0, v___x_1233_);
v___x_1235_ = v___x_1196_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v___x_1233_);
lean_ctor_set(v_reuseFailAlloc_1239_, 1, v_tail_1194_);
v___x_1235_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
lean_object* v___x_1236_; 
v___x_1236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1230_);
lean_ctor_set(v___x_1236_, 1, v___x_1235_);
v_worklist_1183_ = v___x_1236_;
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
uint8_t v_tag_1246_; 
lean_del_object(v___x_1196_);
lean_dec(v_tail_1194_);
lean_dec(v_head_1193_);
lean_dec_ref(v_acc_1184_);
v_tag_1246_ = 1;
struct lean_results_1 _res = {v___y_1212_, v_tag_1246_};
return _res;
}
v___jp_1198_:
{
lean_object* v___x_1205_; 
v___x_1205_ = lean_array_push(v_acc_1184_, v_head_1193_);
v_worklist_1183_ = v_tail_1194_;
v_acc_1184_ = v___x_1205_;
v_a_1185_ = v___y_1199_;
v_a_1186_ = v___y_1200_;
v_a_1187_ = v___y_1201_;
v_a_1188_ = v___y_1202_;
v_a_1189_ = v___y_1203_;
v_a_1190_ = v___y_1204_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1192_; 
v_tag_1192_ = 0;
struct lean_results_1 _res = {v_acc_1184_, v_tag_1192_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___boxed(lean_object* v_worklist_1248_, lean_object* v_acc_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_){
_start:
{
lean_object* v_res_1257_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne(v_worklist_1248_, v_acc_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_);
v_res_1257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1257_, 0, _res.v0);
}
lean_dec(v_a_1255_);
lean_dec_ref(v_a_1254_);
lean_dec(v_a_1253_);
lean_dec_ref(v_a_1252_);
lean_dec(v_a_1251_);
lean_dec_ref(v_a_1250_);
return v_res_1257_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0(lean_object* v_as_1260_, size_t v_i_1261_, size_t v_stop_1262_, lean_object* v_b_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_){
_start:
{
uint8_t v___x_1271_; 
v___x_1271_ = lean_usize_dec_eq(v_i_1261_, v_stop_1262_);
if (v___x_1271_ == 0)
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___y_1276_; uint8_t v___y_1277_; 
v___x_1272_ = lean_array_uget_borrowed(v_as_1260_, v_i_1261_);
v___x_1273_ = lean_box(0);
lean_inc(v___x_1272_);
v___x_1274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1272_);
lean_ctor_set(v___x_1274_, 1, v___x_1273_);
v___x_1275_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne(v___x_1274_, v___x_1275_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_);
v___y_1276_ = _res.v0;
v___y_1277_ = _res.v1;
}
if (v___y_1277_ == 0)
{
lean_object* v___x_1278_; size_t v___x_1279_; size_t v___x_1280_; 
v___x_1278_ = l_Array_append___redArg(v_b_1263_, v___y_1276_);
lean_dec(v___y_1276_);
v___x_1279_ = ((size_t)1ULL);
v___x_1280_ = lean_usize_add(v_i_1261_, v___x_1279_);
v_i_1261_ = v___x_1280_;
v_b_1263_ = v___x_1278_;
goto _start;
}
else
{
lean_dec_ref(v_b_1263_);
struct lean_results_1 _res = {v___y_1276_, v___y_1277_};
return _res;
}
}
else
{
uint8_t v_tag_1283_; 
v_tag_1283_ = 0;
struct lean_results_1 _res = {v_b_1263_, v_tag_1283_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___boxed(lean_object* v_as_1284_, lean_object* v_i_1285_, lean_object* v_stop_1286_, lean_object* v_b_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
size_t v_i_boxed_1295_; size_t v_stop_boxed_1296_; lean_object* v_res_1297_; 
v_i_boxed_1295_ = lean_unbox_usize(v_i_1285_);
lean_dec(v_i_1285_);
v_stop_boxed_1296_ = lean_unbox_usize(v_stop_1286_);
lean_dec(v_stop_1286_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0(v_as_1284_, v_i_boxed_1295_, v_stop_boxed_1296_, v_b_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_);
v_res_1297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1297_, 0, _res.v0);
}
lean_dec(v___y_1293_);
lean_dec_ref(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
lean_dec_ref(v_as_1284_);
return v_res_1297_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten(lean_object* v_hyps_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_){
_start:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; uint8_t v___x_1311_; 
v___x_1308_ = lean_unsigned_to_nat(0u);
v___x_1309_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___closed__0));
v___x_1310_ = lean_array_get_size(v_hyps_1300_);
v___x_1311_ = lean_nat_dec_lt(v___x_1308_, v___x_1310_);
if (v___x_1311_ == 0)
{
uint8_t v_tag_1312_; 
v_tag_1312_ = 0;
struct lean_results_1 _res = {v___x_1309_, v_tag_1312_};
return _res;
}
else
{
size_t v___x_1313_; size_t v___x_1314_; 
v___x_1313_ = ((size_t)0ULL);
v___x_1314_ = lean_usize_of_nat(v___x_1310_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0(v_hyps_1300_, v___x_1313_, v___x_1314_, v___x_1309_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___boxed(lean_object* v_hyps_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_){
_start:
{
lean_object* v_res_1325_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten(v_hyps_1317_, v_a_1318_, v_a_1319_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_);
v_res_1325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1325_, 0, _res.v0);
}
lean_dec(v_a_1323_);
lean_dec_ref(v_a_1322_);
lean_dec(v_a_1321_);
lean_dec_ref(v_a_1320_);
lean_dec(v_a_1319_);
lean_dec_ref(v_a_1318_);
lean_dec_ref(v_hyps_1317_);
return v_res_1325_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall(lean_object* v_hyp_1330_, lean_object* v_cfg_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_){
_start:
{
lean_object* v_config_1339_; lean_object* v_maxSteps_1340_; lean_object* v_type_1341_; lean_object* v___x_1342_; lean_object* v_cfg_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___y_1346_; uint8_t v___y_1347_; 
v_config_1339_ = lean_ctor_get(v_cfg_1331_, 5);
v_maxSteps_1340_ = lean_ctor_get(v_config_1339_, 1);
v_type_1341_ = lean_ctor_get(v_hyp_1330_, 1);
v___x_1342_ = lean_unsigned_to_nat(2u);
lean_inc(v_maxSteps_1340_);
v_cfg_1343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cfg_1343_, 0, v_maxSteps_1340_);
lean_ctor_set(v_cfg_1343_, 1, v___x_1342_);
v___x_1344_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__1));
lean_inc_ref(v_type_1341_);
v___x_1345_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_1345_, 0, v_type_1341_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_1345_, v___x_1344_, v_cfg_1343_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
v___y_1346_ = _res.v0;
v___y_1347_ = _res.v1;
}
if (v___y_1347_ == 0)
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_1330_, v___y_1346_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
}
else
{
uint8_t v_tag_1350_; 
lean_dec_ref(v_hyp_1330_);
v_tag_1350_ = 1;
struct lean_results_1 _res = {v___y_1346_, v_tag_1350_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___boxed(lean_object* v_hyp_1351_, lean_object* v_cfg_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_){
_start:
{
lean_object* v_res_1360_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall(v_hyp_1351_, v_cfg_1352_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v_res_1360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1360_, 0, _res.v0);
}
lean_dec(v_a_1358_);
lean_dec_ref(v_a_1357_);
lean_dec(v_a_1356_);
lean_dec_ref(v_a_1355_);
lean_dec(v_a_1354_);
lean_dec_ref(v_a_1353_);
lean_dec_ref(v_cfg_1352_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip(lean_object* v_sk_1361_){
_start:
{
lean_object* v_skFnDecls_1362_; lean_object* v_skFnValues_1363_; lean_object* v_skHypDecls_1364_; lean_object* v_skHypProofs_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; 
v_skFnDecls_1362_ = lean_ctor_get(v_sk_1361_, 0);
v_skFnValues_1363_ = lean_ctor_get(v_sk_1361_, 1);
v_skHypDecls_1364_ = lean_ctor_get(v_sk_1361_, 2);
v_skHypProofs_1365_ = lean_ctor_get(v_sk_1361_, 3);
v___x_1366_ = l_Array_zip___redArg(v_skHypDecls_1364_, v_skHypProofs_1365_);
v___x_1367_ = l_Array_zip___redArg(v_skFnValues_1363_, v___x_1366_);
lean_dec_ref(v___x_1366_);
v___x_1368_ = l_Array_zip___redArg(v_skFnDecls_1362_, v___x_1367_);
lean_dec_ref(v___x_1367_);
return v___x_1368_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip___boxed(lean_object* v_sk_1369_){
_start:
{
lean_object* v_res_1370_; 
v_res_1370_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip(v_sk_1369_);
lean_dec_ref(v_sk_1369_);
return v_res_1370_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg(lean_object* v_f_1372_, lean_object* v_a_1373_){
_start:
{
lean_object* v_universalFVars_1375_; lean_object* v___f_1376_; uint8_t v___x_1377_; uint8_t v_tag_1378_; lean_object* v___x_1379_; 
v_universalFVars_1375_ = lean_ctor_get(v_a_1373_, 0);
v___f_1376_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0));
lean_inc(v_universalFVars_1375_);
v___x_1377_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___f_1376_, v_f_1372_, v_universalFVars_1375_);
v_tag_1378_ = 0;
v___x_1379_ = lean_box(v___x_1377_);
struct lean_results_1 _res = {v___x_1379_, v_tag_1378_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___boxed(lean_object* v_f_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_){
_start:
{
lean_object* v_res_1383_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg(v_f_1380_, v_a_1381_);
v_res_1383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1383_, 0, _res.v0);
}
lean_dec_ref(v_a_1381_);
return v_res_1383_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder(lean_object* v_f_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_){
_start:
{
lean_object* v_universalFVars_1394_; lean_object* v___f_1395_; uint8_t v___x_1396_; uint8_t v_tag_1397_; lean_object* v___x_1398_; 
v_universalFVars_1394_ = lean_ctor_get(v_a_1385_, 0);
v___f_1395_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0));
lean_inc(v_universalFVars_1394_);
v___x_1396_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___f_1395_, v_f_1384_, v_universalFVars_1394_);
v_tag_1397_ = 0;
v___x_1398_ = lean_box(v___x_1396_);
struct lean_results_1 _res = {v___x_1398_, v_tag_1397_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___boxed(lean_object* v_f_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_){
_start:
{
lean_object* v_res_1409_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder(v_f_1399_, v_a_1400_, v_a_1401_, v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_);
v_res_1409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1409_, 0, _res.v0);
}
lean_dec(v_a_1407_);
lean_dec_ref(v_a_1406_);
lean_dec(v_a_1405_);
lean_dec_ref(v_a_1404_);
lean_dec(v_a_1403_);
lean_dec_ref(v_a_1402_);
lean_dec(v_a_1401_);
lean_dec_ref(v_a_1400_);
return v_res_1409_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0(lean_object* v___f_1410_, lean_object* v_a_1411_, lean_object* v_x_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_){
_start:
{
lean_object* v_fst_1423_; lean_object* v_snd_1424_; lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1436_; 
v_fst_1423_ = lean_ctor_get(v___y_1413_, 0);
v_snd_1424_ = lean_ctor_get(v___y_1413_, 1);
v_isSharedCheck_1436_ = !lean_is_exclusive(v___y_1413_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1426_ = v___y_1413_;
v_isShared_1427_ = v_isSharedCheck_1436_;
goto v_resetjp_1425_;
}
else
{
lean_inc(v_snd_1424_);
lean_inc(v_fst_1423_);
lean_dec(v___y_1413_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1436_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1432_; 
lean_inc(v_snd_1424_);
v___x_1428_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_1410_, v_a_1411_, v_snd_1424_, v_fst_1423_);
v___x_1429_ = lean_unsigned_to_nat(1u);
v___x_1430_ = lean_nat_add(v_snd_1424_, v___x_1429_);
lean_dec(v_snd_1424_);
if (v_isShared_1427_ == 0)
{
lean_ctor_set(v___x_1426_, 1, v___x_1430_);
lean_ctor_set(v___x_1426_, 0, v___x_1428_);
v___x_1432_ = v___x_1426_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v___x_1428_);
lean_ctor_set(v_reuseFailAlloc_1435_, 1, v___x_1430_);
v___x_1432_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
lean_object* v___x_1433_; uint8_t v_tag_1434_; 
v___x_1433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1433_, 0, v___x_1432_);
v_tag_1434_ = 0;
struct lean_results_1 _res = {v___x_1433_, v_tag_1434_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0___boxed(lean_object* v___f_1437_, lean_object* v_a_1438_, lean_object* v_x_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v_res_1450_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0(v___f_1437_, v_a_1438_, v_x_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_);
v_res_1450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1450_, 0, _res.v0);
}
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
lean_dec(v___y_1444_);
lean_dec_ref(v___y_1443_);
lean_dec(v___y_1442_);
lean_dec_ref(v___y_1441_);
return v_res_1450_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0(void){
_start:
{
lean_object* v___x_1451_; 
v___x_1451_ = l_instMonadEIO___redArg();
return v___x_1451_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1(void){
_start:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; 
v___x_1452_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0);
v___x_1453_ = l_StateRefT_x27_instMonad___redArg(v___x_1452_);
return v___x_1453_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg(lean_object* v_es_1480_, lean_object* v_x_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_){
_start:
{
lean_object* v___x_1491_; lean_object* v_toApplicative_1492_; lean_object* v_toFunctor_1493_; lean_object* v_toSeq_1494_; lean_object* v_toSeqLeft_1495_; lean_object* v_toSeqRight_1496_; lean_object* v___f_1497_; lean_object* v___f_1498_; lean_object* v___f_1499_; lean_object* v___f_1500_; lean_object* v___x_1501_; lean_object* v___f_1502_; lean_object* v___f_1503_; lean_object* v___f_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v_toApplicative_1508_; lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1564_; 
v___x_1491_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1);
v_toApplicative_1492_ = lean_ctor_get(v___x_1491_, 0);
v_toFunctor_1493_ = lean_ctor_get(v_toApplicative_1492_, 0);
v_toSeq_1494_ = lean_ctor_get(v_toApplicative_1492_, 2);
v_toSeqLeft_1495_ = lean_ctor_get(v_toApplicative_1492_, 3);
v_toSeqRight_1496_ = lean_ctor_get(v_toApplicative_1492_, 4);
v___f_1497_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__2));
v___f_1498_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1493_, 2);
v___f_1499_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1499_, 0, v_toFunctor_1493_);
v___f_1500_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1500_, 0, v_toFunctor_1493_);
v___x_1501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1501_, 0, v___f_1499_);
lean_ctor_set(v___x_1501_, 1, v___f_1500_);
lean_inc(v_toSeqRight_1496_);
v___f_1502_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1502_, 0, v_toSeqRight_1496_);
lean_inc(v_toSeqLeft_1495_);
v___f_1503_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1503_, 0, v_toSeqLeft_1495_);
lean_inc(v_toSeq_1494_);
v___f_1504_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1504_, 0, v_toSeq_1494_);
v___x_1505_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1505_, 0, v___x_1501_);
lean_ctor_set(v___x_1505_, 1, v___f_1497_);
lean_ctor_set(v___x_1505_, 2, v___f_1504_);
lean_ctor_set(v___x_1505_, 3, v___f_1503_);
lean_ctor_set(v___x_1505_, 4, v___f_1502_);
v___x_1506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1506_, 0, v___x_1505_);
lean_ctor_set(v___x_1506_, 1, v___f_1498_);
v___x_1507_ = l_StateRefT_x27_instMonad___redArg(v___x_1506_);
v_toApplicative_1508_ = lean_ctor_get(v___x_1507_, 0);
v_isSharedCheck_1564_ = !lean_is_exclusive(v___x_1507_);
if (v_isSharedCheck_1564_ == 0)
{
lean_object* v_unused_1565_; 
v_unused_1565_ = lean_ctor_get(v___x_1507_, 1);
lean_dec(v_unused_1565_);
v___x_1510_ = v___x_1507_;
v_isShared_1511_ = v_isSharedCheck_1564_;
goto v_resetjp_1509_;
}
else
{
lean_inc(v_toApplicative_1508_);
lean_dec(v___x_1507_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1564_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
lean_object* v_toFunctor_1512_; lean_object* v_toSeq_1513_; lean_object* v_toSeqLeft_1514_; lean_object* v_toSeqRight_1515_; lean_object* v___x_1517_; uint8_t v_isShared_1518_; uint8_t v_isSharedCheck_1562_; 
v_toFunctor_1512_ = lean_ctor_get(v_toApplicative_1508_, 0);
v_toSeq_1513_ = lean_ctor_get(v_toApplicative_1508_, 2);
v_toSeqLeft_1514_ = lean_ctor_get(v_toApplicative_1508_, 3);
v_toSeqRight_1515_ = lean_ctor_get(v_toApplicative_1508_, 4);
v_isSharedCheck_1562_ = !lean_is_exclusive(v_toApplicative_1508_);
if (v_isSharedCheck_1562_ == 0)
{
lean_object* v_unused_1563_; 
v_unused_1563_ = lean_ctor_get(v_toApplicative_1508_, 1);
lean_dec(v_unused_1563_);
v___x_1517_ = v_toApplicative_1508_;
v_isShared_1518_ = v_isSharedCheck_1562_;
goto v_resetjp_1516_;
}
else
{
lean_inc(v_toSeqRight_1515_);
lean_inc(v_toSeqLeft_1514_);
lean_inc(v_toSeq_1513_);
lean_inc(v_toFunctor_1512_);
lean_dec(v_toApplicative_1508_);
v___x_1517_ = lean_box(0);
v_isShared_1518_ = v_isSharedCheck_1562_;
goto v_resetjp_1516_;
}
v_resetjp_1516_:
{
lean_object* v___f_1519_; lean_object* v___f_1520_; lean_object* v___f_1521_; lean_object* v___f_1522_; lean_object* v___x_1523_; lean_object* v___f_1524_; lean_object* v___f_1525_; lean_object* v___f_1526_; lean_object* v___x_1528_; 
v___f_1519_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__4));
v___f_1520_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__5));
lean_inc_ref(v_toFunctor_1512_);
v___f_1521_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1521_, 0, v_toFunctor_1512_);
v___f_1522_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1522_, 0, v_toFunctor_1512_);
v___x_1523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1523_, 0, v___f_1521_);
lean_ctor_set(v___x_1523_, 1, v___f_1522_);
v___f_1524_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1524_, 0, v_toSeqRight_1515_);
v___f_1525_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1525_, 0, v_toSeqLeft_1514_);
v___f_1526_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1526_, 0, v_toSeq_1513_);
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v___f_1524_);
lean_ctor_set(v___x_1517_, 3, v___f_1525_);
lean_ctor_set(v___x_1517_, 2, v___f_1526_);
lean_ctor_set(v___x_1517_, 1, v___f_1519_);
lean_ctor_set(v___x_1517_, 0, v___x_1523_);
v___x_1528_ = v___x_1517_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v___x_1523_);
lean_ctor_set(v_reuseFailAlloc_1561_, 1, v___f_1519_);
lean_ctor_set(v_reuseFailAlloc_1561_, 2, v___f_1526_);
lean_ctor_set(v_reuseFailAlloc_1561_, 3, v___f_1525_);
lean_ctor_set(v_reuseFailAlloc_1561_, 4, v___f_1524_);
v___x_1528_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
lean_object* v___x_1530_; 
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 1, v___f_1520_);
lean_ctor_set(v___x_1510_, 0, v___x_1528_);
v___x_1530_ = v___x_1510_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v___x_1528_);
lean_ctor_set(v_reuseFailAlloc_1560_, 1, v___f_1520_);
v___x_1530_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v_universalFVars_1536_; lean_object* v_depth_1537_; size_t v_sz_1538_; lean_object* v___f_1539_; lean_object* v___f_1540_; size_t v___x_1541_; lean_object* v_fvars_1542_; lean_object* v___x_1543_; size_t v_sz_1544_; lean_object* v___x_2625__overap_1545_; lean_object* v___x_1546_; 
v___x_1531_ = l_StateRefT_x27_instMonad___redArg(v___x_1530_);
v___x_1532_ = l_ReaderT_instMonad___redArg(v___x_1531_);
v___x_1533_ = l_StateRefT_x27_instMonad___redArg(v___x_1532_);
v___x_1534_ = l_ReaderT_instMonad___redArg(v___x_1533_);
v___x_1535_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__15));
v_universalFVars_1536_ = lean_ctor_get(v_a_1482_, 0);
v_depth_1537_ = lean_ctor_get(v_a_1482_, 1);
v_sz_1538_ = lean_array_size(v_es_1480_);
v___f_1539_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__16));
v___f_1540_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__17));
v___x_1541_ = ((size_t)0ULL);
v_fvars_1542_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1535_, v___f_1539_, v_sz_1538_, v___x_1541_, v_es_1480_);
lean_inc(v_depth_1537_);
lean_inc(v_universalFVars_1536_);
v___x_1543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1543_, 0, v_universalFVars_1536_);
lean_ctor_set(v___x_1543_, 1, v_depth_1537_);
v_sz_1544_ = lean_array_size(v_fvars_1542_);
v___x_2625__overap_1545_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1534_, v_fvars_1542_, v___f_1540_, v_sz_1544_, v___x_1541_, v___x_1543_);
lean_inc(v_a_1489_);
lean_inc_ref(v_a_1488_);
lean_inc(v_a_1487_);
lean_inc_ref(v_a_1486_);
lean_inc(v_a_1485_);
lean_inc_ref(v_a_1484_);
lean_inc(v_a_1483_);
lean_inc_ref(v_a_1482_);
v___x_1546_ = lean_apply_9(v___x_2625__overap_1545_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, lean_box(0));
if (lean_ptr_tag(v___x_1546_) == 0)
{
lean_object* v_a_1547_; lean_object* v_fst_1548_; lean_object* v_snd_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1557_; 
v_a_1547_ = lean_ctor_get(v___x_1546_, 0);
lean_inc(v_a_1547_);
lean_dec_ref_known(v___x_1546_, 1);
v_fst_1548_ = lean_ctor_get(v_a_1547_, 0);
v_snd_1549_ = lean_ctor_get(v_a_1547_, 1);
v_isSharedCheck_1557_ = !lean_is_exclusive(v_a_1547_);
if (v_isSharedCheck_1557_ == 0)
{
v___x_1551_ = v_a_1547_;
v_isShared_1552_ = v_isSharedCheck_1557_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_snd_1549_);
lean_inc(v_fst_1548_);
lean_dec(v_a_1547_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1557_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v___x_1554_; 
if (v_isShared_1552_ == 0)
{
v___x_1554_ = v___x_1551_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v_fst_1548_);
lean_ctor_set(v_reuseFailAlloc_1556_, 1, v_snd_1549_);
v___x_1554_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
lean_object* v___x_1555_; 
lean_inc(v_a_1489_);
lean_inc_ref(v_a_1488_);
lean_inc(v_a_1487_);
lean_inc_ref(v_a_1486_);
lean_inc(v_a_1485_);
lean_inc_ref(v_a_1484_);
lean_inc(v_a_1483_);
v___x_1555_ = lean_apply_9(v_x_1481_, v___x_1554_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1555_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1555_);
lean_dec_ref(v___x_1555_);
return _res;
}
}
}
else
{
lean_object* v_a_1558_; uint8_t v_tag_1559_; 
lean_dec_ref(v_x_1481_);
v_a_1558_ = lean_ctor_get(v___x_1546_, 0);
lean_inc(v_a_1558_);
lean_dec_ref_known(v___x_1546_, 1);
v_tag_1559_ = 1;
struct lean_results_1 _res = {v_a_1558_, v_tag_1559_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___boxed(lean_object* v_es_1566_, lean_object* v_x_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_){
_start:
{
lean_object* v_res_1577_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg(v_es_1566_, v_x_1567_, v_a_1568_, v_a_1569_, v_a_1570_, v_a_1571_, v_a_1572_, v_a_1573_, v_a_1574_, v_a_1575_);
v_res_1577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1577_, 0, _res.v0);
}
lean_dec(v_a_1575_);
lean_dec_ref(v_a_1574_);
lean_dec(v_a_1573_);
lean_dec_ref(v_a_1572_);
lean_dec(v_a_1571_);
lean_dec_ref(v_a_1570_);
lean_dec(v_a_1569_);
lean_dec_ref(v_a_1568_);
return v_res_1577_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders(lean_object* v_00_u03b1_1578_, lean_object* v_es_1579_, lean_object* v_x_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_){
_start:
{
lean_object* v___x_1590_; lean_object* v_toApplicative_1591_; lean_object* v_toFunctor_1592_; lean_object* v_toSeq_1593_; lean_object* v_toSeqLeft_1594_; lean_object* v_toSeqRight_1595_; lean_object* v___f_1596_; lean_object* v___f_1597_; lean_object* v___f_1598_; lean_object* v___f_1599_; lean_object* v___x_1600_; lean_object* v___f_1601_; lean_object* v___f_1602_; lean_object* v___f_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v_toApplicative_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1663_; 
v___x_1590_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1);
v_toApplicative_1591_ = lean_ctor_get(v___x_1590_, 0);
v_toFunctor_1592_ = lean_ctor_get(v_toApplicative_1591_, 0);
v_toSeq_1593_ = lean_ctor_get(v_toApplicative_1591_, 2);
v_toSeqLeft_1594_ = lean_ctor_get(v_toApplicative_1591_, 3);
v_toSeqRight_1595_ = lean_ctor_get(v_toApplicative_1591_, 4);
v___f_1596_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__2));
v___f_1597_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1592_, 2);
v___f_1598_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1598_, 0, v_toFunctor_1592_);
v___f_1599_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1599_, 0, v_toFunctor_1592_);
v___x_1600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1600_, 0, v___f_1598_);
lean_ctor_set(v___x_1600_, 1, v___f_1599_);
lean_inc(v_toSeqRight_1595_);
v___f_1601_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1601_, 0, v_toSeqRight_1595_);
lean_inc(v_toSeqLeft_1594_);
v___f_1602_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1602_, 0, v_toSeqLeft_1594_);
lean_inc(v_toSeq_1593_);
v___f_1603_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1603_, 0, v_toSeq_1593_);
v___x_1604_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1604_, 0, v___x_1600_);
lean_ctor_set(v___x_1604_, 1, v___f_1596_);
lean_ctor_set(v___x_1604_, 2, v___f_1603_);
lean_ctor_set(v___x_1604_, 3, v___f_1602_);
lean_ctor_set(v___x_1604_, 4, v___f_1601_);
v___x_1605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1605_, 0, v___x_1604_);
lean_ctor_set(v___x_1605_, 1, v___f_1597_);
v___x_1606_ = l_StateRefT_x27_instMonad___redArg(v___x_1605_);
v_toApplicative_1607_ = lean_ctor_get(v___x_1606_, 0);
v_isSharedCheck_1663_ = !lean_is_exclusive(v___x_1606_);
if (v_isSharedCheck_1663_ == 0)
{
lean_object* v_unused_1664_; 
v_unused_1664_ = lean_ctor_get(v___x_1606_, 1);
lean_dec(v_unused_1664_);
v___x_1609_ = v___x_1606_;
v_isShared_1610_ = v_isSharedCheck_1663_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_toApplicative_1607_);
lean_dec(v___x_1606_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1663_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
lean_object* v_toFunctor_1611_; lean_object* v_toSeq_1612_; lean_object* v_toSeqLeft_1613_; lean_object* v_toSeqRight_1614_; lean_object* v___x_1616_; uint8_t v_isShared_1617_; uint8_t v_isSharedCheck_1661_; 
v_toFunctor_1611_ = lean_ctor_get(v_toApplicative_1607_, 0);
v_toSeq_1612_ = lean_ctor_get(v_toApplicative_1607_, 2);
v_toSeqLeft_1613_ = lean_ctor_get(v_toApplicative_1607_, 3);
v_toSeqRight_1614_ = lean_ctor_get(v_toApplicative_1607_, 4);
v_isSharedCheck_1661_ = !lean_is_exclusive(v_toApplicative_1607_);
if (v_isSharedCheck_1661_ == 0)
{
lean_object* v_unused_1662_; 
v_unused_1662_ = lean_ctor_get(v_toApplicative_1607_, 1);
lean_dec(v_unused_1662_);
v___x_1616_ = v_toApplicative_1607_;
v_isShared_1617_ = v_isSharedCheck_1661_;
goto v_resetjp_1615_;
}
else
{
lean_inc(v_toSeqRight_1614_);
lean_inc(v_toSeqLeft_1613_);
lean_inc(v_toSeq_1612_);
lean_inc(v_toFunctor_1611_);
lean_dec(v_toApplicative_1607_);
v___x_1616_ = lean_box(0);
v_isShared_1617_ = v_isSharedCheck_1661_;
goto v_resetjp_1615_;
}
v_resetjp_1615_:
{
lean_object* v___f_1618_; lean_object* v___f_1619_; lean_object* v___f_1620_; lean_object* v___f_1621_; lean_object* v___x_1622_; lean_object* v___f_1623_; lean_object* v___f_1624_; lean_object* v___f_1625_; lean_object* v___x_1627_; 
v___f_1618_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__4));
v___f_1619_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__5));
lean_inc_ref(v_toFunctor_1611_);
v___f_1620_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1620_, 0, v_toFunctor_1611_);
v___f_1621_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1621_, 0, v_toFunctor_1611_);
v___x_1622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1622_, 0, v___f_1620_);
lean_ctor_set(v___x_1622_, 1, v___f_1621_);
v___f_1623_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1623_, 0, v_toSeqRight_1614_);
v___f_1624_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1624_, 0, v_toSeqLeft_1613_);
v___f_1625_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1625_, 0, v_toSeq_1612_);
if (v_isShared_1617_ == 0)
{
lean_ctor_set(v___x_1616_, 4, v___f_1623_);
lean_ctor_set(v___x_1616_, 3, v___f_1624_);
lean_ctor_set(v___x_1616_, 2, v___f_1625_);
lean_ctor_set(v___x_1616_, 1, v___f_1618_);
lean_ctor_set(v___x_1616_, 0, v___x_1622_);
v___x_1627_ = v___x_1616_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v___x_1622_);
lean_ctor_set(v_reuseFailAlloc_1660_, 1, v___f_1618_);
lean_ctor_set(v_reuseFailAlloc_1660_, 2, v___f_1625_);
lean_ctor_set(v_reuseFailAlloc_1660_, 3, v___f_1624_);
lean_ctor_set(v_reuseFailAlloc_1660_, 4, v___f_1623_);
v___x_1627_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
lean_object* v___x_1629_; 
if (v_isShared_1610_ == 0)
{
lean_ctor_set(v___x_1609_, 1, v___f_1619_);
lean_ctor_set(v___x_1609_, 0, v___x_1627_);
v___x_1629_ = v___x_1609_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v___x_1627_);
lean_ctor_set(v_reuseFailAlloc_1659_, 1, v___f_1619_);
v___x_1629_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v_universalFVars_1635_; lean_object* v_depth_1636_; size_t v_sz_1637_; lean_object* v___f_1638_; lean_object* v___f_1639_; size_t v___x_1640_; lean_object* v_fvars_1641_; lean_object* v___x_1642_; size_t v_sz_1643_; lean_object* v___x_2851__overap_1644_; lean_object* v___x_1645_; 
v___x_1630_ = l_StateRefT_x27_instMonad___redArg(v___x_1629_);
v___x_1631_ = l_ReaderT_instMonad___redArg(v___x_1630_);
v___x_1632_ = l_StateRefT_x27_instMonad___redArg(v___x_1631_);
v___x_1633_ = l_ReaderT_instMonad___redArg(v___x_1632_);
v___x_1634_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__15));
v_universalFVars_1635_ = lean_ctor_get(v_a_1581_, 0);
v_depth_1636_ = lean_ctor_get(v_a_1581_, 1);
v_sz_1637_ = lean_array_size(v_es_1579_);
v___f_1638_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__16));
v___f_1639_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__17));
v___x_1640_ = ((size_t)0ULL);
v_fvars_1641_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1634_, v___f_1638_, v_sz_1637_, v___x_1640_, v_es_1579_);
lean_inc(v_depth_1636_);
lean_inc(v_universalFVars_1635_);
v___x_1642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1642_, 0, v_universalFVars_1635_);
lean_ctor_set(v___x_1642_, 1, v_depth_1636_);
v_sz_1643_ = lean_array_size(v_fvars_1641_);
v___x_2851__overap_1644_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1633_, v_fvars_1641_, v___f_1639_, v_sz_1643_, v___x_1640_, v___x_1642_);
lean_inc(v_a_1588_);
lean_inc_ref(v_a_1587_);
lean_inc(v_a_1586_);
lean_inc_ref(v_a_1585_);
lean_inc(v_a_1584_);
lean_inc_ref(v_a_1583_);
lean_inc(v_a_1582_);
lean_inc_ref(v_a_1581_);
v___x_1645_ = lean_apply_9(v___x_2851__overap_1644_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_, v_a_1587_, v_a_1588_, lean_box(0));
if (lean_ptr_tag(v___x_1645_) == 0)
{
lean_object* v_a_1646_; lean_object* v_fst_1647_; lean_object* v_snd_1648_; lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1656_; 
v_a_1646_ = lean_ctor_get(v___x_1645_, 0);
lean_inc(v_a_1646_);
lean_dec_ref_known(v___x_1645_, 1);
v_fst_1647_ = lean_ctor_get(v_a_1646_, 0);
v_snd_1648_ = lean_ctor_get(v_a_1646_, 1);
v_isSharedCheck_1656_ = !lean_is_exclusive(v_a_1646_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1650_ = v_a_1646_;
v_isShared_1651_ = v_isSharedCheck_1656_;
goto v_resetjp_1649_;
}
else
{
lean_inc(v_snd_1648_);
lean_inc(v_fst_1647_);
lean_dec(v_a_1646_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1656_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
lean_object* v___x_1653_; 
if (v_isShared_1651_ == 0)
{
v___x_1653_ = v___x_1650_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v_fst_1647_);
lean_ctor_set(v_reuseFailAlloc_1655_, 1, v_snd_1648_);
v___x_1653_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
lean_object* v___x_1654_; 
lean_inc(v_a_1588_);
lean_inc_ref(v_a_1587_);
lean_inc(v_a_1586_);
lean_inc_ref(v_a_1585_);
lean_inc(v_a_1584_);
lean_inc_ref(v_a_1583_);
lean_inc(v_a_1582_);
v___x_1654_ = lean_apply_9(v_x_1580_, v___x_1653_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_, v_a_1587_, v_a_1588_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1654_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1654_);
lean_dec_ref(v___x_1654_);
return _res;
}
}
}
else
{
lean_object* v_a_1657_; uint8_t v_tag_1658_; 
lean_dec_ref(v_x_1580_);
v_a_1657_ = lean_ctor_get(v___x_1645_, 0);
lean_inc(v_a_1657_);
lean_dec_ref_known(v___x_1645_, 1);
v_tag_1658_ = 1;
struct lean_results_1 _res = {v_a_1657_, v_tag_1658_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___boxed(lean_object* v_00_u03b1_1665_, lean_object* v_es_1666_, lean_object* v_x_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_){
_start:
{
lean_object* v_res_1677_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders(v_00_u03b1_1665_, v_es_1666_, v_x_1667_, v_a_1668_, v_a_1669_, v_a_1670_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_, v_a_1675_);
v_res_1677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1677_, 0, _res.v0);
}
lean_dec(v_a_1675_);
lean_dec_ref(v_a_1674_);
lean_dec(v_a_1673_);
lean_dec_ref(v_a_1672_);
lean_dec(v_a_1671_);
lean_dec_ref(v_a_1670_);
lean_dec(v_a_1669_);
lean_dec_ref(v_a_1668_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3_spec__4(lean_object* v_msg_1678_){
_start:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1679_ = lean_unsigned_to_nat(0u);
v___x_1680_ = lean_panic_fn_borrowed(v___x_1679_, v_msg_1678_);
return v___x_1680_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3(void){
_start:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1684_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__2));
v___x_1685_ = lean_unsigned_to_nat(13u);
v___x_1686_ = lean_unsigned_to_nat(227u);
v___x_1687_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__1));
v___x_1688_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__0));
v___x_1689_ = l_mkPanicMessageWithDecl(v___x_1688_, v___x_1687_, v___x_1686_, v___x_1685_, v___x_1684_);
return v___x_1689_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(lean_object* v_t_1690_, lean_object* v_k_1691_){
_start:
{
if (!lean_is_scalar(v_t_1690_))
{
lean_object* v_k_1692_; lean_object* v_v_1693_; lean_object* v_l_1694_; lean_object* v_r_1695_; uint8_t v___x_1696_; 
v_k_1692_ = lean_ctor_get(v_t_1690_, 1);
v_v_1693_ = lean_ctor_get(v_t_1690_, 2);
v_l_1694_ = lean_ctor_get(v_t_1690_, 3);
v_r_1695_ = lean_ctor_get(v_t_1690_, 4);
v___x_1696_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1691_, v_k_1692_);
switch(v___x_1696_)
{
case 0:
{
v_t_1690_ = v_l_1694_;
goto _start;
}
case 1:
{
lean_inc(v_v_1693_);
return v_v_1693_;
}
case 2:
{
v_t_1690_ = v_r_1695_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1699_; lean_object* v___x_1700_; 
v___x_1699_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3);
v___x_1700_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3_spec__4(v___x_1699_);
return v___x_1700_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___boxed(lean_object* v_t_1701_, lean_object* v_k_1702_){
_start:
{
lean_object* v_res_1703_; 
v_res_1703_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v_t_1701_, v_k_1702_);
lean_dec(v_k_1702_);
lean_dec(v_t_1701_);
return v_res_1703_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___lam__0(lean_object* v_universalFVars_1704_, lean_object* v_l_1705_, lean_object* v_r_1706_){
_start:
{
lean_object* v___x_1707_; lean_object* v___x_1708_; uint8_t v___x_1709_; 
v___x_1707_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v_universalFVars_1704_, v_l_1705_);
v___x_1708_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v_universalFVars_1704_, v_r_1706_);
v___x_1709_ = lean_nat_dec_lt(v___x_1707_, v___x_1708_);
lean_dec(v___x_1708_);
lean_dec(v___x_1707_);
return v___x_1709_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___lam__0___boxed(lean_object* v_universalFVars_1710_, lean_object* v_l_1711_, lean_object* v_r_1712_){
_start:
{
uint8_t v_res_1713_; lean_object* v_r_1714_; 
v_res_1713_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___lam__0(v_universalFVars_1710_, v_l_1711_, v_r_1712_);
lean_dec(v_r_1712_);
lean_dec(v_l_1711_);
lean_dec(v_universalFVars_1710_);
v_r_1714_ = lean_box(v_res_1713_);
return v_r_1714_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1(size_t v_sz_1715_, size_t v_i_1716_, lean_object* v_bs_1717_){
_start:
{
uint8_t v___x_1718_; 
v___x_1718_ = lean_usize_dec_lt(v_i_1716_, v_sz_1715_);
if (v___x_1718_ == 0)
{
return v_bs_1717_;
}
else
{
lean_object* v_v_1719_; lean_object* v___x_1720_; lean_object* v_bs_x27_1721_; lean_object* v___x_1722_; size_t v___x_1723_; size_t v___x_1724_; lean_object* v___x_1725_; 
v_v_1719_ = lean_array_uget(v_bs_1717_, v_i_1716_);
v___x_1720_ = lean_unsigned_to_nat(0u);
v_bs_x27_1721_ = lean_array_uset(v_bs_1717_, v_i_1716_, v___x_1720_);
v___x_1722_ = l_Lean_mkFVar(v_v_1719_);
v___x_1723_ = ((size_t)1ULL);
v___x_1724_ = lean_usize_add(v_i_1716_, v___x_1723_);
v___x_1725_ = lean_array_uset(v_bs_x27_1721_, v_i_1716_, v___x_1722_);
v_i_1716_ = v___x_1724_;
v_bs_1717_ = v___x_1725_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1___boxed(lean_object* v_sz_1727_, lean_object* v_i_1728_, lean_object* v_bs_1729_){
_start:
{
size_t v_sz_boxed_1730_; size_t v_i_boxed_1731_; lean_object* v_res_1732_; 
v_sz_boxed_1730_ = lean_unbox_usize(v_sz_1727_);
lean_dec(v_sz_1727_);
v_i_boxed_1731_ = lean_unbox_usize(v_i_1728_);
lean_dec(v_i_1728_);
v_res_1732_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1(v_sz_boxed_1730_, v_i_boxed_1731_, v_bs_1729_);
return v_res_1732_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(lean_object* v_k_1733_, lean_object* v_t_1734_){
_start:
{
if (!lean_is_scalar(v_t_1734_))
{
lean_object* v_k_1735_; lean_object* v_l_1736_; lean_object* v_r_1737_; uint8_t v___x_1738_; 
v_k_1735_ = lean_ctor_get(v_t_1734_, 1);
v_l_1736_ = lean_ctor_get(v_t_1734_, 3);
v_r_1737_ = lean_ctor_get(v_t_1734_, 4);
v___x_1738_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1733_, v_k_1735_);
switch(v___x_1738_)
{
case 0:
{
v_t_1734_ = v_l_1736_;
goto _start;
}
case 1:
{
uint8_t v___x_1740_; 
v___x_1740_ = 1;
return v___x_1740_;
}
case 2:
{
v_t_1734_ = v_r_1737_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_1742_; 
v___x_1742_ = 0;
return v___x_1742_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg___boxed(lean_object* v_k_1743_, lean_object* v_t_1744_){
_start:
{
uint8_t v_res_1745_; lean_object* v_r_1746_; 
v_res_1745_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(v_k_1743_, v_t_1744_);
lean_dec(v_t_1744_);
lean_dec(v_k_1743_);
v_r_1746_ = lean_box(v_res_1745_);
return v_r_1746_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(lean_object* v_as_1747_, size_t v_i_1748_, size_t v_stop_1749_, lean_object* v_b_1750_, lean_object* v___y_1751_){
_start:
{
lean_object* v_a_1754_; uint8_t v___x_1759_; 
v___x_1759_ = lean_usize_dec_eq(v_i_1748_, v_stop_1749_);
if (v___x_1759_ == 0)
{
lean_object* v_universalFVars_1760_; lean_object* v___x_1761_; uint8_t v___x_1762_; 
v_universalFVars_1760_ = lean_ctor_get(v___y_1751_, 0);
v___x_1761_ = lean_array_uget_borrowed(v_as_1747_, v_i_1748_);
v___x_1762_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(v___x_1761_, v_universalFVars_1760_);
if (v___x_1762_ == 0)
{
v_a_1754_ = v_b_1750_;
goto v___jp_1753_;
}
else
{
lean_object* v___x_1763_; 
lean_inc(v___x_1761_);
v___x_1763_ = lean_array_push(v_b_1750_, v___x_1761_);
v_a_1754_ = v___x_1763_;
goto v___jp_1753_;
}
}
else
{
uint8_t v_tag_1764_; 
v_tag_1764_ = 0;
struct lean_results_1 _res = {v_b_1750_, v_tag_1764_};
return _res;
}
v___jp_1753_:
{
size_t v___x_1755_; size_t v___x_1756_; 
v___x_1755_ = ((size_t)1ULL);
v___x_1756_ = lean_usize_add(v_i_1748_, v___x_1755_);
v_i_1748_ = v___x_1756_;
v_b_1750_ = v_a_1754_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg___boxed(lean_object* v_as_1765_, lean_object* v_i_1766_, lean_object* v_stop_1767_, lean_object* v_b_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
size_t v_i_boxed_1771_; size_t v_stop_boxed_1772_; lean_object* v_res_1773_; 
v_i_boxed_1771_ = lean_unbox_usize(v_i_1766_);
lean_dec(v_i_1766_);
v_stop_boxed_1772_ = lean_unbox_usize(v_stop_1767_);
lean_dec(v_stop_1767_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(v_as_1765_, v_i_boxed_1771_, v_stop_boxed_1772_, v_b_1768_, v___y_1769_);
v_res_1773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1773_, 0, _res.v0);
}
lean_dec_ref(v___y_1769_);
lean_dec_ref(v_as_1765_);
return v_res_1773_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(lean_object* v___x_1774_, lean_object* v_l_1775_, lean_object* v_r_1776_){
_start:
{
lean_object* v___x_1777_; lean_object* v___x_1778_; uint8_t v___x_1779_; 
v___x_1777_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v___x_1774_, v_l_1775_);
v___x_1778_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v___x_1774_, v_r_1776_);
v___x_1779_ = lean_nat_dec_lt(v___x_1777_, v___x_1778_);
lean_dec(v___x_1778_);
lean_dec(v___x_1777_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0___boxed(lean_object* v___x_1780_, lean_object* v_l_1781_, lean_object* v_r_1782_){
_start:
{
uint8_t v_res_1783_; lean_object* v_r_1784_; 
v_res_1783_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_1780_, v_l_1781_, v_r_1782_);
lean_dec(v_r_1782_);
lean_dec(v_l_1781_);
lean_dec(v___x_1780_);
v_r_1784_ = lean_box(v_res_1783_);
return v_r_1784_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(lean_object* v___x_1785_, lean_object* v_as_1786_, size_t v_lo_1787_, size_t v_hi_1788_, size_t v_i_1789_, size_t v_k_1790_){
_start:
{
uint8_t v___x_1791_; 
v___x_1791_ = lean_usize_dec_lt(v_k_1790_, v_hi_1788_);
if (v___x_1791_ == 0)
{
uint8_t v___x_1792_; 
v___x_1792_ = lean_usize_dec_eq(v_lo_1787_, v_hi_1788_);
if (v___x_1792_ == 0)
{
lean_object* v_as_1793_; uint8_t v___x_1794_; 
v_as_1793_ = lean_array_uswap(v_as_1786_, v_i_1789_, v_hi_1788_);
v___x_1794_ = lean_usize_dec_le(v_hi_1788_, v_i_1789_);
if (v___x_1794_ == 0)
{
lean_object* v___x_1795_; size_t v___x_1796_; size_t v___x_1797_; 
v___x_1795_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___x_1785_, v_as_1793_, v_lo_1787_, v_i_1789_, v_lo_1787_, v_lo_1787_);
v___x_1796_ = ((size_t)1ULL);
v___x_1797_ = lean_usize_add(v_i_1789_, v___x_1796_);
v_as_1786_ = v___x_1795_;
v_lo_1787_ = v___x_1797_;
v_i_1789_ = v___x_1797_;
v_k_1790_ = v___x_1797_;
goto _start;
}
else
{
return v_as_1793_;
}
}
else
{
return v_as_1786_;
}
}
else
{
lean_object* v___y_1800_; uint8_t v___x_1812_; 
v___x_1812_ = lean_usize_dec_eq(v_k_1790_, v_lo_1787_);
if (v___x_1812_ == 0)
{
v___y_1800_ = v_as_1786_;
goto v___jp_1799_;
}
else
{
size_t v___x_1813_; size_t v___x_1814_; size_t v___x_1815_; size_t v_mid_1816_; lean_object* v___y_1818_; lean_object* v___y_1824_; lean_object* v___x_1829_; lean_object* v___x_1830_; uint8_t v___x_1831_; 
v___x_1813_ = lean_usize_sub(v_hi_1788_, v_lo_1787_);
v___x_1814_ = ((size_t)1ULL);
v___x_1815_ = lean_usize_shift_right(v___x_1813_, v___x_1814_);
v_mid_1816_ = lean_usize_add(v_lo_1787_, v___x_1815_);
v___x_1829_ = lean_array_uget_borrowed(v_as_1786_, v_mid_1816_);
v___x_1830_ = lean_array_uget_borrowed(v_as_1786_, v_lo_1787_);
v___x_1831_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_1785_, v___x_1829_, v___x_1830_);
if (v___x_1831_ == 0)
{
v___y_1824_ = v_as_1786_;
goto v___jp_1823_;
}
else
{
lean_object* v___x_1832_; 
v___x_1832_ = lean_array_uswap(v_as_1786_, v_lo_1787_, v_mid_1816_);
v___y_1824_ = v___x_1832_;
goto v___jp_1823_;
}
v___jp_1817_:
{
lean_object* v___x_1819_; lean_object* v___x_1820_; uint8_t v___x_1821_; 
v___x_1819_ = lean_array_uget_borrowed(v___y_1818_, v_mid_1816_);
v___x_1820_ = lean_array_uget_borrowed(v___y_1818_, v_hi_1788_);
v___x_1821_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_1785_, v___x_1819_, v___x_1820_);
if (v___x_1821_ == 0)
{
v___y_1800_ = v___y_1818_;
goto v___jp_1799_;
}
else
{
lean_object* v___x_1822_; 
v___x_1822_ = lean_array_uswap(v___y_1818_, v_mid_1816_, v_hi_1788_);
v___y_1800_ = v___x_1822_;
goto v___jp_1799_;
}
}
v___jp_1823_:
{
lean_object* v___x_1825_; lean_object* v___x_1826_; uint8_t v___x_1827_; 
v___x_1825_ = lean_array_uget_borrowed(v___y_1824_, v_hi_1788_);
v___x_1826_ = lean_array_uget_borrowed(v___y_1824_, v_lo_1787_);
v___x_1827_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_1785_, v___x_1825_, v___x_1826_);
if (v___x_1827_ == 0)
{
v___y_1818_ = v___y_1824_;
goto v___jp_1817_;
}
else
{
lean_object* v___x_1828_; 
v___x_1828_ = lean_array_uswap(v___y_1824_, v_lo_1787_, v_hi_1788_);
v___y_1818_ = v___x_1828_;
goto v___jp_1817_;
}
}
}
v___jp_1799_:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; uint8_t v___x_1803_; 
v___x_1801_ = lean_array_uget_borrowed(v___y_1800_, v_k_1790_);
v___x_1802_ = lean_array_uget_borrowed(v___y_1800_, v_hi_1788_);
v___x_1803_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_1785_, v___x_1801_, v___x_1802_);
if (v___x_1803_ == 0)
{
size_t v___x_1804_; size_t v___x_1805_; 
v___x_1804_ = ((size_t)1ULL);
v___x_1805_ = lean_usize_add(v_k_1790_, v___x_1804_);
v_as_1786_ = v___y_1800_;
v_k_1790_ = v___x_1805_;
goto _start;
}
else
{
lean_object* v___x_1807_; size_t v___x_1808_; size_t v___x_1809_; size_t v___x_1810_; 
v___x_1807_ = lean_array_uswap(v___y_1800_, v_i_1789_, v_k_1790_);
v___x_1808_ = ((size_t)1ULL);
v___x_1809_ = lean_usize_add(v_i_1789_, v___x_1808_);
v___x_1810_ = lean_usize_add(v_k_1790_, v___x_1808_);
v_as_1786_ = v___x_1807_;
v_i_1789_ = v___x_1809_;
v_k_1790_ = v___x_1810_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___boxed(lean_object* v___x_1833_, lean_object* v_as_1834_, lean_object* v_lo_1835_, lean_object* v_hi_1836_, lean_object* v_i_1837_, lean_object* v_k_1838_){
_start:
{
size_t v_lo_boxed_1839_; size_t v_hi_boxed_1840_; size_t v_i_boxed_1841_; size_t v_k_boxed_1842_; lean_object* v_res_1843_; 
v_lo_boxed_1839_ = lean_unbox_usize(v_lo_1835_);
lean_dec(v_lo_1835_);
v_hi_boxed_1840_ = lean_unbox_usize(v_hi_1836_);
lean_dec(v_hi_1836_);
v_i_boxed_1841_ = lean_unbox_usize(v_i_1837_);
lean_dec(v_i_1837_);
v_k_boxed_1842_ = lean_unbox_usize(v_k_1838_);
lean_dec(v_k_1838_);
v_res_1843_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___x_1833_, v_as_1834_, v_lo_boxed_1839_, v_hi_boxed_1840_, v_i_boxed_1841_, v_k_boxed_1842_);
lean_dec(v___x_1833_);
return v_res_1843_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(lean_object* v___y_1844_){
_start:
{
lean_object* v___x_1846_; lean_object* v_ngen_1847_; lean_object* v_namePrefix_1848_; lean_object* v_idx_1849_; lean_object* v___x_1851_; uint8_t v_isShared_1852_; uint8_t v_isSharedCheck_1879_; 
v___x_1846_ = lean_st_ref_get(v___y_1844_);
v_ngen_1847_ = lean_ctor_get(v___x_1846_, 2);
lean_inc_ref(v_ngen_1847_);
lean_dec(v___x_1846_);
v_namePrefix_1848_ = lean_ctor_get(v_ngen_1847_, 0);
v_idx_1849_ = lean_ctor_get(v_ngen_1847_, 1);
v_isSharedCheck_1879_ = !lean_is_exclusive(v_ngen_1847_);
if (v_isSharedCheck_1879_ == 0)
{
v___x_1851_ = v_ngen_1847_;
v_isShared_1852_ = v_isSharedCheck_1879_;
goto v_resetjp_1850_;
}
else
{
lean_inc(v_idx_1849_);
lean_inc(v_namePrefix_1848_);
lean_dec(v_ngen_1847_);
v___x_1851_ = lean_box(0);
v_isShared_1852_ = v_isSharedCheck_1879_;
goto v_resetjp_1850_;
}
v_resetjp_1850_:
{
lean_object* v_r_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1857_; 
lean_inc(v_idx_1849_);
lean_inc(v_namePrefix_1848_);
v_r_1853_ = l_Lean_Name_num___override(v_namePrefix_1848_, v_idx_1849_);
v___x_1854_ = lean_unsigned_to_nat(1u);
v___x_1855_ = lean_nat_add(v_idx_1849_, v___x_1854_);
lean_dec(v_idx_1849_);
if (v_isShared_1852_ == 0)
{
lean_ctor_set(v___x_1851_, 1, v___x_1855_);
v___x_1857_ = v___x_1851_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v_namePrefix_1848_);
lean_ctor_set(v_reuseFailAlloc_1878_, 1, v___x_1855_);
v___x_1857_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
lean_object* v___x_1858_; lean_object* v_env_1859_; lean_object* v_nextMacroScope_1860_; lean_object* v_auxDeclNGen_1861_; lean_object* v_traceState_1862_; lean_object* v_cache_1863_; lean_object* v_recordedDeps_1864_; lean_object* v_messages_1865_; lean_object* v_infoState_1866_; lean_object* v_snapshotTasks_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1876_; 
v___x_1858_ = lean_st_ref_take(v___y_1844_);
v_env_1859_ = lean_ctor_get(v___x_1858_, 0);
v_nextMacroScope_1860_ = lean_ctor_get(v___x_1858_, 1);
v_auxDeclNGen_1861_ = lean_ctor_get(v___x_1858_, 3);
v_traceState_1862_ = lean_ctor_get(v___x_1858_, 4);
v_cache_1863_ = lean_ctor_get(v___x_1858_, 5);
v_recordedDeps_1864_ = lean_ctor_get(v___x_1858_, 6);
v_messages_1865_ = lean_ctor_get(v___x_1858_, 7);
v_infoState_1866_ = lean_ctor_get(v___x_1858_, 8);
v_snapshotTasks_1867_ = lean_ctor_get(v___x_1858_, 9);
v_isSharedCheck_1876_ = !lean_is_exclusive(v___x_1858_);
if (v_isSharedCheck_1876_ == 0)
{
lean_object* v_unused_1877_; 
v_unused_1877_ = lean_ctor_get(v___x_1858_, 2);
lean_dec(v_unused_1877_);
v___x_1869_ = v___x_1858_;
v_isShared_1870_ = v_isSharedCheck_1876_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_snapshotTasks_1867_);
lean_inc(v_infoState_1866_);
lean_inc(v_messages_1865_);
lean_inc(v_recordedDeps_1864_);
lean_inc(v_cache_1863_);
lean_inc(v_traceState_1862_);
lean_inc(v_auxDeclNGen_1861_);
lean_inc(v_nextMacroScope_1860_);
lean_inc(v_env_1859_);
lean_dec(v___x_1858_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1876_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1872_; 
if (v_isShared_1870_ == 0)
{
lean_ctor_set(v___x_1869_, 2, v___x_1857_);
v___x_1872_ = v___x_1869_;
goto v_reusejp_1871_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v_env_1859_);
lean_ctor_set(v_reuseFailAlloc_1875_, 1, v_nextMacroScope_1860_);
lean_ctor_set(v_reuseFailAlloc_1875_, 2, v___x_1857_);
lean_ctor_set(v_reuseFailAlloc_1875_, 3, v_auxDeclNGen_1861_);
lean_ctor_set(v_reuseFailAlloc_1875_, 4, v_traceState_1862_);
lean_ctor_set(v_reuseFailAlloc_1875_, 5, v_cache_1863_);
lean_ctor_set(v_reuseFailAlloc_1875_, 6, v_recordedDeps_1864_);
lean_ctor_set(v_reuseFailAlloc_1875_, 7, v_messages_1865_);
lean_ctor_set(v_reuseFailAlloc_1875_, 8, v_infoState_1866_);
lean_ctor_set(v_reuseFailAlloc_1875_, 9, v_snapshotTasks_1867_);
v___x_1872_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1871_;
}
v_reusejp_1871_:
{
lean_object* v___x_1873_; uint8_t v_tag_1874_; 
v___x_1873_ = lean_st_ref_put(v___y_1844_, v___x_1872_);
v_tag_1874_ = 0;
struct lean_results_1 _res = {v_r_1853_, v_tag_1874_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg___boxed(lean_object* v___y_1880_, lean_object* v___y_1881_){
_start:
{
lean_object* v_res_1882_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(v___y_1880_);
v_res_1882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1882_, 0, _res.v0);
}
lean_dec(v___y_1880_);
return v_res_1882_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_){
_start:
{
lean_object* v___y_1892_; uint8_t v___y_1893_; uint8_t v_tag_1894_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(v___y_1890_);
v___y_1892_ = _res.v0;
v___y_1893_ = _res.v1;
}
v_tag_1894_ = 0;
struct lean_results_1 _res = {v___y_1892_, v_tag_1894_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2___boxed(lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_){
_start:
{
lean_object* v_res_1904_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_);
v_res_1904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1904_, 0, _res.v0);
}
lean_dec(v___y_1902_);
lean_dec_ref(v___y_1901_);
lean_dec(v___y_1900_);
lean_dec_ref(v___y_1899_);
lean_dec(v___y_1898_);
lean_dec_ref(v___y_1897_);
lean_dec(v___y_1896_);
lean_dec_ref(v___y_1895_);
return v_res_1904_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7(void){
_start:
{
lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
v___x_1917_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__6));
v___x_1918_ = lean_box(1);
v___x_1919_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_1918_, v___x_1917_);
return v___x_1919_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn(lean_object* v_lvl_1920_, lean_object* v_exType_1921_, lean_object* v_binderName_x3f_1922_, lean_object* v_eps_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_){
_start:
{
lean_object* v___x_1933_; lean_object* v___y_1935_; lean_object* v___y_1936_; uint8_t v___y_1937_; lean_object* v___y_1938_; lean_object* v___y_1939_; lean_object* v___y_1940_; uint8_t v___y_1941_; uint8_t v___y_1942_; lean_object* v___y_1943_; lean_object* v___y_1990_; lean_object* v___y_1991_; lean_object* v___y_2010_; lean_object* v___y_2011_; lean_object* v___y_2012_; lean_object* v___y_2013_; lean_object* v___y_2014_; lean_object* v___y_2015_; lean_object* v___y_2016_; lean_object* v___y_2025_; lean_object* v___y_2026_; lean_object* v___y_2027_; lean_object* v___y_2028_; lean_object* v___y_2029_; lean_object* v___y_2030_; lean_object* v___y_2031_; lean_object* v_a_2034_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___y_2045_; uint8_t v___y_2046_; 
v___x_1933_ = lean_unsigned_to_nat(0u);
v___x_2042_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__6));
v___x_2043_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7);
v___x_2044_ = lean_st_mk_ref(v___x_2043_);
lean_inc_ref(v_eps_1923_);
{
struct lean_results_1 _res = l_Lean_Expr_collectFVars(v_eps_1923_, v___x_2044_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
v___y_2045_ = _res.v0;
v___y_2046_ = _res.v1;
}
if (v___y_2046_ == 0)
{
lean_object* v___x_2047_; lean_object* v_fvarIds_2048_; lean_object* v___x_2049_; uint8_t v___x_2050_; 
lean_dec(v___y_2045_);
v___x_2047_ = lean_st_ref_get(v___x_2044_);
lean_dec(v___x_2044_);
v_fvarIds_2048_ = lean_ctor_get(v___x_2047_, 2);
lean_inc_ref(v_fvarIds_2048_);
lean_dec(v___x_2047_);
v___x_2049_ = lean_array_get_size(v_fvarIds_2048_);
v___x_2050_ = lean_nat_dec_lt(v___x_1933_, v___x_2049_);
if (v___x_2050_ == 0)
{
lean_dec_ref(v_fvarIds_2048_);
v_a_2034_ = v___x_2042_;
goto v___jp_2033_;
}
else
{
size_t v___x_2051_; size_t v___x_2052_; lean_object* v___y_2053_; uint8_t v___y_2054_; 
v___x_2051_ = ((size_t)0ULL);
v___x_2052_ = lean_usize_of_nat(v___x_2049_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(v_fvarIds_2048_, v___x_2051_, v___x_2052_, v___x_2042_, v_a_1924_);
v___y_2053_ = _res.v0;
v___y_2054_ = _res.v1;
}
lean_dec_ref(v_fvarIds_2048_);
if (v___y_2054_ == 0)
{
v_a_2034_ = v___y_2053_;
goto v___jp_2033_;
}
else
{
uint8_t v_tag_2055_; 
lean_dec_ref(v_eps_1923_);
lean_dec(v_binderName_x3f_1922_);
lean_dec_ref(v_exType_1921_);
lean_dec(v_lvl_1920_);
v_tag_2055_ = 1;
struct lean_results_1 _res = {v___y_2053_, v_tag_2055_};
return _res;
}
}
}
else
{
uint8_t v_tag_2056_; 
lean_dec(v___x_2044_);
lean_dec_ref(v_eps_1923_);
lean_dec(v_binderName_x3f_1922_);
lean_dec_ref(v_exType_1921_);
lean_dec(v_lvl_1920_);
v_tag_2056_ = 1;
struct lean_results_1 _res = {v___y_2045_, v_tag_2056_};
return _res;
}
v___jp_1934_:
{
uint8_t v___x_1944_; uint8_t v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___y_1949_; uint8_t v___y_1950_; 
v___x_1944_ = 0;
v___x_1945_ = 0;
lean_inc(v___y_1939_);
v___x_1946_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1946_, 0, v___x_1933_);
lean_ctor_set(v___x_1946_, 1, v___y_1939_);
lean_ctor_set(v___x_1946_, 2, v___y_1943_);
lean_ctor_set(v___x_1946_, 3, v___y_1938_);
lean_ctor_set_uint8(v___x_1946_, sizeof(void*)*4, v___x_1944_);
lean_ctor_set_uint8(v___x_1946_, sizeof(void*)*4 + 1, v___x_1945_);
v___x_1947_ = l_Lean_mkFVar(v___y_1939_);
v___x_1948_ = l_Lean_mkAppN(v___x_1947_, v___y_1935_);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
if (v___y_1950_ == 0)
{
lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___y_1956_; uint8_t v___y_1957_; 
v___x_1951_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__1));
v___x_1952_ = lean_box(0);
v___x_1953_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1953_, 0, v_lvl_1920_);
lean_ctor_set(v___x_1953_, 1, v___x_1952_);
lean_inc_ref(v___x_1953_);
v___x_1954_ = l_Lean_mkConst(v___x_1951_, v___x_1953_);
lean_inc_ref(v___x_1948_);
lean_inc_ref(v_eps_1923_);
lean_inc_ref(v_exType_1921_);
v___x_1955_ = l_Lean_mkApp3(v___x_1954_, v_exType_1921_, v_eps_1923_, v___x_1948_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___y_1935_, v___x_1955_, v___y_1941_, v___y_1942_, v___y_1942_, v___y_1937_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
v___y_1956_ = _res.v0;
v___y_1957_ = _res.v1;
}
if (v___y_1957_ == 0)
{
lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___y_1963_; uint8_t v___y_1964_; 
v___x_1958_ = lean_box(0);
lean_inc(v___y_1949_);
v___x_1959_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1959_, 0, v___y_1940_);
lean_ctor_set(v___x_1959_, 1, v___y_1949_);
lean_ctor_set(v___x_1959_, 2, v___x_1958_);
lean_ctor_set(v___x_1959_, 3, v___y_1956_);
lean_ctor_set_uint8(v___x_1959_, sizeof(void*)*4, v___x_1944_);
lean_ctor_set_uint8(v___x_1959_, sizeof(void*)*4 + 1, v___x_1945_);
v___x_1960_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__3));
v___x_1961_ = l_Lean_mkConst(v___x_1960_, v___x_1953_);
v___x_1962_ = l_Lean_mkAppB(v___x_1961_, v_exType_1921_, v_eps_1923_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___y_1935_, v___x_1962_, v___y_1941_, v___y_1942_, v___y_1941_, v___y_1942_, v___y_1937_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
v___y_1963_ = _res.v0;
v___y_1964_ = _res.v1;
}
if (v___y_1964_ == 0)
{
lean_object* v___x_1965_; lean_object* v_skFnDecls_1966_; lean_object* v_skFnValues_1967_; lean_object* v_skHypDecls_1968_; lean_object* v_skHypProofs_1969_; lean_object* v___x_1971_; uint8_t v_isShared_1972_; uint8_t v_isSharedCheck_1985_; 
v___x_1965_ = lean_st_ref_take(v_a_1925_);
v_skFnDecls_1966_ = lean_ctor_get(v___x_1965_, 0);
v_skFnValues_1967_ = lean_ctor_get(v___x_1965_, 1);
v_skHypDecls_1968_ = lean_ctor_get(v___x_1965_, 2);
v_skHypProofs_1969_ = lean_ctor_get(v___x_1965_, 3);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1965_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1971_ = v___x_1965_;
v_isShared_1972_ = v_isSharedCheck_1985_;
goto v_resetjp_1970_;
}
else
{
lean_inc(v_skHypProofs_1969_);
lean_inc(v_skHypDecls_1968_);
lean_inc(v_skFnValues_1967_);
lean_inc(v_skFnDecls_1966_);
lean_dec(v___x_1965_);
v___x_1971_ = lean_box(0);
v_isShared_1972_ = v_isSharedCheck_1985_;
goto v_resetjp_1970_;
}
v_resetjp_1970_:
{
lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1978_; 
v___x_1973_ = lean_array_push(v_skFnDecls_1966_, v___x_1946_);
v___x_1974_ = lean_array_push(v_skFnValues_1967_, v___y_1936_);
v___x_1975_ = lean_array_push(v_skHypDecls_1968_, v___x_1959_);
v___x_1976_ = lean_array_push(v_skHypProofs_1969_, v___y_1963_);
if (v_isShared_1972_ == 0)
{
lean_ctor_set(v___x_1971_, 3, v___x_1976_);
lean_ctor_set(v___x_1971_, 2, v___x_1975_);
lean_ctor_set(v___x_1971_, 1, v___x_1974_);
lean_ctor_set(v___x_1971_, 0, v___x_1973_);
v___x_1978_ = v___x_1971_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v___x_1973_);
lean_ctor_set(v_reuseFailAlloc_1984_, 1, v___x_1974_);
lean_ctor_set(v_reuseFailAlloc_1984_, 2, v___x_1975_);
lean_ctor_set(v_reuseFailAlloc_1984_, 3, v___x_1976_);
v___x_1978_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; uint8_t v_tag_1983_; 
v___x_1979_ = lean_st_ref_put(v_a_1925_, v___x_1978_);
v___x_1980_ = l_Lean_mkFVar(v___y_1949_);
v___x_1981_ = l_Lean_mkAppN(v___x_1980_, v___y_1935_);
lean_dec_ref(v___y_1935_);
v___x_1982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1982_, 0, v___x_1948_);
lean_ctor_set(v___x_1982_, 1, v___x_1981_);
v_tag_1983_ = 0;
struct lean_results_1 _res = {v___x_1982_, v_tag_1983_};
return _res;
}
}
}
else
{
uint8_t v_tag_1986_; 
lean_dec_ref_known(v___x_1959_, 4);
lean_dec(v___y_1949_);
lean_dec_ref(v___x_1948_);
lean_dec_ref_known(v___x_1946_, 4);
lean_dec_ref(v___y_1936_);
lean_dec_ref(v___y_1935_);
v_tag_1986_ = 1;
struct lean_results_1 _res = {v___y_1963_, v_tag_1986_};
return _res;
}
}
else
{
uint8_t v_tag_1987_; 
lean_dec_ref_known(v___x_1953_, 2);
lean_dec(v___y_1949_);
lean_dec_ref(v___x_1948_);
lean_dec_ref_known(v___x_1946_, 4);
lean_dec(v___y_1940_);
lean_dec_ref(v___y_1936_);
lean_dec_ref(v___y_1935_);
lean_dec_ref(v_eps_1923_);
lean_dec_ref(v_exType_1921_);
v_tag_1987_ = 1;
struct lean_results_1 _res = {v___y_1956_, v_tag_1987_};
return _res;
}
}
else
{
uint8_t v_tag_1988_; 
lean_dec_ref(v___x_1948_);
lean_dec_ref_known(v___x_1946_, 4);
lean_dec(v___y_1940_);
lean_dec_ref(v___y_1936_);
lean_dec_ref(v___y_1935_);
lean_dec_ref(v_eps_1923_);
lean_dec_ref(v_exType_1921_);
lean_dec(v_lvl_1920_);
v_tag_1988_ = 1;
struct lean_results_1 _res = {v___y_1949_, v_tag_1988_};
return _res;
}
}
v___jp_1989_:
{
size_t v_sz_1992_; size_t v___x_1993_; lean_object* v___x_1994_; uint8_t v___x_1995_; uint8_t v___x_1996_; uint8_t v___x_1997_; lean_object* v___y_1998_; uint8_t v___y_1999_; 
v_sz_1992_ = lean_array_size(v___y_1991_);
v___x_1993_ = ((size_t)0ULL);
v___x_1994_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1(v_sz_1992_, v___x_1993_, v___y_1991_);
v___x_1995_ = 0;
v___x_1996_ = 1;
v___x_1997_ = 1;
lean_inc_ref(v_eps_1923_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1994_, v_eps_1923_, v___x_1995_, v___x_1996_, v___x_1995_, v___x_1996_, v___x_1997_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
v___y_1998_ = _res.v0;
v___y_1999_ = _res.v1;
}
if (v___y_1999_ == 0)
{
lean_object* v___y_2000_; uint8_t v___y_2001_; 
lean_inc_ref(v_exType_1921_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_1994_, v_exType_1921_, v___x_1995_, v___x_1996_, v___x_1996_, v___x_1997_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
v___y_2000_ = _res.v0;
v___y_2001_ = _res.v1;
}
if (v___y_2001_ == 0)
{
lean_object* v___y_2002_; uint8_t v___y_2003_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
v___y_2002_ = _res.v0;
v___y_2003_ = _res.v1;
}
if (v___y_2003_ == 0)
{
if (!lean_is_scalar(v_binderName_x3f_1922_))
{
lean_object* v_val_2005_; 
v_val_2005_ = lean_ctor_get(v_binderName_x3f_1922_, 0);
lean_inc(v_val_2005_);
lean_dec_ref_known(v_binderName_x3f_1922_, 1);
v___y_1935_ = v___x_1994_;
v___y_1936_ = v___y_1998_;
v___y_1937_ = v___x_1997_;
v___y_1938_ = v___y_2000_;
v___y_1939_ = v___y_2002_;
v___y_1940_ = v___y_1990_;
v___y_1941_ = v___x_1995_;
v___y_1942_ = v___x_1996_;
v___y_1943_ = v_val_2005_;
goto v___jp_1934_;
}
else
{
lean_object* v___x_2004_; 
v___x_2004_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__5));
v___y_1935_ = v___x_1994_;
v___y_1936_ = v___y_1998_;
v___y_1937_ = v___x_1997_;
v___y_1938_ = v___y_2000_;
v___y_1939_ = v___y_2002_;
v___y_1940_ = v___y_1990_;
v___y_1941_ = v___x_1995_;
v___y_1942_ = v___x_1996_;
v___y_1943_ = v___x_2004_;
goto v___jp_1934_;
}
}
else
{
uint8_t v_tag_2006_; 
lean_dec(v___y_2000_);
lean_dec(v___y_1998_);
lean_dec_ref(v___x_1994_);
lean_dec(v___y_1990_);
lean_dec_ref(v_eps_1923_);
lean_dec(v_binderName_x3f_1922_);
lean_dec_ref(v_exType_1921_);
lean_dec(v_lvl_1920_);
v_tag_2006_ = 1;
struct lean_results_1 _res = {v___y_2002_, v_tag_2006_};
return _res;
}
}
else
{
uint8_t v_tag_2007_; 
lean_dec(v___y_1998_);
lean_dec_ref(v___x_1994_);
lean_dec(v___y_1990_);
lean_dec_ref(v_eps_1923_);
lean_dec(v_binderName_x3f_1922_);
lean_dec_ref(v_exType_1921_);
lean_dec(v_lvl_1920_);
v_tag_2007_ = 1;
struct lean_results_1 _res = {v___y_2000_, v_tag_2007_};
return _res;
}
}
else
{
uint8_t v_tag_2008_; 
lean_dec_ref(v___x_1994_);
lean_dec(v___y_1990_);
lean_dec_ref(v_eps_1923_);
lean_dec(v_binderName_x3f_1922_);
lean_dec_ref(v_exType_1921_);
lean_dec(v_lvl_1920_);
v_tag_2008_ = 1;
struct lean_results_1 _res = {v___y_1998_, v_tag_2008_};
return _res;
}
}
v___jp_2009_:
{
size_t v___x_2017_; lean_object* v___x_2018_; uint8_t v___x_2019_; 
v___x_2017_ = lean_usize_of_nat(v___y_2015_);
v___x_2018_ = lean_usize_to_nat(v___x_2017_);
v___x_2019_ = lean_nat_dec_eq(v___x_2018_, v___y_2015_);
lean_dec(v___x_2018_);
if (v___x_2019_ == 0)
{
lean_object* v___x_2020_; 
lean_dec(v___y_2011_);
v___x_2020_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_2013_, v___y_2015_, v___y_2012_, v___y_2010_, v___y_2016_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2016_);
lean_dec(v___y_2015_);
v___y_1990_ = v___y_2014_;
v___y_1991_ = v___x_2020_;
goto v___jp_1989_;
}
else
{
size_t v_lo_2021_; size_t v_hi_2022_; lean_object* v___x_2023_; 
lean_dec(v___y_2015_);
lean_dec_ref(v___y_2013_);
v_lo_2021_ = lean_usize_of_nat(v___y_2010_);
lean_dec(v___y_2010_);
v_hi_2022_ = lean_usize_of_nat(v___y_2016_);
lean_dec(v___y_2016_);
v___x_2023_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___y_2011_, v___y_2012_, v_lo_2021_, v_hi_2022_, v_lo_2021_, v_lo_2021_);
lean_dec(v___y_2011_);
v___y_1990_ = v___y_2014_;
v___y_1991_ = v___x_2023_;
goto v___jp_1989_;
}
}
v___jp_2024_:
{
uint8_t v___x_2032_; 
v___x_2032_ = lean_nat_dec_le(v___y_2031_, v___y_2027_);
if (v___x_2032_ == 0)
{
lean_dec(v___y_2027_);
lean_inc(v___y_2031_);
v___y_2010_ = v___y_2031_;
v___y_2011_ = v___y_2025_;
v___y_2012_ = v___y_2026_;
v___y_2013_ = v___y_2028_;
v___y_2014_ = v___y_2030_;
v___y_2015_ = v___y_2029_;
v___y_2016_ = v___y_2031_;
goto v___jp_2009_;
}
else
{
v___y_2010_ = v___y_2031_;
v___y_2011_ = v___y_2025_;
v___y_2012_ = v___y_2026_;
v___y_2013_ = v___y_2028_;
v___y_2014_ = v___y_2030_;
v___y_2015_ = v___y_2029_;
v___y_2016_ = v___y_2027_;
goto v___jp_2009_;
}
}
v___jp_2033_:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; uint8_t v___x_2037_; 
v___x_2035_ = lean_unsigned_to_nat(1u);
v___x_2036_ = lean_array_get_size(v_a_2034_);
v___x_2037_ = lean_nat_dec_eq(v___x_2036_, v___x_1933_);
if (v___x_2037_ == 0)
{
lean_object* v_universalFVars_2038_; lean_object* v___f_2039_; lean_object* v___x_2040_; uint8_t v___x_2041_; 
v_universalFVars_2038_ = lean_ctor_get(v_a_1924_, 0);
lean_inc(v_universalFVars_2038_);
v___f_2039_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2039_, 0, v_universalFVars_2038_);
v___x_2040_ = lean_nat_sub(v___x_2036_, v___x_2035_);
v___x_2041_ = lean_nat_dec_le(v___x_1933_, v___x_2040_);
if (v___x_2041_ == 0)
{
lean_inc(v___x_2040_);
lean_inc(v_universalFVars_2038_);
v___y_2025_ = v_universalFVars_2038_;
v___y_2026_ = v_a_2034_;
v___y_2027_ = v___x_2040_;
v___y_2028_ = v___f_2039_;
v___y_2029_ = v___x_2036_;
v___y_2030_ = v___x_2035_;
v___y_2031_ = v___x_2040_;
goto v___jp_2024_;
}
else
{
lean_inc(v_universalFVars_2038_);
v___y_2025_ = v_universalFVars_2038_;
v___y_2026_ = v_a_2034_;
v___y_2027_ = v___x_2040_;
v___y_2028_ = v___f_2039_;
v___y_2029_ = v___x_2036_;
v___y_2030_ = v___x_2035_;
v___y_2031_ = v___x_1933_;
goto v___jp_2024_;
}
}
else
{
v___y_1990_ = v___x_2035_;
v___y_1991_ = v_a_2034_;
goto v___jp_1989_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___boxed(lean_object* v_lvl_2057_, lean_object* v_exType_2058_, lean_object* v_binderName_x3f_2059_, lean_object* v_eps_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_){
_start:
{
lean_object* v_res_2070_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn(v_lvl_2057_, v_exType_2058_, v_binderName_x3f_2059_, v_eps_2060_, v_a_2061_, v_a_2062_, v_a_2063_, v_a_2064_, v_a_2065_, v_a_2066_, v_a_2067_, v_a_2068_);
v_res_2070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2070_, 0, _res.v0);
}
lean_dec(v_a_2068_);
lean_dec_ref(v_a_2067_);
lean_dec(v_a_2066_);
lean_dec_ref(v_a_2065_);
lean_dec(v_a_2064_);
lean_dec_ref(v_a_2063_);
lean_dec(v_a_2062_);
lean_dec_ref(v_a_2061_);
return v_res_2070_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0(lean_object* v_00_u03b2_2071_, lean_object* v_k_2072_, lean_object* v_t_2073_){
_start:
{
uint8_t v___x_2074_; 
v___x_2074_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(v_k_2072_, v_t_2073_);
return v___x_2074_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___boxed(lean_object* v_00_u03b2_2075_, lean_object* v_k_2076_, lean_object* v_t_2077_){
_start:
{
uint8_t v_res_2078_; lean_object* v_r_2079_; 
v_res_2078_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0(v_00_u03b2_2075_, v_k_2076_, v_t_2077_);
lean_dec(v_t_2077_);
lean_dec(v_k_2076_);
v_r_2079_ = lean_box(v_res_2078_);
return v_r_2079_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2(lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(v___y_2087_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___boxed(lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_){
_start:
{
lean_object* v_res_2100_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2(v___y_2091_, v___y_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_);
v_res_2100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2100_, 0, _res.v0);
}
lean_dec(v___y_2098_);
lean_dec_ref(v___y_2097_);
lean_dec(v___y_2096_);
lean_dec_ref(v___y_2095_);
lean_dec(v___y_2094_);
lean_dec_ref(v___y_2093_);
lean_dec(v___y_2092_);
lean_dec_ref(v___y_2091_);
return v_res_2100_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4(lean_object* v___x_2101_, lean_object* v_n_2102_, lean_object* v_as_2103_, size_t v_lo_2104_, size_t v_hi_2105_, size_t v_i_2106_, size_t v_k_2107_, lean_object* v_hli_2108_, lean_object* v_hik_2109_, lean_object* v_hkh_2110_, lean_object* v_hhn_2111_){
_start:
{
lean_object* v___x_2112_; 
v___x_2112_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___x_2101_, v_as_2103_, v_lo_2104_, v_hi_2105_, v_i_2106_, v_k_2107_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___boxed(lean_object* v___x_2113_, lean_object* v_n_2114_, lean_object* v_as_2115_, lean_object* v_lo_2116_, lean_object* v_hi_2117_, lean_object* v_i_2118_, lean_object* v_k_2119_, lean_object* v_hli_2120_, lean_object* v_hik_2121_, lean_object* v_hkh_2122_, lean_object* v_hhn_2123_){
_start:
{
size_t v_lo_boxed_2124_; size_t v_hi_boxed_2125_; size_t v_i_boxed_2126_; size_t v_k_boxed_2127_; lean_object* v_res_2128_; 
v_lo_boxed_2124_ = lean_unbox_usize(v_lo_2116_);
lean_dec(v_lo_2116_);
v_hi_boxed_2125_ = lean_unbox_usize(v_hi_2117_);
lean_dec(v_hi_2117_);
v_i_boxed_2126_ = lean_unbox_usize(v_i_2118_);
lean_dec(v_i_2118_);
v_k_boxed_2127_ = lean_unbox_usize(v_k_2119_);
lean_dec(v_k_2119_);
v_res_2128_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4(v___x_2113_, v_n_2114_, v_as_2115_, v_lo_boxed_2124_, v_hi_boxed_2125_, v_i_boxed_2126_, v_k_boxed_2127_, v_hli_2120_, v_hik_2121_, v_hkh_2122_, v_hhn_2123_);
lean_dec(v_n_2114_);
lean_dec(v___x_2113_);
return v_res_2128_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5(lean_object* v_as_2129_, size_t v_i_2130_, size_t v_stop_2131_, lean_object* v_b_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(v_as_2129_, v_i_2130_, v_stop_2131_, v_b_2132_, v___y_2133_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___boxed(lean_object* v_as_2144_, lean_object* v_i_2145_, lean_object* v_stop_2146_, lean_object* v_b_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_){
_start:
{
size_t v_i_boxed_2157_; size_t v_stop_boxed_2158_; lean_object* v_res_2159_; 
v_i_boxed_2157_ = lean_unbox_usize(v_i_2145_);
lean_dec(v_i_2145_);
v_stop_boxed_2158_ = lean_unbox_usize(v_stop_2146_);
lean_dec(v_stop_2146_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5(v_as_2144_, v_i_boxed_2157_, v_stop_boxed_2158_, v_b_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_);
v_res_2159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2159_, 0, _res.v0);
}
lean_dec(v___y_2155_);
lean_dec_ref(v___y_2154_);
lean_dec(v___y_2153_);
lean_dec_ref(v___y_2152_);
lean_dec(v___y_2151_);
lean_dec_ref(v___y_2150_);
lean_dec(v___y_2149_);
lean_dec_ref(v___y_2148_);
lean_dec_ref(v_as_2144_);
return v_res_2159_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2(void){
_start:
{
lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2163_ = lean_unsigned_to_nat(1u);
v___x_2164_ = l_Lean_Level_ofNat(v___x_2163_);
return v___x_2164_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; 
v___x_2165_ = lean_box(0);
v___x_2166_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2);
v___x_2167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2167_, 0, v___x_2166_);
lean_ctor_set(v___x_2167_, 1, v___x_2165_);
return v___x_2167_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4(void){
_start:
{
lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2168_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3);
v___x_2169_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2);
v___x_2170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2170_, 0, v___x_2169_);
lean_ctor_set(v___x_2170_, 1, v___x_2168_);
return v___x_2170_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5(void){
_start:
{
lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; 
v___x_2171_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4);
v___x_2172_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__1));
v___x_2173_ = l_Lean_mkConst(v___x_2172_, v___x_2171_);
return v___x_2173_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0(lean_object* v_prop_2174_, lean_object* v_propToProp_2175_, lean_object* v_lhs_2176_, lean_object* v_lhs_x27_2177_, lean_object* v_op_2178_, lean_object* v_lhsEq_2179_){
_start:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; 
v___x_2180_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5);
v___x_2181_ = l_Lean_mkApp6(v___x_2180_, v_prop_2174_, v_propToProp_2175_, v_lhs_2176_, v_lhs_x27_2177_, v_op_2178_, v_lhsEq_2179_);
return v___x_2181_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0(void){
_start:
{
lean_object* v___x_2182_; lean_object* v___x_2183_; 
v___x_2182_ = lean_unsigned_to_nat(0u);
v___x_2183_ = l_Lean_Level_ofNat(v___x_2182_);
return v___x_2183_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1(void){
_start:
{
lean_object* v___x_2184_; lean_object* v_prop_2185_; 
v___x_2184_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0);
v_prop_2185_ = l_Lean_mkSort(v___x_2184_);
return v_prop_2185_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4(void){
_start:
{
lean_object* v_prop_2189_; uint8_t v___x_2190_; lean_object* v___x_2191_; lean_object* v_propToProp_2192_; 
v_prop_2189_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1);
v___x_2190_ = 0;
v___x_2191_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__3));
v_propToProp_2192_ = l_Lean_mkForall(v___x_2191_, v___x_2190_, v_prop_2189_, v_prop_2189_);
return v_propToProp_2192_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7(void){
_start:
{
lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; 
v___x_2196_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4);
v___x_2197_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__6));
v___x_2198_ = l_Lean_mkConst(v___x_2197_, v___x_2196_);
return v___x_2198_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10(void){
_start:
{
lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2202_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4);
v___x_2203_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__9));
v___x_2204_ = l_Lean_mkConst(v___x_2203_, v___x_2202_);
return v___x_2204_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082(lean_object* v_op_2205_, lean_object* v_lhs_2206_, lean_object* v_lhs_x27_2207_, lean_object* v_rhs_2208_, lean_object* v_rhs_x27_2209_, lean_object* v_lhsEq_x3f_2210_, lean_object* v_rhsEq_x3f_2211_){
_start:
{
lean_object* v_prop_2212_; lean_object* v_propToProp_2213_; 
v_prop_2212_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1);
v_propToProp_2213_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4);
if (!lean_is_scalar(v_lhsEq_x3f_2210_))
{
if (!lean_is_scalar(v_rhsEq_x3f_2211_))
{
lean_object* v_val_2238_; lean_object* v_val_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2251_; 
v_val_2238_ = lean_ctor_get(v_lhsEq_x3f_2210_, 0);
lean_inc(v_val_2238_);
lean_dec_ref_known(v_lhsEq_x3f_2210_, 1);
v_val_2239_ = lean_ctor_get(v_rhsEq_x3f_2211_, 0);
v_isSharedCheck_2251_ = !lean_is_exclusive(v_rhsEq_x3f_2211_);
if (v_isSharedCheck_2251_ == 0)
{
v___x_2241_ = v_rhsEq_x3f_2211_;
v_isShared_2242_ = v_isSharedCheck_2251_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_val_2239_);
lean_dec(v_rhsEq_x3f_2211_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2251_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2249_; 
v___x_2243_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10);
lean_inc_ref(v_lhs_2206_);
lean_inc_ref_n(v_op_2205_, 2);
v___x_2244_ = l_Lean_Expr_app___override(v_op_2205_, v_lhs_2206_);
lean_inc_ref(v_lhs_x27_2207_);
v___x_2245_ = l_Lean_Expr_app___override(v_op_2205_, v_lhs_x27_2207_);
v___x_2246_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0(v_prop_2212_, v_propToProp_2213_, v_lhs_2206_, v_lhs_x27_2207_, v_op_2205_, v_val_2238_);
v___x_2247_ = l_Lean_mkApp8(v___x_2243_, v_prop_2212_, v_prop_2212_, v___x_2244_, v___x_2245_, v_rhs_2208_, v_rhs_x27_2209_, v___x_2246_, v_val_2239_);
if (v_isShared_2242_ == 0)
{
lean_ctor_set(v___x_2241_, 0, v___x_2247_);
v___x_2249_ = v___x_2241_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2250_; 
v_reuseFailAlloc_2250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2250_, 0, v___x_2247_);
v___x_2249_ = v_reuseFailAlloc_2250_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
return v___x_2249_;
}
}
}
else
{
lean_object* v_val_2225_; lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2237_; 
lean_dec_ref(v_rhs_x27_2209_);
v_val_2225_ = lean_ctor_get(v_lhsEq_x3f_2210_, 0);
v_isSharedCheck_2237_ = !lean_is_exclusive(v_lhsEq_x3f_2210_);
if (v_isSharedCheck_2237_ == 0)
{
v___x_2227_ = v_lhsEq_x3f_2210_;
v_isShared_2228_ = v_isSharedCheck_2237_;
goto v_resetjp_2226_;
}
else
{
lean_inc(v_val_2225_);
lean_dec(v_lhsEq_x3f_2210_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2237_;
goto v_resetjp_2226_;
}
v_resetjp_2226_:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2235_; 
v___x_2229_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7);
lean_inc_ref(v_lhs_2206_);
lean_inc_ref_n(v_op_2205_, 2);
v___x_2230_ = l_Lean_Expr_app___override(v_op_2205_, v_lhs_2206_);
lean_inc_ref(v_lhs_x27_2207_);
v___x_2231_ = l_Lean_Expr_app___override(v_op_2205_, v_lhs_x27_2207_);
v___x_2232_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0(v_prop_2212_, v_propToProp_2213_, v_lhs_2206_, v_lhs_x27_2207_, v_op_2205_, v_val_2225_);
v___x_2233_ = l_Lean_mkApp6(v___x_2229_, v_prop_2212_, v_prop_2212_, v___x_2230_, v___x_2231_, v___x_2232_, v_rhs_2208_);
if (v_isShared_2228_ == 0)
{
lean_ctor_set(v___x_2227_, 0, v___x_2233_);
v___x_2235_ = v___x_2227_;
goto v_reusejp_2234_;
}
else
{
lean_object* v_reuseFailAlloc_2236_; 
v_reuseFailAlloc_2236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2236_, 0, v___x_2233_);
v___x_2235_ = v_reuseFailAlloc_2236_;
goto v_reusejp_2234_;
}
v_reusejp_2234_:
{
return v___x_2235_;
}
}
}
}
else
{
lean_dec_ref(v_lhs_x27_2207_);
if (!lean_is_scalar(v_rhsEq_x3f_2211_))
{
lean_object* v_val_2214_; lean_object* v___x_2216_; uint8_t v_isShared_2217_; uint8_t v_isSharedCheck_2224_; 
v_val_2214_ = lean_ctor_get(v_rhsEq_x3f_2211_, 0);
v_isSharedCheck_2224_ = !lean_is_exclusive(v_rhsEq_x3f_2211_);
if (v_isSharedCheck_2224_ == 0)
{
v___x_2216_ = v_rhsEq_x3f_2211_;
v_isShared_2217_ = v_isSharedCheck_2224_;
goto v_resetjp_2215_;
}
else
{
lean_inc(v_val_2214_);
lean_dec(v_rhsEq_x3f_2211_);
v___x_2216_ = lean_box(0);
v_isShared_2217_ = v_isSharedCheck_2224_;
goto v_resetjp_2215_;
}
v_resetjp_2215_:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2222_; 
v___x_2218_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5);
v___x_2219_ = l_Lean_Expr_app___override(v_op_2205_, v_lhs_2206_);
v___x_2220_ = l_Lean_mkApp6(v___x_2218_, v_prop_2212_, v_prop_2212_, v_rhs_2208_, v_rhs_x27_2209_, v___x_2219_, v_val_2214_);
if (v_isShared_2217_ == 0)
{
lean_ctor_set(v___x_2216_, 0, v___x_2220_);
v___x_2222_ = v___x_2216_;
goto v_reusejp_2221_;
}
else
{
lean_object* v_reuseFailAlloc_2223_; 
v_reuseFailAlloc_2223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2223_, 0, v___x_2220_);
v___x_2222_ = v_reuseFailAlloc_2223_;
goto v_reusejp_2221_;
}
v_reusejp_2221_:
{
return v___x_2222_;
}
}
}
else
{
lean_dec_ref(v_rhs_x27_2209_);
lean_dec_ref(v_rhs_2208_);
lean_dec_ref(v_lhs_2206_);
lean_dec_ref(v_op_2205_);
return v_rhsEq_x3f_2211_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(lean_object* v_declName_2252_, lean_object* v_us_2253_, lean_object* v___y_2254_){
_start:
{
lean_object* v___x_2256_; 
v___x_2256_ = l_Lean_Expr_const___override(v_declName_2252_, v_us_2253_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2256_, v___y_2254_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg___boxed(lean_object* v_declName_2259_, lean_object* v_us_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_){
_start:
{
lean_object* v_res_2263_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(v_declName_2259_, v_us_2260_, v___y_2261_);
v_res_2263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2263_, 0, _res.v0);
}
lean_dec(v___y_2261_);
return v_res_2263_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7(lean_object* v_msgData_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_){
_start:
{
lean_object* v___x_2270_; lean_object* v_env_2271_; uint8_t v___x_2272_; lean_object* v_env_2273_; lean_object* v___x_2274_; lean_object* v_toCold_2275_; lean_object* v_mctx_2276_; lean_object* v_lctx_2277_; lean_object* v_options_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; uint8_t v_tag_2281_; 
v___x_2270_ = lean_st_ref_get(v___y_2268_);
v_env_2271_ = lean_ctor_get(v___x_2270_, 0);
lean_inc_ref(v_env_2271_);
lean_dec(v___x_2270_);
v___x_2272_ = 0;
v_env_2273_ = l_Lean_Environment_setRecordingDeps(v_env_2271_, v___x_2272_);
v___x_2274_ = lean_st_ref_get(v___y_2266_);
v_toCold_2275_ = lean_ctor_get(v___y_2267_, 0);
v_mctx_2276_ = lean_ctor_get(v___x_2274_, 0);
lean_inc_ref(v_mctx_2276_);
lean_dec(v___x_2274_);
v_lctx_2277_ = lean_ctor_get(v___y_2265_, 2);
v_options_2278_ = lean_ctor_get(v_toCold_2275_, 2);
lean_inc_ref(v_options_2278_);
lean_inc_ref(v_lctx_2277_);
v___x_2279_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2279_, 0, v_env_2273_);
lean_ctor_set(v___x_2279_, 1, v_mctx_2276_);
lean_ctor_set(v___x_2279_, 2, v_lctx_2277_);
lean_ctor_set(v___x_2279_, 3, v_options_2278_);
v___x_2280_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2280_, 0, v___x_2279_);
lean_ctor_set(v___x_2280_, 1, v_msgData_2264_);
v_tag_2281_ = 0;
struct lean_results_1 _res = {v___x_2280_, v_tag_2281_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7___boxed(lean_object* v_msgData_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_){
_start:
{
lean_object* v_res_2288_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7(v_msgData_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_);
v_res_2288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2288_, 0, _res.v0);
}
lean_dec(v___y_2286_);
lean_dec_ref(v___y_2285_);
lean_dec(v___y_2284_);
lean_dec_ref(v___y_2283_);
return v_res_2288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(lean_object* v_msg_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_){
_start:
{
lean_object* v_ref_2295_; lean_object* v___y_2296_; uint8_t v___y_2297_; lean_object* v___x_2298_; uint8_t v_tag_2299_; 
v_ref_2295_ = lean_ctor_get(v___y_2292_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7(v_msg_2289_, v___y_2290_, v___y_2291_, v___y_2292_, v___y_2293_);
v___y_2296_ = _res.v0;
v___y_2297_ = _res.v1;
}
lean_inc(v_ref_2295_);
v___x_2298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2298_, 0, v_ref_2295_);
lean_ctor_set(v___x_2298_, 1, v___y_2296_);
v_tag_2299_ = 1;
struct lean_results_1 _res = {v___x_2298_, v_tag_2299_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg___boxed(lean_object* v_msg_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_){
_start:
{
lean_object* v_res_2306_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(v_msg_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v_res_2306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2306_, 0, _res.v0);
}
lean_dec(v___y_2304_);
lean_dec_ref(v___y_2303_);
lean_dec(v___y_2302_);
lean_dec_ref(v___y_2301_);
return v_res_2306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0(lean_object* v_k_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v_b_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_){
_start:
{
lean_object* v___x_2318_; 
lean_inc(v___y_2316_);
lean_inc_ref(v___y_2315_);
lean_inc(v___y_2314_);
lean_inc_ref(v___y_2313_);
lean_inc(v___y_2311_);
lean_inc_ref(v___y_2310_);
lean_inc(v___y_2309_);
lean_inc_ref(v___y_2308_);
v___x_2318_ = lean_apply_10(v_k_2307_, v_b_2312_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2318_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2318_);
lean_dec_ref(v___x_2318_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0___boxed(lean_object* v_k_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v_b_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_){
_start:
{
lean_object* v_res_2330_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0(v_k_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v_b_2324_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_);
v_res_2330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2330_, 0, _res.v0);
}
lean_dec(v___y_2328_);
lean_dec_ref(v___y_2327_);
lean_dec(v___y_2326_);
lean_dec_ref(v___y_2325_);
lean_dec(v___y_2323_);
lean_dec_ref(v___y_2322_);
lean_dec(v___y_2321_);
lean_dec_ref(v___y_2320_);
return v_res_2330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(lean_object* v_name_2331_, uint8_t v_bi_2332_, lean_object* v_type_2333_, lean_object* v_k_2334_, uint8_t v_kind_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_){
_start:
{
lean_object* v___f_2345_; lean_object* v___y_2346_; uint8_t v___y_2347_; 
lean_inc(v___y_2339_);
lean_inc_ref(v___y_2338_);
lean_inc(v___y_2337_);
lean_inc_ref(v___y_2336_);
v___f_2345_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_2345_, 0, v_k_2334_);
lean_closure_set(v___f_2345_, 1, v___y_2336_);
lean_closure_set(v___f_2345_, 2, v___y_2337_);
lean_closure_set(v___f_2345_, 3, v___y_2338_);
lean_closure_set(v___f_2345_, 4, v___y_2339_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_2331_, v_bi_2332_, v_type_2333_, v___f_2345_, v_kind_2335_, v___y_2340_, v___y_2341_, v___y_2342_, v___y_2343_);
v___y_2346_ = _res.v0;
v___y_2347_ = _res.v1;
}
if (v___y_2347_ == 0)
{
struct lean_results_1 _res = {v___y_2346_, v___y_2347_};
return _res;
}
else
{
uint8_t v_tag_2348_; 
v_tag_2348_ = 1;
struct lean_results_1 _res = {v___y_2346_, v_tag_2348_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___boxed(lean_object* v_name_2349_, lean_object* v_bi_2350_, lean_object* v_type_2351_, lean_object* v_k_2352_, lean_object* v_kind_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_){
_start:
{
uint8_t v_bi_boxed_2363_; uint8_t v_kind_boxed_2364_; lean_object* v_res_2365_; 
v_bi_boxed_2363_ = lean_unbox(v_bi_2350_);
v_kind_boxed_2364_ = lean_unbox(v_kind_2353_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(v_name_2349_, v_bi_boxed_2363_, v_type_2351_, v_k_2352_, v_kind_boxed_2364_, v___y_2354_, v___y_2355_, v___y_2356_, v___y_2357_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_);
v_res_2365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2365_, 0, _res.v0);
}
lean_dec(v___y_2361_);
lean_dec_ref(v___y_2360_);
lean_dec(v___y_2359_);
lean_dec_ref(v___y_2358_);
lean_dec(v___y_2357_);
lean_dec_ref(v___y_2356_);
lean_dec(v___y_2355_);
lean_dec_ref(v___y_2354_);
return v_res_2365_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(lean_object* v_k_2366_, lean_object* v_v_2367_, lean_object* v_t_2368_){
_start:
{
if (!lean_is_scalar(v_t_2368_))
{
lean_object* v_size_2369_; lean_object* v_k_2370_; lean_object* v_v_2371_; lean_object* v_l_2372_; lean_object* v_r_2373_; lean_object* v___x_2375_; uint8_t v_isShared_2376_; uint8_t v_isSharedCheck_2635_; 
v_size_2369_ = lean_ctor_get(v_t_2368_, 0);
v_k_2370_ = lean_ctor_get(v_t_2368_, 1);
v_v_2371_ = lean_ctor_get(v_t_2368_, 2);
v_l_2372_ = lean_ctor_get(v_t_2368_, 3);
v_r_2373_ = lean_ctor_get(v_t_2368_, 4);
v_isSharedCheck_2635_ = !lean_is_exclusive(v_t_2368_);
if (v_isSharedCheck_2635_ == 0)
{
v___x_2375_ = v_t_2368_;
v_isShared_2376_ = v_isSharedCheck_2635_;
goto v_resetjp_2374_;
}
else
{
lean_inc(v_r_2373_);
lean_inc(v_l_2372_);
lean_inc(v_v_2371_);
lean_inc(v_k_2370_);
lean_inc(v_size_2369_);
lean_dec(v_t_2368_);
v___x_2375_ = lean_box(0);
v_isShared_2376_ = v_isSharedCheck_2635_;
goto v_resetjp_2374_;
}
v_resetjp_2374_:
{
uint8_t v___x_2377_; 
v___x_2377_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2366_, v_k_2370_);
switch(v___x_2377_)
{
case 0:
{
lean_object* v_impl_2378_; lean_object* v___x_2379_; 
lean_dec(v_size_2369_);
v_impl_2378_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_k_2366_, v_v_2367_, v_l_2372_);
v___x_2379_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_2373_))
{
lean_object* v_size_2380_; lean_object* v_size_2381_; lean_object* v_k_2382_; lean_object* v_v_2383_; lean_object* v_l_2384_; lean_object* v_r_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; uint8_t v___x_2388_; 
v_size_2380_ = lean_ctor_get(v_r_2373_, 0);
v_size_2381_ = lean_ctor_get(v_impl_2378_, 0);
v_k_2382_ = lean_ctor_get(v_impl_2378_, 1);
v_v_2383_ = lean_ctor_get(v_impl_2378_, 2);
v_l_2384_ = lean_ctor_get(v_impl_2378_, 3);
v_r_2385_ = lean_ctor_get(v_impl_2378_, 4);
lean_inc(v_r_2385_);
v___x_2386_ = lean_unsigned_to_nat(3u);
v___x_2387_ = lean_nat_mul(v___x_2386_, v_size_2380_);
v___x_2388_ = lean_nat_dec_lt(v___x_2387_, v_size_2381_);
lean_dec(v___x_2387_);
if (v___x_2388_ == 0)
{
lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2392_; 
lean_dec(v_r_2385_);
v___x_2389_ = lean_nat_add(v___x_2379_, v_size_2381_);
v___x_2390_ = lean_nat_add(v___x_2389_, v_size_2380_);
lean_dec(v___x_2389_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 3, v_impl_2378_);
lean_ctor_set(v___x_2375_, 0, v___x_2390_);
v___x_2392_ = v___x_2375_;
goto v_reusejp_2391_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v___x_2390_);
lean_ctor_set(v_reuseFailAlloc_2393_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2393_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2393_, 3, v_impl_2378_);
lean_ctor_set(v_reuseFailAlloc_2393_, 4, v_r_2373_);
v___x_2392_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2391_;
}
v_reusejp_2391_:
{
return v___x_2392_;
}
}
else
{
lean_object* v___x_2395_; uint8_t v_isShared_2396_; uint8_t v_isSharedCheck_2450_; 
lean_inc(v_l_2384_);
lean_inc(v_v_2383_);
lean_inc(v_k_2382_);
lean_inc(v_size_2381_);
v_isSharedCheck_2450_ = !lean_is_exclusive(v_impl_2378_);
if (v_isSharedCheck_2450_ == 0)
{
lean_object* v_unused_2451_; lean_object* v_unused_2452_; lean_object* v_unused_2453_; lean_object* v_unused_2454_; lean_object* v_unused_2455_; 
v_unused_2451_ = lean_ctor_get(v_impl_2378_, 4);
lean_dec(v_unused_2451_);
v_unused_2452_ = lean_ctor_get(v_impl_2378_, 3);
lean_dec(v_unused_2452_);
v_unused_2453_ = lean_ctor_get(v_impl_2378_, 2);
lean_dec(v_unused_2453_);
v_unused_2454_ = lean_ctor_get(v_impl_2378_, 1);
lean_dec(v_unused_2454_);
v_unused_2455_ = lean_ctor_get(v_impl_2378_, 0);
lean_dec(v_unused_2455_);
v___x_2395_ = v_impl_2378_;
v_isShared_2396_ = v_isSharedCheck_2450_;
goto v_resetjp_2394_;
}
else
{
lean_dec(v_impl_2378_);
v___x_2395_ = lean_box(0);
v_isShared_2396_ = v_isSharedCheck_2450_;
goto v_resetjp_2394_;
}
v_resetjp_2394_:
{
lean_object* v_size_2397_; lean_object* v_size_2398_; lean_object* v_k_2399_; lean_object* v_v_2400_; lean_object* v_l_2401_; lean_object* v_r_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; uint8_t v___x_2405_; 
v_size_2397_ = lean_ctor_get(v_l_2384_, 0);
v_size_2398_ = lean_ctor_get(v_r_2385_, 0);
v_k_2399_ = lean_ctor_get(v_r_2385_, 1);
v_v_2400_ = lean_ctor_get(v_r_2385_, 2);
v_l_2401_ = lean_ctor_get(v_r_2385_, 3);
v_r_2402_ = lean_ctor_get(v_r_2385_, 4);
v___x_2403_ = lean_unsigned_to_nat(2u);
v___x_2404_ = lean_nat_mul(v___x_2403_, v_size_2397_);
v___x_2405_ = lean_nat_dec_lt(v_size_2398_, v___x_2404_);
lean_dec(v___x_2404_);
if (v___x_2405_ == 0)
{
lean_object* v___x_2407_; uint8_t v_isShared_2408_; uint8_t v_isSharedCheck_2434_; 
lean_inc(v_r_2402_);
lean_inc(v_l_2401_);
lean_inc(v_v_2400_);
lean_inc(v_k_2399_);
v_isSharedCheck_2434_ = !lean_is_exclusive(v_r_2385_);
if (v_isSharedCheck_2434_ == 0)
{
lean_object* v_unused_2435_; lean_object* v_unused_2436_; lean_object* v_unused_2437_; lean_object* v_unused_2438_; lean_object* v_unused_2439_; 
v_unused_2435_ = lean_ctor_get(v_r_2385_, 4);
lean_dec(v_unused_2435_);
v_unused_2436_ = lean_ctor_get(v_r_2385_, 3);
lean_dec(v_unused_2436_);
v_unused_2437_ = lean_ctor_get(v_r_2385_, 2);
lean_dec(v_unused_2437_);
v_unused_2438_ = lean_ctor_get(v_r_2385_, 1);
lean_dec(v_unused_2438_);
v_unused_2439_ = lean_ctor_get(v_r_2385_, 0);
lean_dec(v_unused_2439_);
v___x_2407_ = v_r_2385_;
v_isShared_2408_ = v_isSharedCheck_2434_;
goto v_resetjp_2406_;
}
else
{
lean_dec(v_r_2385_);
v___x_2407_ = lean_box(0);
v_isShared_2408_ = v_isSharedCheck_2434_;
goto v_resetjp_2406_;
}
v_resetjp_2406_:
{
lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___y_2412_; lean_object* v___y_2413_; lean_object* v___y_2414_; lean_object* v___x_2422_; lean_object* v___y_2424_; 
v___x_2409_ = lean_nat_add(v___x_2379_, v_size_2381_);
lean_dec(v_size_2381_);
v___x_2410_ = lean_nat_add(v___x_2409_, v_size_2380_);
lean_dec(v___x_2409_);
v___x_2422_ = lean_nat_add(v___x_2379_, v_size_2397_);
if (!lean_is_scalar(v_l_2401_))
{
lean_object* v_size_2432_; 
v_size_2432_ = lean_ctor_get(v_l_2401_, 0);
lean_inc(v_size_2432_);
v___y_2424_ = v_size_2432_;
goto v___jp_2423_;
}
else
{
lean_object* v___x_2433_; 
v___x_2433_ = lean_unsigned_to_nat(0u);
v___y_2424_ = v___x_2433_;
goto v___jp_2423_;
}
v___jp_2411_:
{
lean_object* v___x_2415_; lean_object* v___x_2417_; 
v___x_2415_ = lean_nat_add(v___y_2412_, v___y_2414_);
lean_dec(v___y_2414_);
lean_dec(v___y_2412_);
if (v_isShared_2408_ == 0)
{
lean_ctor_set(v___x_2407_, 4, v_r_2373_);
lean_ctor_set(v___x_2407_, 3, v_r_2402_);
lean_ctor_set(v___x_2407_, 2, v_v_2371_);
lean_ctor_set(v___x_2407_, 1, v_k_2370_);
lean_ctor_set(v___x_2407_, 0, v___x_2415_);
v___x_2417_ = v___x_2407_;
goto v_reusejp_2416_;
}
else
{
lean_object* v_reuseFailAlloc_2421_; 
v_reuseFailAlloc_2421_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2421_, 0, v___x_2415_);
lean_ctor_set(v_reuseFailAlloc_2421_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2421_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2421_, 3, v_r_2402_);
lean_ctor_set(v_reuseFailAlloc_2421_, 4, v_r_2373_);
v___x_2417_ = v_reuseFailAlloc_2421_;
goto v_reusejp_2416_;
}
v_reusejp_2416_:
{
lean_object* v___x_2419_; 
if (v_isShared_2396_ == 0)
{
lean_ctor_set(v___x_2395_, 4, v___x_2417_);
lean_ctor_set(v___x_2395_, 3, v___y_2413_);
lean_ctor_set(v___x_2395_, 2, v_v_2400_);
lean_ctor_set(v___x_2395_, 1, v_k_2399_);
lean_ctor_set(v___x_2395_, 0, v___x_2410_);
v___x_2419_ = v___x_2395_;
goto v_reusejp_2418_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v___x_2410_);
lean_ctor_set(v_reuseFailAlloc_2420_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2420_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2420_, 3, v___y_2413_);
lean_ctor_set(v_reuseFailAlloc_2420_, 4, v___x_2417_);
v___x_2419_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2418_;
}
v_reusejp_2418_:
{
return v___x_2419_;
}
}
}
v___jp_2423_:
{
lean_object* v___x_2425_; lean_object* v___x_2427_; 
v___x_2425_ = lean_nat_add(v___x_2422_, v___y_2424_);
lean_dec(v___y_2424_);
lean_dec(v___x_2422_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 4, v_l_2401_);
lean_ctor_set(v___x_2375_, 3, v_l_2384_);
lean_ctor_set(v___x_2375_, 2, v_v_2383_);
lean_ctor_set(v___x_2375_, 1, v_k_2382_);
lean_ctor_set(v___x_2375_, 0, v___x_2425_);
v___x_2427_ = v___x_2375_;
goto v_reusejp_2426_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v___x_2425_);
lean_ctor_set(v_reuseFailAlloc_2431_, 1, v_k_2382_);
lean_ctor_set(v_reuseFailAlloc_2431_, 2, v_v_2383_);
lean_ctor_set(v_reuseFailAlloc_2431_, 3, v_l_2384_);
lean_ctor_set(v_reuseFailAlloc_2431_, 4, v_l_2401_);
v___x_2427_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2426_;
}
v_reusejp_2426_:
{
lean_object* v___x_2428_; 
v___x_2428_ = lean_nat_add(v___x_2379_, v_size_2380_);
if (!lean_is_scalar(v_r_2402_))
{
lean_object* v_size_2429_; 
v_size_2429_ = lean_ctor_get(v_r_2402_, 0);
lean_inc(v_size_2429_);
v___y_2412_ = v___x_2428_;
v___y_2413_ = v___x_2427_;
v___y_2414_ = v_size_2429_;
goto v___jp_2411_;
}
else
{
lean_object* v___x_2430_; 
v___x_2430_ = lean_unsigned_to_nat(0u);
v___y_2412_ = v___x_2428_;
v___y_2413_ = v___x_2427_;
v___y_2414_ = v___x_2430_;
goto v___jp_2411_;
}
}
}
}
}
else
{
lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2445_; 
v___x_2440_ = lean_nat_add(v___x_2379_, v_size_2381_);
lean_dec(v_size_2381_);
v___x_2441_ = lean_nat_add(v___x_2440_, v_size_2380_);
lean_dec(v___x_2440_);
v___x_2442_ = lean_nat_add(v___x_2379_, v_size_2380_);
v___x_2443_ = lean_nat_add(v___x_2442_, v_size_2398_);
lean_dec(v___x_2442_);
if (v_isShared_2396_ == 0)
{
lean_ctor_set(v___x_2395_, 4, v_r_2373_);
lean_ctor_set(v___x_2395_, 3, v_r_2385_);
lean_ctor_set(v___x_2395_, 2, v_v_2371_);
lean_ctor_set(v___x_2395_, 1, v_k_2370_);
lean_ctor_set(v___x_2395_, 0, v___x_2443_);
v___x_2445_ = v___x_2395_;
goto v_reusejp_2444_;
}
else
{
lean_object* v_reuseFailAlloc_2449_; 
v_reuseFailAlloc_2449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2449_, 0, v___x_2443_);
lean_ctor_set(v_reuseFailAlloc_2449_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2449_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2449_, 3, v_r_2385_);
lean_ctor_set(v_reuseFailAlloc_2449_, 4, v_r_2373_);
v___x_2445_ = v_reuseFailAlloc_2449_;
goto v_reusejp_2444_;
}
v_reusejp_2444_:
{
lean_object* v___x_2447_; 
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 4, v___x_2445_);
lean_ctor_set(v___x_2375_, 3, v_l_2384_);
lean_ctor_set(v___x_2375_, 2, v_v_2383_);
lean_ctor_set(v___x_2375_, 1, v_k_2382_);
lean_ctor_set(v___x_2375_, 0, v___x_2441_);
v___x_2447_ = v___x_2375_;
goto v_reusejp_2446_;
}
else
{
lean_object* v_reuseFailAlloc_2448_; 
v_reuseFailAlloc_2448_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2448_, 0, v___x_2441_);
lean_ctor_set(v_reuseFailAlloc_2448_, 1, v_k_2382_);
lean_ctor_set(v_reuseFailAlloc_2448_, 2, v_v_2383_);
lean_ctor_set(v_reuseFailAlloc_2448_, 3, v_l_2384_);
lean_ctor_set(v_reuseFailAlloc_2448_, 4, v___x_2445_);
v___x_2447_ = v_reuseFailAlloc_2448_;
goto v_reusejp_2446_;
}
v_reusejp_2446_:
{
return v___x_2447_;
}
}
}
}
}
}
else
{
lean_object* v_l_2456_; 
v_l_2456_ = lean_ctor_get(v_impl_2378_, 3);
if (!lean_is_scalar(v_l_2456_))
{
lean_object* v_r_2457_; lean_object* v_k_2458_; lean_object* v_v_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2470_; 
lean_inc_ref(v_l_2456_);
v_r_2457_ = lean_ctor_get(v_impl_2378_, 4);
v_k_2458_ = lean_ctor_get(v_impl_2378_, 1);
v_v_2459_ = lean_ctor_get(v_impl_2378_, 2);
v_isSharedCheck_2470_ = !lean_is_exclusive(v_impl_2378_);
if (v_isSharedCheck_2470_ == 0)
{
lean_object* v_unused_2471_; lean_object* v_unused_2472_; 
v_unused_2471_ = lean_ctor_get(v_impl_2378_, 3);
lean_dec(v_unused_2471_);
v_unused_2472_ = lean_ctor_get(v_impl_2378_, 0);
lean_dec(v_unused_2472_);
v___x_2461_ = v_impl_2378_;
v_isShared_2462_ = v_isSharedCheck_2470_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_r_2457_);
lean_inc(v_v_2459_);
lean_inc(v_k_2458_);
lean_dec(v_impl_2378_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2470_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
lean_object* v___x_2463_; lean_object* v___x_2465_; 
v___x_2463_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2457_);
if (v_isShared_2462_ == 0)
{
lean_ctor_set(v___x_2461_, 3, v_r_2457_);
lean_ctor_set(v___x_2461_, 2, v_v_2371_);
lean_ctor_set(v___x_2461_, 1, v_k_2370_);
lean_ctor_set(v___x_2461_, 0, v___x_2379_);
v___x_2465_ = v___x_2461_;
goto v_reusejp_2464_;
}
else
{
lean_object* v_reuseFailAlloc_2469_; 
v_reuseFailAlloc_2469_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2469_, 0, v___x_2379_);
lean_ctor_set(v_reuseFailAlloc_2469_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2469_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2469_, 3, v_r_2457_);
lean_ctor_set(v_reuseFailAlloc_2469_, 4, v_r_2457_);
v___x_2465_ = v_reuseFailAlloc_2469_;
goto v_reusejp_2464_;
}
v_reusejp_2464_:
{
lean_object* v___x_2467_; 
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 4, v___x_2465_);
lean_ctor_set(v___x_2375_, 3, v_l_2456_);
lean_ctor_set(v___x_2375_, 2, v_v_2459_);
lean_ctor_set(v___x_2375_, 1, v_k_2458_);
lean_ctor_set(v___x_2375_, 0, v___x_2463_);
v___x_2467_ = v___x_2375_;
goto v_reusejp_2466_;
}
else
{
lean_object* v_reuseFailAlloc_2468_; 
v_reuseFailAlloc_2468_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2468_, 0, v___x_2463_);
lean_ctor_set(v_reuseFailAlloc_2468_, 1, v_k_2458_);
lean_ctor_set(v_reuseFailAlloc_2468_, 2, v_v_2459_);
lean_ctor_set(v_reuseFailAlloc_2468_, 3, v_l_2456_);
lean_ctor_set(v_reuseFailAlloc_2468_, 4, v___x_2465_);
v___x_2467_ = v_reuseFailAlloc_2468_;
goto v_reusejp_2466_;
}
v_reusejp_2466_:
{
return v___x_2467_;
}
}
}
}
else
{
lean_object* v_r_2473_; 
v_r_2473_ = lean_ctor_get(v_impl_2378_, 4);
lean_inc(v_r_2473_);
if (!lean_is_scalar(v_r_2473_))
{
lean_object* v_k_2474_; lean_object* v_v_2475_; lean_object* v___x_2477_; uint8_t v_isShared_2478_; uint8_t v_isSharedCheck_2498_; 
lean_inc(v_l_2456_);
v_k_2474_ = lean_ctor_get(v_impl_2378_, 1);
v_v_2475_ = lean_ctor_get(v_impl_2378_, 2);
v_isSharedCheck_2498_ = !lean_is_exclusive(v_impl_2378_);
if (v_isSharedCheck_2498_ == 0)
{
lean_object* v_unused_2499_; lean_object* v_unused_2500_; lean_object* v_unused_2501_; 
v_unused_2499_ = lean_ctor_get(v_impl_2378_, 4);
lean_dec(v_unused_2499_);
v_unused_2500_ = lean_ctor_get(v_impl_2378_, 3);
lean_dec(v_unused_2500_);
v_unused_2501_ = lean_ctor_get(v_impl_2378_, 0);
lean_dec(v_unused_2501_);
v___x_2477_ = v_impl_2378_;
v_isShared_2478_ = v_isSharedCheck_2498_;
goto v_resetjp_2476_;
}
else
{
lean_inc(v_v_2475_);
lean_inc(v_k_2474_);
lean_dec(v_impl_2378_);
v___x_2477_ = lean_box(0);
v_isShared_2478_ = v_isSharedCheck_2498_;
goto v_resetjp_2476_;
}
v_resetjp_2476_:
{
lean_object* v_k_2479_; lean_object* v_v_2480_; lean_object* v___x_2482_; uint8_t v_isShared_2483_; uint8_t v_isSharedCheck_2494_; 
v_k_2479_ = lean_ctor_get(v_r_2473_, 1);
v_v_2480_ = lean_ctor_get(v_r_2473_, 2);
v_isSharedCheck_2494_ = !lean_is_exclusive(v_r_2473_);
if (v_isSharedCheck_2494_ == 0)
{
lean_object* v_unused_2495_; lean_object* v_unused_2496_; lean_object* v_unused_2497_; 
v_unused_2495_ = lean_ctor_get(v_r_2473_, 4);
lean_dec(v_unused_2495_);
v_unused_2496_ = lean_ctor_get(v_r_2473_, 3);
lean_dec(v_unused_2496_);
v_unused_2497_ = lean_ctor_get(v_r_2473_, 0);
lean_dec(v_unused_2497_);
v___x_2482_ = v_r_2473_;
v_isShared_2483_ = v_isSharedCheck_2494_;
goto v_resetjp_2481_;
}
else
{
lean_inc(v_v_2480_);
lean_inc(v_k_2479_);
lean_dec(v_r_2473_);
v___x_2482_ = lean_box(0);
v_isShared_2483_ = v_isSharedCheck_2494_;
goto v_resetjp_2481_;
}
v_resetjp_2481_:
{
lean_object* v___x_2484_; lean_object* v___x_2486_; 
v___x_2484_ = lean_unsigned_to_nat(3u);
if (v_isShared_2483_ == 0)
{
lean_ctor_set(v___x_2482_, 4, v_l_2456_);
lean_ctor_set(v___x_2482_, 3, v_l_2456_);
lean_ctor_set(v___x_2482_, 2, v_v_2475_);
lean_ctor_set(v___x_2482_, 1, v_k_2474_);
lean_ctor_set(v___x_2482_, 0, v___x_2379_);
v___x_2486_ = v___x_2482_;
goto v_reusejp_2485_;
}
else
{
lean_object* v_reuseFailAlloc_2493_; 
v_reuseFailAlloc_2493_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2493_, 0, v___x_2379_);
lean_ctor_set(v_reuseFailAlloc_2493_, 1, v_k_2474_);
lean_ctor_set(v_reuseFailAlloc_2493_, 2, v_v_2475_);
lean_ctor_set(v_reuseFailAlloc_2493_, 3, v_l_2456_);
lean_ctor_set(v_reuseFailAlloc_2493_, 4, v_l_2456_);
v___x_2486_ = v_reuseFailAlloc_2493_;
goto v_reusejp_2485_;
}
v_reusejp_2485_:
{
lean_object* v___x_2488_; 
if (v_isShared_2478_ == 0)
{
lean_ctor_set(v___x_2477_, 4, v_l_2456_);
lean_ctor_set(v___x_2477_, 2, v_v_2371_);
lean_ctor_set(v___x_2477_, 1, v_k_2370_);
lean_ctor_set(v___x_2477_, 0, v___x_2379_);
v___x_2488_ = v___x_2477_;
goto v_reusejp_2487_;
}
else
{
lean_object* v_reuseFailAlloc_2492_; 
v_reuseFailAlloc_2492_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2492_, 0, v___x_2379_);
lean_ctor_set(v_reuseFailAlloc_2492_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2492_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2492_, 3, v_l_2456_);
lean_ctor_set(v_reuseFailAlloc_2492_, 4, v_l_2456_);
v___x_2488_ = v_reuseFailAlloc_2492_;
goto v_reusejp_2487_;
}
v_reusejp_2487_:
{
lean_object* v___x_2490_; 
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 4, v___x_2488_);
lean_ctor_set(v___x_2375_, 3, v___x_2486_);
lean_ctor_set(v___x_2375_, 2, v_v_2480_);
lean_ctor_set(v___x_2375_, 1, v_k_2479_);
lean_ctor_set(v___x_2375_, 0, v___x_2484_);
v___x_2490_ = v___x_2375_;
goto v_reusejp_2489_;
}
else
{
lean_object* v_reuseFailAlloc_2491_; 
v_reuseFailAlloc_2491_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2491_, 0, v___x_2484_);
lean_ctor_set(v_reuseFailAlloc_2491_, 1, v_k_2479_);
lean_ctor_set(v_reuseFailAlloc_2491_, 2, v_v_2480_);
lean_ctor_set(v_reuseFailAlloc_2491_, 3, v___x_2486_);
lean_ctor_set(v_reuseFailAlloc_2491_, 4, v___x_2488_);
v___x_2490_ = v_reuseFailAlloc_2491_;
goto v_reusejp_2489_;
}
v_reusejp_2489_:
{
return v___x_2490_;
}
}
}
}
}
}
else
{
lean_object* v___x_2502_; lean_object* v___x_2504_; 
v___x_2502_ = lean_unsigned_to_nat(2u);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 4, v_r_2473_);
lean_ctor_set(v___x_2375_, 3, v_impl_2378_);
lean_ctor_set(v___x_2375_, 0, v___x_2502_);
v___x_2504_ = v___x_2375_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___x_2502_);
lean_ctor_set(v_reuseFailAlloc_2505_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2505_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2505_, 3, v_impl_2378_);
lean_ctor_set(v_reuseFailAlloc_2505_, 4, v_r_2473_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
return v___x_2504_;
}
}
}
}
}
case 1:
{
lean_object* v___x_2507_; 
lean_dec(v_v_2371_);
lean_dec(v_k_2370_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 2, v_v_2367_);
lean_ctor_set(v___x_2375_, 1, v_k_2366_);
v___x_2507_ = v___x_2375_;
goto v_reusejp_2506_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v_size_2369_);
lean_ctor_set(v_reuseFailAlloc_2508_, 1, v_k_2366_);
lean_ctor_set(v_reuseFailAlloc_2508_, 2, v_v_2367_);
lean_ctor_set(v_reuseFailAlloc_2508_, 3, v_l_2372_);
lean_ctor_set(v_reuseFailAlloc_2508_, 4, v_r_2373_);
v___x_2507_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2506_;
}
v_reusejp_2506_:
{
return v___x_2507_;
}
}
case 2:
{
lean_object* v_impl_2509_; lean_object* v___x_2510_; 
lean_dec(v_size_2369_);
v_impl_2509_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_k_2366_, v_v_2367_, v_r_2373_);
v___x_2510_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_2372_))
{
lean_object* v_size_2511_; lean_object* v_size_2512_; lean_object* v_k_2513_; lean_object* v_v_2514_; lean_object* v_l_2515_; lean_object* v_r_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; uint8_t v___x_2519_; 
v_size_2511_ = lean_ctor_get(v_l_2372_, 0);
v_size_2512_ = lean_ctor_get(v_impl_2509_, 0);
v_k_2513_ = lean_ctor_get(v_impl_2509_, 1);
v_v_2514_ = lean_ctor_get(v_impl_2509_, 2);
v_l_2515_ = lean_ctor_get(v_impl_2509_, 3);
lean_inc(v_l_2515_);
v_r_2516_ = lean_ctor_get(v_impl_2509_, 4);
v___x_2517_ = lean_unsigned_to_nat(3u);
v___x_2518_ = lean_nat_mul(v___x_2517_, v_size_2511_);
v___x_2519_ = lean_nat_dec_lt(v___x_2518_, v_size_2512_);
lean_dec(v___x_2518_);
if (v___x_2519_ == 0)
{
lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2523_; 
lean_dec(v_l_2515_);
v___x_2520_ = lean_nat_add(v___x_2510_, v_size_2511_);
v___x_2521_ = lean_nat_add(v___x_2520_, v_size_2512_);
lean_dec(v___x_2520_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 4, v_impl_2509_);
lean_ctor_set(v___x_2375_, 0, v___x_2521_);
v___x_2523_ = v___x_2375_;
goto v_reusejp_2522_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v___x_2521_);
lean_ctor_set(v_reuseFailAlloc_2524_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2524_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2524_, 3, v_l_2372_);
lean_ctor_set(v_reuseFailAlloc_2524_, 4, v_impl_2509_);
v___x_2523_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2522_;
}
v_reusejp_2522_:
{
return v___x_2523_;
}
}
else
{
lean_object* v___x_2526_; uint8_t v_isShared_2527_; uint8_t v_isSharedCheck_2579_; 
lean_inc(v_r_2516_);
lean_inc(v_v_2514_);
lean_inc(v_k_2513_);
lean_inc(v_size_2512_);
v_isSharedCheck_2579_ = !lean_is_exclusive(v_impl_2509_);
if (v_isSharedCheck_2579_ == 0)
{
lean_object* v_unused_2580_; lean_object* v_unused_2581_; lean_object* v_unused_2582_; lean_object* v_unused_2583_; lean_object* v_unused_2584_; 
v_unused_2580_ = lean_ctor_get(v_impl_2509_, 4);
lean_dec(v_unused_2580_);
v_unused_2581_ = lean_ctor_get(v_impl_2509_, 3);
lean_dec(v_unused_2581_);
v_unused_2582_ = lean_ctor_get(v_impl_2509_, 2);
lean_dec(v_unused_2582_);
v_unused_2583_ = lean_ctor_get(v_impl_2509_, 1);
lean_dec(v_unused_2583_);
v_unused_2584_ = lean_ctor_get(v_impl_2509_, 0);
lean_dec(v_unused_2584_);
v___x_2526_ = v_impl_2509_;
v_isShared_2527_ = v_isSharedCheck_2579_;
goto v_resetjp_2525_;
}
else
{
lean_dec(v_impl_2509_);
v___x_2526_ = lean_box(0);
v_isShared_2527_ = v_isSharedCheck_2579_;
goto v_resetjp_2525_;
}
v_resetjp_2525_:
{
lean_object* v_size_2528_; lean_object* v_k_2529_; lean_object* v_v_2530_; lean_object* v_l_2531_; lean_object* v_r_2532_; lean_object* v_size_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; uint8_t v___x_2536_; 
v_size_2528_ = lean_ctor_get(v_l_2515_, 0);
v_k_2529_ = lean_ctor_get(v_l_2515_, 1);
v_v_2530_ = lean_ctor_get(v_l_2515_, 2);
v_l_2531_ = lean_ctor_get(v_l_2515_, 3);
v_r_2532_ = lean_ctor_get(v_l_2515_, 4);
v_size_2533_ = lean_ctor_get(v_r_2516_, 0);
v___x_2534_ = lean_unsigned_to_nat(2u);
v___x_2535_ = lean_nat_mul(v___x_2534_, v_size_2533_);
v___x_2536_ = lean_nat_dec_lt(v_size_2528_, v___x_2535_);
lean_dec(v___x_2535_);
if (v___x_2536_ == 0)
{
lean_object* v___x_2538_; uint8_t v_isShared_2539_; uint8_t v_isSharedCheck_2564_; 
lean_inc(v_r_2532_);
lean_inc(v_l_2531_);
lean_inc(v_v_2530_);
lean_inc(v_k_2529_);
v_isSharedCheck_2564_ = !lean_is_exclusive(v_l_2515_);
if (v_isSharedCheck_2564_ == 0)
{
lean_object* v_unused_2565_; lean_object* v_unused_2566_; lean_object* v_unused_2567_; lean_object* v_unused_2568_; lean_object* v_unused_2569_; 
v_unused_2565_ = lean_ctor_get(v_l_2515_, 4);
lean_dec(v_unused_2565_);
v_unused_2566_ = lean_ctor_get(v_l_2515_, 3);
lean_dec(v_unused_2566_);
v_unused_2567_ = lean_ctor_get(v_l_2515_, 2);
lean_dec(v_unused_2567_);
v_unused_2568_ = lean_ctor_get(v_l_2515_, 1);
lean_dec(v_unused_2568_);
v_unused_2569_ = lean_ctor_get(v_l_2515_, 0);
lean_dec(v_unused_2569_);
v___x_2538_ = v_l_2515_;
v_isShared_2539_ = v_isSharedCheck_2564_;
goto v_resetjp_2537_;
}
else
{
lean_dec(v_l_2515_);
v___x_2538_ = lean_box(0);
v_isShared_2539_ = v_isSharedCheck_2564_;
goto v_resetjp_2537_;
}
v_resetjp_2537_:
{
lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___y_2543_; lean_object* v___y_2544_; lean_object* v___y_2545_; lean_object* v___y_2554_; 
v___x_2540_ = lean_nat_add(v___x_2510_, v_size_2511_);
v___x_2541_ = lean_nat_add(v___x_2540_, v_size_2512_);
lean_dec(v_size_2512_);
if (!lean_is_scalar(v_l_2531_))
{
lean_object* v_size_2562_; 
v_size_2562_ = lean_ctor_get(v_l_2531_, 0);
lean_inc(v_size_2562_);
v___y_2554_ = v_size_2562_;
goto v___jp_2553_;
}
else
{
lean_object* v___x_2563_; 
v___x_2563_ = lean_unsigned_to_nat(0u);
v___y_2554_ = v___x_2563_;
goto v___jp_2553_;
}
v___jp_2542_:
{
lean_object* v___x_2546_; lean_object* v___x_2548_; 
v___x_2546_ = lean_nat_add(v___y_2543_, v___y_2545_);
lean_dec(v___y_2545_);
lean_dec(v___y_2543_);
if (v_isShared_2539_ == 0)
{
lean_ctor_set(v___x_2538_, 4, v_r_2516_);
lean_ctor_set(v___x_2538_, 3, v_r_2532_);
lean_ctor_set(v___x_2538_, 2, v_v_2514_);
lean_ctor_set(v___x_2538_, 1, v_k_2513_);
lean_ctor_set(v___x_2538_, 0, v___x_2546_);
v___x_2548_ = v___x_2538_;
goto v_reusejp_2547_;
}
else
{
lean_object* v_reuseFailAlloc_2552_; 
v_reuseFailAlloc_2552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2552_, 0, v___x_2546_);
lean_ctor_set(v_reuseFailAlloc_2552_, 1, v_k_2513_);
lean_ctor_set(v_reuseFailAlloc_2552_, 2, v_v_2514_);
lean_ctor_set(v_reuseFailAlloc_2552_, 3, v_r_2532_);
lean_ctor_set(v_reuseFailAlloc_2552_, 4, v_r_2516_);
v___x_2548_ = v_reuseFailAlloc_2552_;
goto v_reusejp_2547_;
}
v_reusejp_2547_:
{
lean_object* v___x_2550_; 
if (v_isShared_2527_ == 0)
{
lean_ctor_set(v___x_2526_, 4, v___x_2548_);
lean_ctor_set(v___x_2526_, 3, v___y_2544_);
lean_ctor_set(v___x_2526_, 2, v_v_2530_);
lean_ctor_set(v___x_2526_, 1, v_k_2529_);
lean_ctor_set(v___x_2526_, 0, v___x_2541_);
v___x_2550_ = v___x_2526_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2551_; 
v_reuseFailAlloc_2551_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2551_, 0, v___x_2541_);
lean_ctor_set(v_reuseFailAlloc_2551_, 1, v_k_2529_);
lean_ctor_set(v_reuseFailAlloc_2551_, 2, v_v_2530_);
lean_ctor_set(v_reuseFailAlloc_2551_, 3, v___y_2544_);
lean_ctor_set(v_reuseFailAlloc_2551_, 4, v___x_2548_);
v___x_2550_ = v_reuseFailAlloc_2551_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
return v___x_2550_;
}
}
}
v___jp_2553_:
{
lean_object* v___x_2555_; lean_object* v___x_2557_; 
v___x_2555_ = lean_nat_add(v___x_2540_, v___y_2554_);
lean_dec(v___y_2554_);
lean_dec(v___x_2540_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 4, v_l_2531_);
lean_ctor_set(v___x_2375_, 0, v___x_2555_);
v___x_2557_ = v___x_2375_;
goto v_reusejp_2556_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v___x_2555_);
lean_ctor_set(v_reuseFailAlloc_2561_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2561_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2561_, 3, v_l_2372_);
lean_ctor_set(v_reuseFailAlloc_2561_, 4, v_l_2531_);
v___x_2557_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2556_;
}
v_reusejp_2556_:
{
lean_object* v___x_2558_; 
v___x_2558_ = lean_nat_add(v___x_2510_, v_size_2533_);
if (!lean_is_scalar(v_r_2532_))
{
lean_object* v_size_2559_; 
v_size_2559_ = lean_ctor_get(v_r_2532_, 0);
lean_inc(v_size_2559_);
v___y_2543_ = v___x_2558_;
v___y_2544_ = v___x_2557_;
v___y_2545_ = v_size_2559_;
goto v___jp_2542_;
}
else
{
lean_object* v___x_2560_; 
v___x_2560_ = lean_unsigned_to_nat(0u);
v___y_2543_ = v___x_2558_;
v___y_2544_ = v___x_2557_;
v___y_2545_ = v___x_2560_;
goto v___jp_2542_;
}
}
}
}
}
else
{
lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2574_; 
v___x_2570_ = lean_nat_add(v___x_2510_, v_size_2511_);
v___x_2571_ = lean_nat_add(v___x_2570_, v_size_2512_);
lean_dec(v_size_2512_);
v___x_2572_ = lean_nat_add(v___x_2570_, v_size_2528_);
lean_dec(v___x_2570_);
if (v_isShared_2527_ == 0)
{
lean_ctor_set(v___x_2526_, 4, v_l_2515_);
lean_ctor_set(v___x_2526_, 3, v_l_2372_);
lean_ctor_set(v___x_2526_, 2, v_v_2371_);
lean_ctor_set(v___x_2526_, 1, v_k_2370_);
lean_ctor_set(v___x_2526_, 0, v___x_2572_);
v___x_2574_ = v___x_2526_;
goto v_reusejp_2573_;
}
else
{
lean_object* v_reuseFailAlloc_2578_; 
v_reuseFailAlloc_2578_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2578_, 0, v___x_2572_);
lean_ctor_set(v_reuseFailAlloc_2578_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2578_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2578_, 3, v_l_2372_);
lean_ctor_set(v_reuseFailAlloc_2578_, 4, v_l_2515_);
v___x_2574_ = v_reuseFailAlloc_2578_;
goto v_reusejp_2573_;
}
v_reusejp_2573_:
{
lean_object* v___x_2576_; 
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 4, v_r_2516_);
lean_ctor_set(v___x_2375_, 3, v___x_2574_);
lean_ctor_set(v___x_2375_, 2, v_v_2514_);
lean_ctor_set(v___x_2375_, 1, v_k_2513_);
lean_ctor_set(v___x_2375_, 0, v___x_2571_);
v___x_2576_ = v___x_2375_;
goto v_reusejp_2575_;
}
else
{
lean_object* v_reuseFailAlloc_2577_; 
v_reuseFailAlloc_2577_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2577_, 0, v___x_2571_);
lean_ctor_set(v_reuseFailAlloc_2577_, 1, v_k_2513_);
lean_ctor_set(v_reuseFailAlloc_2577_, 2, v_v_2514_);
lean_ctor_set(v_reuseFailAlloc_2577_, 3, v___x_2574_);
lean_ctor_set(v_reuseFailAlloc_2577_, 4, v_r_2516_);
v___x_2576_ = v_reuseFailAlloc_2577_;
goto v_reusejp_2575_;
}
v_reusejp_2575_:
{
return v___x_2576_;
}
}
}
}
}
}
else
{
lean_object* v_l_2585_; 
v_l_2585_ = lean_ctor_get(v_impl_2509_, 3);
lean_inc(v_l_2585_);
if (!lean_is_scalar(v_l_2585_))
{
lean_object* v_r_2586_; lean_object* v_k_2587_; lean_object* v_v_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2611_; 
v_r_2586_ = lean_ctor_get(v_impl_2509_, 4);
v_k_2587_ = lean_ctor_get(v_impl_2509_, 1);
v_v_2588_ = lean_ctor_get(v_impl_2509_, 2);
v_isSharedCheck_2611_ = !lean_is_exclusive(v_impl_2509_);
if (v_isSharedCheck_2611_ == 0)
{
lean_object* v_unused_2612_; lean_object* v_unused_2613_; 
v_unused_2612_ = lean_ctor_get(v_impl_2509_, 3);
lean_dec(v_unused_2612_);
v_unused_2613_ = lean_ctor_get(v_impl_2509_, 0);
lean_dec(v_unused_2613_);
v___x_2590_ = v_impl_2509_;
v_isShared_2591_ = v_isSharedCheck_2611_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_r_2586_);
lean_inc(v_v_2588_);
lean_inc(v_k_2587_);
lean_dec(v_impl_2509_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2611_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v_k_2592_; lean_object* v_v_2593_; lean_object* v___x_2595_; uint8_t v_isShared_2596_; uint8_t v_isSharedCheck_2607_; 
v_k_2592_ = lean_ctor_get(v_l_2585_, 1);
v_v_2593_ = lean_ctor_get(v_l_2585_, 2);
v_isSharedCheck_2607_ = !lean_is_exclusive(v_l_2585_);
if (v_isSharedCheck_2607_ == 0)
{
lean_object* v_unused_2608_; lean_object* v_unused_2609_; lean_object* v_unused_2610_; 
v_unused_2608_ = lean_ctor_get(v_l_2585_, 4);
lean_dec(v_unused_2608_);
v_unused_2609_ = lean_ctor_get(v_l_2585_, 3);
lean_dec(v_unused_2609_);
v_unused_2610_ = lean_ctor_get(v_l_2585_, 0);
lean_dec(v_unused_2610_);
v___x_2595_ = v_l_2585_;
v_isShared_2596_ = v_isSharedCheck_2607_;
goto v_resetjp_2594_;
}
else
{
lean_inc(v_v_2593_);
lean_inc(v_k_2592_);
lean_dec(v_l_2585_);
v___x_2595_ = lean_box(0);
v_isShared_2596_ = v_isSharedCheck_2607_;
goto v_resetjp_2594_;
}
v_resetjp_2594_:
{
lean_object* v___x_2597_; lean_object* v___x_2599_; 
v___x_2597_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2586_, 2);
if (v_isShared_2596_ == 0)
{
lean_ctor_set(v___x_2595_, 4, v_r_2586_);
lean_ctor_set(v___x_2595_, 3, v_r_2586_);
lean_ctor_set(v___x_2595_, 2, v_v_2371_);
lean_ctor_set(v___x_2595_, 1, v_k_2370_);
lean_ctor_set(v___x_2595_, 0, v___x_2510_);
v___x_2599_ = v___x_2595_;
goto v_reusejp_2598_;
}
else
{
lean_object* v_reuseFailAlloc_2606_; 
v_reuseFailAlloc_2606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2606_, 0, v___x_2510_);
lean_ctor_set(v_reuseFailAlloc_2606_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2606_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2606_, 3, v_r_2586_);
lean_ctor_set(v_reuseFailAlloc_2606_, 4, v_r_2586_);
v___x_2599_ = v_reuseFailAlloc_2606_;
goto v_reusejp_2598_;
}
v_reusejp_2598_:
{
lean_object* v___x_2601_; 
lean_inc(v_r_2586_);
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 3, v_r_2586_);
lean_ctor_set(v___x_2590_, 0, v___x_2510_);
v___x_2601_ = v___x_2590_;
goto v_reusejp_2600_;
}
else
{
lean_object* v_reuseFailAlloc_2605_; 
v_reuseFailAlloc_2605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2605_, 0, v___x_2510_);
lean_ctor_set(v_reuseFailAlloc_2605_, 1, v_k_2587_);
lean_ctor_set(v_reuseFailAlloc_2605_, 2, v_v_2588_);
lean_ctor_set(v_reuseFailAlloc_2605_, 3, v_r_2586_);
lean_ctor_set(v_reuseFailAlloc_2605_, 4, v_r_2586_);
v___x_2601_ = v_reuseFailAlloc_2605_;
goto v_reusejp_2600_;
}
v_reusejp_2600_:
{
lean_object* v___x_2603_; 
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 4, v___x_2601_);
lean_ctor_set(v___x_2375_, 3, v___x_2599_);
lean_ctor_set(v___x_2375_, 2, v_v_2593_);
lean_ctor_set(v___x_2375_, 1, v_k_2592_);
lean_ctor_set(v___x_2375_, 0, v___x_2597_);
v___x_2603_ = v___x_2375_;
goto v_reusejp_2602_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v___x_2597_);
lean_ctor_set(v_reuseFailAlloc_2604_, 1, v_k_2592_);
lean_ctor_set(v_reuseFailAlloc_2604_, 2, v_v_2593_);
lean_ctor_set(v_reuseFailAlloc_2604_, 3, v___x_2599_);
lean_ctor_set(v_reuseFailAlloc_2604_, 4, v___x_2601_);
v___x_2603_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2602_;
}
v_reusejp_2602_:
{
return v___x_2603_;
}
}
}
}
}
}
else
{
lean_object* v_r_2614_; 
v_r_2614_ = lean_ctor_get(v_impl_2509_, 4);
lean_inc(v_r_2614_);
if (!lean_is_scalar(v_r_2614_))
{
lean_object* v_k_2615_; lean_object* v_v_2616_; lean_object* v___x_2618_; uint8_t v_isShared_2619_; uint8_t v_isSharedCheck_2627_; 
v_k_2615_ = lean_ctor_get(v_impl_2509_, 1);
v_v_2616_ = lean_ctor_get(v_impl_2509_, 2);
v_isSharedCheck_2627_ = !lean_is_exclusive(v_impl_2509_);
if (v_isSharedCheck_2627_ == 0)
{
lean_object* v_unused_2628_; lean_object* v_unused_2629_; lean_object* v_unused_2630_; 
v_unused_2628_ = lean_ctor_get(v_impl_2509_, 4);
lean_dec(v_unused_2628_);
v_unused_2629_ = lean_ctor_get(v_impl_2509_, 3);
lean_dec(v_unused_2629_);
v_unused_2630_ = lean_ctor_get(v_impl_2509_, 0);
lean_dec(v_unused_2630_);
v___x_2618_ = v_impl_2509_;
v_isShared_2619_ = v_isSharedCheck_2627_;
goto v_resetjp_2617_;
}
else
{
lean_inc(v_v_2616_);
lean_inc(v_k_2615_);
lean_dec(v_impl_2509_);
v___x_2618_ = lean_box(0);
v_isShared_2619_ = v_isSharedCheck_2627_;
goto v_resetjp_2617_;
}
v_resetjp_2617_:
{
lean_object* v___x_2620_; lean_object* v___x_2622_; 
v___x_2620_ = lean_unsigned_to_nat(3u);
if (v_isShared_2619_ == 0)
{
lean_ctor_set(v___x_2618_, 4, v_l_2585_);
lean_ctor_set(v___x_2618_, 2, v_v_2371_);
lean_ctor_set(v___x_2618_, 1, v_k_2370_);
lean_ctor_set(v___x_2618_, 0, v___x_2510_);
v___x_2622_ = v___x_2618_;
goto v_reusejp_2621_;
}
else
{
lean_object* v_reuseFailAlloc_2626_; 
v_reuseFailAlloc_2626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2626_, 0, v___x_2510_);
lean_ctor_set(v_reuseFailAlloc_2626_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2626_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2626_, 3, v_l_2585_);
lean_ctor_set(v_reuseFailAlloc_2626_, 4, v_l_2585_);
v___x_2622_ = v_reuseFailAlloc_2626_;
goto v_reusejp_2621_;
}
v_reusejp_2621_:
{
lean_object* v___x_2624_; 
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 4, v_r_2614_);
lean_ctor_set(v___x_2375_, 3, v___x_2622_);
lean_ctor_set(v___x_2375_, 2, v_v_2616_);
lean_ctor_set(v___x_2375_, 1, v_k_2615_);
lean_ctor_set(v___x_2375_, 0, v___x_2620_);
v___x_2624_ = v___x_2375_;
goto v_reusejp_2623_;
}
else
{
lean_object* v_reuseFailAlloc_2625_; 
v_reuseFailAlloc_2625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2625_, 0, v___x_2620_);
lean_ctor_set(v_reuseFailAlloc_2625_, 1, v_k_2615_);
lean_ctor_set(v_reuseFailAlloc_2625_, 2, v_v_2616_);
lean_ctor_set(v_reuseFailAlloc_2625_, 3, v___x_2622_);
lean_ctor_set(v_reuseFailAlloc_2625_, 4, v_r_2614_);
v___x_2624_ = v_reuseFailAlloc_2625_;
goto v_reusejp_2623_;
}
v_reusejp_2623_:
{
return v___x_2624_;
}
}
}
}
else
{
lean_object* v___x_2631_; lean_object* v___x_2633_; 
v___x_2631_ = lean_unsigned_to_nat(2u);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 4, v_impl_2509_);
lean_ctor_set(v___x_2375_, 3, v_r_2614_);
lean_ctor_set(v___x_2375_, 0, v___x_2631_);
v___x_2633_ = v___x_2375_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v___x_2631_);
lean_ctor_set(v_reuseFailAlloc_2634_, 1, v_k_2370_);
lean_ctor_set(v_reuseFailAlloc_2634_, 2, v_v_2371_);
lean_ctor_set(v_reuseFailAlloc_2634_, 3, v_r_2614_);
lean_ctor_set(v_reuseFailAlloc_2634_, 4, v_impl_2509_);
v___x_2633_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
return v___x_2633_;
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
lean_object* v___x_2636_; lean_object* v___x_2637_; 
v___x_2636_ = lean_unsigned_to_nat(1u);
v___x_2637_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2637_, 0, v___x_2636_);
lean_ctor_set(v___x_2637_, 1, v_k_2366_);
lean_ctor_set(v___x_2637_, 2, v_v_2367_);
lean_ctor_set(v___x_2637_, 3, v_t_2368_);
lean_ctor_set(v___x_2637_, 4, v_t_2368_);
return v___x_2637_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(lean_object* v_as_2638_, size_t v_sz_2639_, size_t v_i_2640_, lean_object* v_b_2641_){
_start:
{
uint8_t v___x_2643_; 
v___x_2643_ = lean_usize_dec_lt(v_i_2640_, v_sz_2639_);
if (v___x_2643_ == 0)
{
uint8_t v_tag_2644_; 
v_tag_2644_ = 0;
struct lean_results_1 _res = {v_b_2641_, v_tag_2644_};
return _res;
}
else
{
lean_object* v_fst_2645_; lean_object* v_snd_2646_; lean_object* v___x_2648_; uint8_t v_isShared_2649_; uint8_t v_isSharedCheck_2661_; 
v_fst_2645_ = lean_ctor_get(v_b_2641_, 0);
v_snd_2646_ = lean_ctor_get(v_b_2641_, 1);
v_isSharedCheck_2661_ = !lean_is_exclusive(v_b_2641_);
if (v_isSharedCheck_2661_ == 0)
{
v___x_2648_ = v_b_2641_;
v_isShared_2649_ = v_isSharedCheck_2661_;
goto v_resetjp_2647_;
}
else
{
lean_inc(v_snd_2646_);
lean_inc(v_fst_2645_);
lean_dec(v_b_2641_);
v___x_2648_ = lean_box(0);
v_isShared_2649_ = v_isSharedCheck_2661_;
goto v_resetjp_2647_;
}
v_resetjp_2647_:
{
lean_object* v_a_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2655_; 
v_a_2650_ = lean_array_uget_borrowed(v_as_2638_, v_i_2640_);
lean_inc(v_snd_2646_);
lean_inc(v_a_2650_);
v___x_2651_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_a_2650_, v_snd_2646_, v_fst_2645_);
v___x_2652_ = lean_unsigned_to_nat(1u);
v___x_2653_ = lean_nat_add(v_snd_2646_, v___x_2652_);
lean_dec(v_snd_2646_);
if (v_isShared_2649_ == 0)
{
lean_ctor_set(v___x_2648_, 1, v___x_2653_);
lean_ctor_set(v___x_2648_, 0, v___x_2651_);
v___x_2655_ = v___x_2648_;
goto v_reusejp_2654_;
}
else
{
lean_object* v_reuseFailAlloc_2660_; 
v_reuseFailAlloc_2660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2660_, 0, v___x_2651_);
lean_ctor_set(v_reuseFailAlloc_2660_, 1, v___x_2653_);
v___x_2655_ = v_reuseFailAlloc_2660_;
goto v_reusejp_2654_;
}
v_reusejp_2654_:
{
size_t v___x_2656_; size_t v___x_2657_; 
v___x_2656_ = ((size_t)1ULL);
v___x_2657_ = lean_usize_add(v_i_2640_, v___x_2656_);
v_i_2640_ = v___x_2657_;
v_b_2641_ = v___x_2655_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg___boxed(lean_object* v_as_2662_, lean_object* v_sz_2663_, lean_object* v_i_2664_, lean_object* v_b_2665_, lean_object* v___y_2666_){
_start:
{
size_t v_sz_boxed_2667_; size_t v_i_boxed_2668_; lean_object* v_res_2669_; 
v_sz_boxed_2667_ = lean_unbox_usize(v_sz_2663_);
lean_dec(v_sz_2663_);
v_i_boxed_2668_ = lean_unbox_usize(v_i_2664_);
lean_dec(v_i_2664_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(v_as_2662_, v_sz_boxed_2667_, v_i_boxed_2668_, v_b_2665_);
v_res_2669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2669_, 0, _res.v0);
}
lean_dec_ref(v_as_2662_);
return v_res_2669_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2(size_t v_sz_2670_, size_t v_i_2671_, lean_object* v_bs_2672_){
_start:
{
uint8_t v___x_2673_; 
v___x_2673_ = lean_usize_dec_lt(v_i_2671_, v_sz_2670_);
if (v___x_2673_ == 0)
{
return v_bs_2672_;
}
else
{
lean_object* v_v_2674_; lean_object* v___x_2675_; lean_object* v_bs_x27_2676_; lean_object* v___x_2677_; size_t v___x_2678_; size_t v___x_2679_; lean_object* v___x_2680_; 
v_v_2674_ = lean_array_uget(v_bs_2672_, v_i_2671_);
v___x_2675_ = lean_unsigned_to_nat(0u);
v_bs_x27_2676_ = lean_array_uset(v_bs_2672_, v_i_2671_, v___x_2675_);
v___x_2677_ = l_Lean_Expr_fvarId_x21(v_v_2674_);
lean_dec(v_v_2674_);
v___x_2678_ = ((size_t)1ULL);
v___x_2679_ = lean_usize_add(v_i_2671_, v___x_2678_);
v___x_2680_ = lean_array_uset(v_bs_x27_2676_, v_i_2671_, v___x_2677_);
v_i_2671_ = v___x_2679_;
v_bs_2672_ = v___x_2680_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2___boxed(lean_object* v_sz_2682_, lean_object* v_i_2683_, lean_object* v_bs_2684_){
_start:
{
size_t v_sz_boxed_2685_; size_t v_i_boxed_2686_; lean_object* v_res_2687_; 
v_sz_boxed_2685_ = lean_unbox_usize(v_sz_2682_);
lean_dec(v_sz_2682_);
v_i_boxed_2686_ = lean_unbox_usize(v_i_2683_);
lean_dec(v_i_2683_);
v_res_2687_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2(v_sz_boxed_2685_, v_i_boxed_2686_, v_bs_2684_);
return v_res_2687_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(lean_object* v_f_2688_, lean_object* v_a_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_){
_start:
{
lean_object* v___y_2698_; lean_object* v___x_2702_; uint8_t v_debug_2703_; 
v___x_2702_ = lean_st_ref_get(v___y_2691_);
v_debug_2703_ = lean_ctor_get_uint8(v___x_2702_, sizeof(void*)*13);
lean_dec(v___x_2702_);
if (v_debug_2703_ == 0)
{
v___y_2698_ = v___y_2691_;
goto v___jp_2697_;
}
else
{
lean_object* v___y_2704_; uint8_t v___y_2705_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_2688_, v___y_2690_, v___y_2691_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_);
v___y_2704_ = _res.v0;
v___y_2705_ = _res.v1;
}
if (v___y_2705_ == 0)
{
lean_object* v___y_2706_; uint8_t v___y_2707_; 
lean_dec(v___y_2704_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_2689_, v___y_2690_, v___y_2691_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_);
v___y_2706_ = _res.v0;
v___y_2707_ = _res.v1;
}
if (v___y_2707_ == 0)
{
lean_dec(v___y_2706_);
v___y_2698_ = v___y_2691_;
goto v___jp_2697_;
}
else
{
uint8_t v_tag_2708_; 
lean_dec_ref(v_a_2689_);
lean_dec_ref(v_f_2688_);
v_tag_2708_ = 1;
struct lean_results_1 _res = {v___y_2706_, v_tag_2708_};
return _res;
}
}
else
{
uint8_t v_tag_2709_; 
lean_dec_ref(v_a_2689_);
lean_dec_ref(v_f_2688_);
v_tag_2709_ = 1;
struct lean_results_1 _res = {v___y_2704_, v_tag_2709_};
return _res;
}
}
v___jp_2697_:
{
lean_object* v___x_2699_; 
v___x_2699_ = l_Lean_Expr_app___override(v_f_2688_, v_a_2689_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2699_, v___y_2698_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg___boxed(lean_object* v_f_2710_, lean_object* v_a_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_){
_start:
{
lean_object* v_res_2719_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(v_f_2710_, v_a_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_);
v_res_2719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2719_, 0, _res.v0);
}
lean_dec(v___y_2717_);
lean_dec_ref(v___y_2716_);
lean_dec(v___y_2715_);
lean_dec_ref(v___y_2714_);
lean_dec(v___y_2713_);
lean_dec_ref(v___y_2712_);
return v_res_2719_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0(lean_object* v_body_2726_, lean_object* v_binderType_2727_, lean_object* v_binderName_2728_, uint8_t v_binderInfo_2729_, lean_object* v_e_2730_, lean_object* v_x_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_){
_start:
{
lean_object* v_universalFVars_2741_; lean_object* v_depth_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; size_t v_sz_2746_; lean_object* v___x_2747_; size_t v___x_2748_; lean_object* v_fvars_2749_; lean_object* v___x_2750_; size_t v_sz_2751_; lean_object* v___y_2752_; uint8_t v___y_2753_; 
v_universalFVars_2741_ = lean_ctor_get(v___y_2732_, 0);
v_depth_2742_ = lean_ctor_get(v___y_2732_, 1);
v___x_2743_ = lean_unsigned_to_nat(1u);
v___x_2744_ = lean_mk_empty_array_with_capacity(v___x_2743_);
lean_inc_ref(v_x_2731_);
v___x_2745_ = lean_array_push(v___x_2744_, v_x_2731_);
v_sz_2746_ = lean_array_size(v___x_2745_);
v___x_2747_ = lean_expr_instantiate1(v_body_2726_, v_x_2731_);
lean_dec_ref(v_x_2731_);
v___x_2748_ = ((size_t)0ULL);
lean_inc_ref(v___x_2745_);
v_fvars_2749_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2(v_sz_2746_, v___x_2748_, v___x_2745_);
lean_inc(v_depth_2742_);
lean_inc(v_universalFVars_2741_);
v___x_2750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2750_, 0, v_universalFVars_2741_);
lean_ctor_set(v___x_2750_, 1, v_depth_2742_);
v_sz_2751_ = lean_array_size(v_fvars_2749_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(v_fvars_2749_, v_sz_2751_, v___x_2748_, v___x_2750_);
v___y_2752_ = _res.v0;
v___y_2753_ = _res.v1;
}
lean_dec_ref(v_fvars_2749_);
if (v___y_2753_ == 0)
{
lean_object* v_fst_2754_; lean_object* v_snd_2755_; lean_object* v___x_2757_; uint8_t v_isShared_2758_; uint8_t v_isSharedCheck_2815_; 
v_fst_2754_ = lean_ctor_get(v___y_2752_, 0);
v_snd_2755_ = lean_ctor_get(v___y_2752_, 1);
v_isSharedCheck_2815_ = !lean_is_exclusive(v___y_2752_);
if (v_isSharedCheck_2815_ == 0)
{
v___x_2757_ = v___y_2752_;
v_isShared_2758_ = v_isSharedCheck_2815_;
goto v_resetjp_2756_;
}
else
{
lean_inc(v_snd_2755_);
lean_inc(v_fst_2754_);
lean_dec(v___y_2752_);
v___x_2757_ = lean_box(0);
v_isShared_2758_ = v_isSharedCheck_2815_;
goto v_resetjp_2756_;
}
v_resetjp_2756_:
{
lean_object* v___x_2760_; 
if (v_isShared_2758_ == 0)
{
v___x_2760_ = v___x_2757_;
goto v_reusejp_2759_;
}
else
{
lean_object* v_reuseFailAlloc_2814_; 
v_reuseFailAlloc_2814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2814_, 0, v_fst_2754_);
lean_ctor_set(v_reuseFailAlloc_2814_, 1, v_snd_2755_);
v___x_2760_ = v_reuseFailAlloc_2814_;
goto v_reusejp_2759_;
}
v_reusejp_2759_:
{
lean_object* v___y_2761_; uint8_t v___y_2762_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v___x_2747_, v___x_2760_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_);
v___y_2761_ = _res.v0;
v___y_2762_ = _res.v1;
}
lean_dec_ref(v___x_2760_);
if (v___y_2762_ == 0)
{
lean_object* v_snd_2763_; 
v_snd_2763_ = lean_ctor_get(v___y_2761_, 1);
lean_inc(v_snd_2763_);
if (lean_obj_tag(v_snd_2763_) == 1)
{
lean_object* v_fst_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2801_; 
lean_dec_ref(v_e_2730_);
v_fst_2764_ = lean_ctor_get(v___y_2761_, 0);
v_isSharedCheck_2801_ = !lean_is_exclusive(v___y_2761_);
if (v_isSharedCheck_2801_ == 0)
{
lean_object* v_unused_2802_; 
v_unused_2802_ = lean_ctor_get(v___y_2761_, 1);
lean_dec(v_unused_2802_);
v___x_2766_ = v___y_2761_;
v_isShared_2767_ = v_isSharedCheck_2801_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_fst_2764_);
lean_dec(v___y_2761_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2801_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v_val_2768_; lean_object* v___x_2770_; uint8_t v_isShared_2771_; uint8_t v_isSharedCheck_2800_; 
v_val_2768_ = lean_ctor_get(v_snd_2763_, 0);
v_isSharedCheck_2800_ = !lean_is_exclusive(v_snd_2763_);
if (v_isSharedCheck_2800_ == 0)
{
v___x_2770_ = v_snd_2763_;
v_isShared_2771_ = v_isSharedCheck_2800_;
goto v_resetjp_2769_;
}
else
{
lean_inc(v_val_2768_);
lean_dec(v_snd_2763_);
v___x_2770_ = lean_box(0);
v_isShared_2771_ = v_isSharedCheck_2800_;
goto v_resetjp_2769_;
}
v_resetjp_2769_:
{
lean_object* v___y_2772_; uint8_t v___y_2773_; 
lean_inc_ref(v_binderType_2727_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_2727_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_);
v___y_2772_ = _res.v0;
v___y_2773_ = _res.v1;
}
if (v___y_2773_ == 0)
{
uint8_t v___x_2774_; uint8_t v___x_2775_; uint8_t v___x_2776_; lean_object* v___y_2777_; uint8_t v___y_2778_; 
v___x_2774_ = 0;
v___x_2775_ = 1;
v___x_2776_ = 1;
lean_inc(v_fst_2764_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2745_, v_fst_2764_, v___x_2774_, v___x_2775_, v___x_2774_, v___x_2775_, v___x_2776_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_);
v___y_2777_ = _res.v0;
v___y_2778_ = _res.v1;
}
if (v___y_2778_ == 0)
{
lean_object* v___y_2779_; uint8_t v___y_2780_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2745_, v_val_2768_, v___x_2774_, v___x_2775_, v___x_2774_, v___x_2775_, v___x_2776_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_);
v___y_2779_ = _res.v0;
v___y_2780_ = _res.v1;
}
if (v___y_2780_ == 0)
{
lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___y_2787_; uint8_t v___y_2788_; 
v___x_2781_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1));
v___x_2782_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__2));
v___x_2783_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2783_, 0, v___y_2772_);
lean_ctor_set(v___x_2783_, 1, v___x_2782_);
v___x_2784_ = l_Lean_mkConst(v___x_2781_, v___x_2783_);
lean_inc_ref(v_binderType_2727_);
v___x_2785_ = l_Lean_Expr_lam___override(v_binderName_2728_, v_binderType_2727_, v_body_2726_, v_binderInfo_2729_);
v___x_2786_ = l_Lean_mkApp4(v___x_2784_, v_binderType_2727_, v___x_2785_, v___y_2777_, v___y_2779_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_2745_, v_fst_2764_, v___x_2774_, v___x_2775_, v___x_2775_, v___x_2776_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_);
v___y_2787_ = _res.v0;
v___y_2788_ = _res.v1;
}
lean_dec_ref(v___x_2745_);
if (v___y_2788_ == 0)
{
lean_object* v___x_2790_; 
if (v_isShared_2771_ == 0)
{
lean_ctor_set(v___x_2770_, 0, v___x_2786_);
v___x_2790_ = v___x_2770_;
goto v_reusejp_2789_;
}
else
{
lean_object* v_reuseFailAlloc_2795_; 
v_reuseFailAlloc_2795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2795_, 0, v___x_2786_);
v___x_2790_ = v_reuseFailAlloc_2795_;
goto v_reusejp_2789_;
}
v_reusejp_2789_:
{
lean_object* v___x_2792_; 
if (v_isShared_2767_ == 0)
{
lean_ctor_set(v___x_2766_, 1, v___x_2790_);
lean_ctor_set(v___x_2766_, 0, v___y_2787_);
v___x_2792_ = v___x_2766_;
goto v_reusejp_2791_;
}
else
{
lean_object* v_reuseFailAlloc_2794_; 
v_reuseFailAlloc_2794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2794_, 0, v___y_2787_);
lean_ctor_set(v_reuseFailAlloc_2794_, 1, v___x_2790_);
v___x_2792_ = v_reuseFailAlloc_2794_;
goto v_reusejp_2791_;
}
v_reusejp_2791_:
{
uint8_t v_tag_2793_; 
v_tag_2793_ = 0;
struct lean_results_1 _res = {v___x_2792_, v_tag_2793_};
return _res;
}
}
}
else
{
uint8_t v_tag_2796_; 
lean_dec_ref(v___x_2786_);
lean_del_object(v___x_2770_);
lean_del_object(v___x_2766_);
v_tag_2796_ = 1;
struct lean_results_1 _res = {v___y_2787_, v_tag_2796_};
return _res;
}
}
else
{
uint8_t v_tag_2797_; 
lean_dec(v___y_2777_);
lean_dec(v___y_2772_);
lean_del_object(v___x_2770_);
lean_del_object(v___x_2766_);
lean_dec(v_fst_2764_);
lean_dec_ref(v___x_2745_);
lean_dec(v_binderName_2728_);
lean_dec_ref(v_binderType_2727_);
lean_dec_ref(v_body_2726_);
v_tag_2797_ = 1;
struct lean_results_1 _res = {v___y_2779_, v_tag_2797_};
return _res;
}
}
else
{
uint8_t v_tag_2798_; 
lean_dec(v___y_2772_);
lean_del_object(v___x_2770_);
lean_dec(v_val_2768_);
lean_del_object(v___x_2766_);
lean_dec(v_fst_2764_);
lean_dec_ref(v___x_2745_);
lean_dec(v_binderName_2728_);
lean_dec_ref(v_binderType_2727_);
lean_dec_ref(v_body_2726_);
v_tag_2798_ = 1;
struct lean_results_1 _res = {v___y_2777_, v_tag_2798_};
return _res;
}
}
else
{
uint8_t v_tag_2799_; 
lean_del_object(v___x_2770_);
lean_dec(v_val_2768_);
lean_del_object(v___x_2766_);
lean_dec(v_fst_2764_);
lean_dec_ref(v___x_2745_);
lean_dec(v_binderName_2728_);
lean_dec_ref(v_binderType_2727_);
lean_dec_ref(v_body_2726_);
v_tag_2799_ = 1;
struct lean_results_1 _res = {v___y_2772_, v_tag_2799_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2804_; uint8_t v_isShared_2805_; uint8_t v_isSharedCheck_2811_; 
lean_dec(v_snd_2763_);
lean_dec_ref(v___x_2745_);
lean_dec(v_binderName_2728_);
lean_dec_ref(v_binderType_2727_);
lean_dec_ref(v_body_2726_);
v_isSharedCheck_2811_ = !lean_is_exclusive(v___y_2761_);
if (v_isSharedCheck_2811_ == 0)
{
lean_object* v_unused_2812_; lean_object* v_unused_2813_; 
v_unused_2812_ = lean_ctor_get(v___y_2761_, 1);
lean_dec(v_unused_2812_);
v_unused_2813_ = lean_ctor_get(v___y_2761_, 0);
lean_dec(v_unused_2813_);
v___x_2804_ = v___y_2761_;
v_isShared_2805_ = v_isSharedCheck_2811_;
goto v_resetjp_2803_;
}
else
{
lean_dec(v___y_2761_);
v___x_2804_ = lean_box(0);
v_isShared_2805_ = v_isSharedCheck_2811_;
goto v_resetjp_2803_;
}
v_resetjp_2803_:
{
lean_object* v___x_2806_; lean_object* v___x_2808_; 
v___x_2806_ = lean_box(0);
if (v_isShared_2805_ == 0)
{
lean_ctor_set(v___x_2804_, 1, v___x_2806_);
lean_ctor_set(v___x_2804_, 0, v_e_2730_);
v___x_2808_ = v___x_2804_;
goto v_reusejp_2807_;
}
else
{
lean_object* v_reuseFailAlloc_2810_; 
v_reuseFailAlloc_2810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2810_, 0, v_e_2730_);
lean_ctor_set(v_reuseFailAlloc_2810_, 1, v___x_2806_);
v___x_2808_ = v_reuseFailAlloc_2810_;
goto v_reusejp_2807_;
}
v_reusejp_2807_:
{
uint8_t v_tag_2809_; 
v_tag_2809_ = 0;
struct lean_results_1 _res = {v___x_2808_, v_tag_2809_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___x_2745_);
lean_dec_ref(v_e_2730_);
lean_dec(v_binderName_2728_);
lean_dec_ref(v_binderType_2727_);
lean_dec_ref(v_body_2726_);
struct lean_results_1 _res = {v___y_2761_, v___y_2762_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2816_; 
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v_e_2730_);
lean_dec(v_binderName_2728_);
lean_dec_ref(v_binderType_2727_);
lean_dec_ref(v_body_2726_);
v_tag_2816_ = 1;
struct lean_results_1 _res = {v___y_2752_, v_tag_2816_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___boxed(lean_object* v_body_2817_, lean_object* v_binderType_2818_, lean_object* v_binderName_2819_, lean_object* v_binderInfo_2820_, lean_object* v_e_2821_, lean_object* v_x_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_){
_start:
{
uint8_t v_binderInfo_26844__boxed_2832_; lean_object* v_res_2833_; 
v_binderInfo_26844__boxed_2832_ = lean_unbox(v_binderInfo_2820_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0(v_body_2817_, v_binderType_2818_, v_binderName_2819_, v_binderInfo_26844__boxed_2832_, v_e_2821_, v_x_2822_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_, v___y_2827_, v___y_2828_, v___y_2829_, v___y_2830_);
v_res_2833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2833_, 0, _res.v0);
}
lean_dec(v___y_2830_);
lean_dec_ref(v___y_2829_);
lean_dec(v___y_2828_);
lean_dec_ref(v___y_2827_);
lean_dec(v___y_2826_);
lean_dec_ref(v___y_2825_);
lean_dec(v___y_2824_);
lean_dec_ref(v___y_2823_);
return v_res_2833_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4(void){
_start:
{
lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; 
v___x_2840_ = lean_box(0);
v___x_2841_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1));
v___x_2842_ = l_Lean_mkConst(v___x_2841_, v___x_2840_);
return v___x_2842_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5(void){
_start:
{
lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; 
v___x_2843_ = lean_box(0);
v___x_2844_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__3));
v___x_2845_ = l_Lean_mkConst(v___x_2844_, v___x_2843_);
return v___x_2845_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15(void){
_start:
{
lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; 
v___x_2862_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3);
v___x_2863_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__14));
v___x_2864_ = l_Lean_mkConst(v___x_2863_, v___x_2862_);
return v___x_2864_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17(void){
_start:
{
lean_object* v___x_2866_; lean_object* v___x_2867_; 
v___x_2866_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__16));
v___x_2867_ = l_Lean_stringToMessageData(v___x_2866_);
return v___x_2867_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19(void){
_start:
{
lean_object* v___x_2869_; lean_object* v___x_2870_; 
v___x_2869_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__18));
v___x_2870_ = l_Lean_stringToMessageData(v___x_2869_);
return v___x_2870_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21(void){
_start:
{
lean_object* v___x_2872_; lean_object* v___x_2873_; 
v___x_2872_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__20));
v___x_2873_ = l_Lean_stringToMessageData(v___x_2872_);
return v___x_2873_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(lean_object* v_e_2874_, lean_object* v_a_2875_, lean_object* v_a_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_, lean_object* v_a_2881_, lean_object* v_a_2882_){
_start:
{
if (lean_ptr_tag(v_e_2874_) == 7)
{
lean_object* v_binderName_2888_; lean_object* v_binderType_2889_; lean_object* v_body_2890_; uint8_t v_binderInfo_2891_; lean_object* v___x_2892_; lean_object* v___f_2893_; uint8_t v___x_2894_; 
v_binderName_2888_ = lean_ctor_get(v_e_2874_, 0);
lean_inc_n(v_binderName_2888_, 2);
v_binderType_2889_ = lean_ctor_get(v_e_2874_, 1);
lean_inc_ref_n(v_binderType_2889_, 2);
v_body_2890_ = lean_ctor_get(v_e_2874_, 2);
lean_inc_ref(v_body_2890_);
v_binderInfo_2891_ = lean_ctor_get_uint8(v_e_2874_, sizeof(void*)*3 + 8);
v___x_2892_ = lean_box(v_binderInfo_2891_);
v___f_2893_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___boxed), 15, 5);
lean_closure_set(v___f_2893_, 0, v_body_2890_);
lean_closure_set(v___f_2893_, 1, v_binderType_2889_);
lean_closure_set(v___f_2893_, 2, v_binderName_2888_);
lean_closure_set(v___f_2893_, 3, v___x_2892_);
lean_closure_set(v___f_2893_, 4, v_e_2874_);
v___x_2894_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(v_binderName_2888_, v_binderInfo_2891_, v_binderType_2889_, v___f_2893_, v___x_2894_, v_a_2875_, v_a_2876_, v_a_2877_, v_a_2878_, v_a_2879_, v_a_2880_, v_a_2881_, v_a_2882_);
}
else
{
lean_object* v___y_2897_; uint8_t v___y_2898_; 
lean_inc_ref(v_e_2874_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2874_, v_a_2880_);
v___y_2897_ = _res.v0;
v___y_2898_ = _res.v1;
}
if (v___y_2898_ == 0)
{
lean_object* v___x_2899_; uint8_t v___x_2900_; 
v___x_2899_ = l_Lean_Expr_cleanupAnnotations(v___y_2897_);
lean_dec(v___y_2897_);
v___x_2900_ = l_Lean_Expr_isApp(v___x_2899_);
if (v___x_2900_ == 0)
{
lean_dec_ref(v___x_2899_);
goto v___jp_2884_;
}
else
{
lean_object* v___x_2901_; uint8_t v___x_2902_; 
v___x_2901_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2899_);
v___x_2902_ = l_Lean_Expr_isApp(v___x_2901_);
if (v___x_2902_ == 0)
{
lean_dec_ref(v___x_2901_);
lean_dec_ref(v___x_2899_);
goto v___jp_2884_;
}
else
{
lean_object* v_arg_2903_; lean_object* v_arg_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; uint8_t v___x_2907_; 
v_arg_2903_ = lean_ctor_get(v___x_2899_, 1);
lean_inc_ref(v_arg_2903_);
lean_dec_ref(v___x_2899_);
v_arg_2904_ = lean_ctor_get(v___x_2901_, 1);
lean_inc_ref(v_arg_2904_);
v___x_2905_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2901_);
lean_dec_ref(v___x_2901_);
v___x_2906_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__1));
v___x_2907_ = l_Lean_Expr_isConstOf(v___x_2905_, v___x_2906_);
if (v___x_2907_ == 0)
{
lean_object* v___x_2908_; uint8_t v___x_2909_; 
v___x_2908_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__3));
v___x_2909_ = l_Lean_Expr_isConstOf(v___x_2905_, v___x_2908_);
if (v___x_2909_ == 0)
{
lean_object* v___x_2910_; uint8_t v___x_2911_; 
v___x_2910_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1));
v___x_2911_ = l_Lean_Expr_isConstOf(v___x_2905_, v___x_2910_);
lean_dec_ref(v___x_2905_);
if (v___x_2911_ == 0)
{
lean_dec_ref(v_arg_2904_);
lean_dec_ref(v_arg_2903_);
goto v___jp_2884_;
}
else
{
lean_object* v___x_2912_; 
v___x_2912_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4);
return l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(v_e_2874_, v___x_2912_, v_arg_2904_, v_arg_2903_, v_a_2875_, v_a_2876_, v_a_2877_, v_a_2878_, v_a_2879_, v_a_2880_, v_a_2881_, v_a_2882_);
}
}
else
{
lean_object* v___x_2915_; 
lean_dec_ref(v___x_2905_);
v___x_2915_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5);
return l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(v_e_2874_, v___x_2915_, v_arg_2904_, v_arg_2903_, v_a_2875_, v_a_2876_, v_a_2877_, v_a_2878_, v_a_2879_, v_a_2880_, v_a_2881_, v_a_2882_);
}
}
else
{
lean_object* v___y_2918_; uint8_t v___y_2919_; 
lean_dec_ref(v___x_2905_);
lean_inc_ref(v_arg_2904_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_arg_2904_, v_a_2879_, v_a_2880_, v_a_2881_, v_a_2882_);
v___y_2918_ = _res.v0;
v___y_2919_ = _res.v1;
}
if (v___y_2919_ == 0)
{
lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___y_2923_; uint8_t v___y_2924_; 
v___x_2920_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_2921_ = lean_box(0);
lean_inc(v___y_2918_);
v___x_2922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2922_, 0, v___y_2918_);
lean_ctor_set(v___x_2922_, 1, v___x_2921_);
lean_inc_ref(v___x_2922_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(v___x_2920_, v___x_2922_, v_a_2878_);
v___y_2923_ = _res.v0;
v___y_2924_ = _res.v1;
}
if (v___y_2924_ == 0)
{
lean_object* v___y_2925_; uint8_t v___y_2926_; 
lean_inc_ref(v_arg_2904_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(v___y_2923_, v_arg_2904_, v_a_2877_, v_a_2878_, v_a_2879_, v_a_2880_, v_a_2881_, v_a_2882_);
v___y_2925_ = _res.v0;
v___y_2926_ = _res.v1;
}
if (v___y_2926_ == 0)
{
lean_object* v___y_2927_; uint8_t v___y_2928_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___y_2925_, v_a_2878_, v_a_2879_, v_a_2880_, v_a_2881_, v_a_2882_);
v___y_2927_ = _res.v0;
v___y_2928_ = _res.v1;
}
if (v___y_2928_ == 0)
{
if (lean_obj_tag(v___y_2927_) == 1)
{
lean_object* v_val_2929_; lean_object* v___x_2931_; uint8_t v_isShared_2932_; uint8_t v_isSharedCheck_3004_; 
v_val_2929_ = lean_ctor_get(v___y_2927_, 0);
v_isSharedCheck_3004_ = !lean_is_exclusive(v___y_2927_);
if (v_isSharedCheck_3004_ == 0)
{
v___x_2931_ = v___y_2927_;
v_isShared_2932_ = v_isSharedCheck_3004_;
goto v_resetjp_2930_;
}
else
{
lean_inc(v_val_2929_);
lean_dec(v___y_2927_);
v___x_2931_ = lean_box(0);
v_isShared_2932_ = v_isSharedCheck_3004_;
goto v_resetjp_2930_;
}
v_resetjp_2930_:
{
lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___y_2940_; 
v___x_2933_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__8));
lean_inc_ref(v___x_2922_);
v___x_2934_ = l_Lean_mkConst(v___x_2933_, v___x_2922_);
lean_inc_ref_n(v_arg_2903_, 2);
lean_inc(v_val_2929_);
lean_inc_ref_n(v_arg_2904_, 2);
v___x_2935_ = l_Lean_mkApp3(v___x_2934_, v_arg_2904_, v_val_2929_, v_arg_2903_);
v___x_2936_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__12));
v___x_2937_ = l_Lean_mkConst(v___x_2936_, v___x_2922_);
v___x_2938_ = l_Lean_mkApp3(v___x_2937_, v_arg_2904_, v_val_2929_, v_arg_2903_);
if (lean_ptr_tag(v_arg_2903_) == 6)
{
lean_object* v_binderName_3001_; lean_object* v___x_3002_; 
v_binderName_3001_ = lean_ctor_get(v_arg_2903_, 0);
lean_inc(v_binderName_3001_);
v___x_3002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3002_, 0, v_binderName_3001_);
v___y_2940_ = v___x_3002_;
goto v___jp_2939_;
}
else
{
lean_object* v___x_3003_; 
v___x_3003_ = lean_box(0);
v___y_2940_ = v___x_3003_;
goto v___jp_2939_;
}
v___jp_2939_:
{
lean_object* v___y_2941_; uint8_t v___y_2942_; 
lean_inc_ref(v___x_2935_);
lean_inc_ref(v_arg_2904_);
lean_inc(v___y_2918_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn(v___y_2918_, v_arg_2904_, v___y_2940_, v___x_2935_, v_a_2875_, v_a_2876_, v_a_2877_, v_a_2878_, v_a_2879_, v_a_2880_, v_a_2881_, v_a_2882_);
v___y_2941_ = _res.v0;
v___y_2942_ = _res.v1;
}
if (v___y_2942_ == 0)
{
lean_object* v_fst_2943_; lean_object* v_snd_2944_; lean_object* v___x_2946_; uint8_t v_isShared_2947_; uint8_t v_isSharedCheck_2999_; 
v_fst_2943_ = lean_ctor_get(v___y_2941_, 0);
v_snd_2944_ = lean_ctor_get(v___y_2941_, 1);
v_isSharedCheck_2999_ = !lean_is_exclusive(v___y_2941_);
if (v_isSharedCheck_2999_ == 0)
{
v___x_2946_ = v___y_2941_;
v_isShared_2947_ = v_isSharedCheck_2999_;
goto v_resetjp_2945_;
}
else
{
lean_inc(v_snd_2944_);
lean_inc(v_fst_2943_);
lean_dec(v___y_2941_);
v___x_2946_ = lean_box(0);
v_isShared_2947_ = v_isSharedCheck_2999_;
goto v_resetjp_2945_;
}
v_resetjp_2945_:
{
lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2955_; 
v___x_2948_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1);
lean_inc_ref(v___x_2935_);
lean_inc_ref_n(v_arg_2903_, 2);
v___x_2949_ = l_Lean_Expr_app___override(v_arg_2903_, v___x_2935_);
lean_inc(v_fst_2943_);
v___x_2950_ = l_Lean_Expr_app___override(v_arg_2903_, v_fst_2943_);
v___x_2951_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__1));
v___x_2952_ = lean_unsigned_to_nat(1u);
v___x_2953_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3);
if (v_isShared_2947_ == 0)
{
lean_ctor_set_tag(v___x_2946_, 1);
lean_ctor_set(v___x_2946_, 1, v___x_2953_);
lean_ctor_set(v___x_2946_, 0, v___y_2918_);
v___x_2955_ = v___x_2946_;
goto v_reusejp_2954_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v___y_2918_);
lean_ctor_set(v_reuseFailAlloc_2998_, 1, v___x_2953_);
v___x_2955_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2954_;
}
v_reusejp_2954_:
{
lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___y_2963_; uint8_t v___y_2964_; 
v___x_2956_ = l_Lean_mkConst(v___x_2951_, v___x_2955_);
lean_inc_ref(v_arg_2903_);
lean_inc(v_fst_2943_);
v___x_2957_ = l_Lean_mkApp6(v___x_2956_, v_arg_2904_, v___x_2948_, v___x_2935_, v_fst_2943_, v_arg_2903_, v_snd_2944_);
v___x_2958_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15);
lean_inc_ref(v___x_2950_);
lean_inc_ref(v_e_2874_);
v___x_2959_ = l_Lean_mkApp6(v___x_2958_, v___x_2948_, v_e_2874_, v___x_2949_, v___x_2950_, v___x_2938_, v___x_2957_);
v___x_2960_ = lean_mk_empty_array_with_capacity(v___x_2952_);
v___x_2961_ = lean_array_push(v___x_2960_, v_fst_2943_);
v___x_2962_ = l_Lean_Expr_beta(v_arg_2903_, v___x_2961_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v___x_2962_, v_a_2875_, v_a_2876_, v_a_2877_, v_a_2878_, v_a_2879_, v_a_2880_, v_a_2881_, v_a_2882_);
v___y_2963_ = _res.v0;
v___y_2964_ = _res.v1;
}
if (v___y_2964_ == 0)
{
lean_object* v_snd_2965_; 
v_snd_2965_ = lean_ctor_get(v___y_2963_, 1);
lean_inc(v_snd_2965_);
if (lean_obj_tag(v_snd_2965_) == 1)
{
lean_object* v_fst_2966_; lean_object* v___x_2968_; uint8_t v_isShared_2969_; uint8_t v_isSharedCheck_2983_; 
lean_del_object(v___x_2931_);
v_fst_2966_ = lean_ctor_get(v___y_2963_, 0);
v_isSharedCheck_2983_ = !lean_is_exclusive(v___y_2963_);
if (v_isSharedCheck_2983_ == 0)
{
lean_object* v_unused_2984_; 
v_unused_2984_ = lean_ctor_get(v___y_2963_, 1);
lean_dec(v_unused_2984_);
v___x_2968_ = v___y_2963_;
v_isShared_2969_ = v_isSharedCheck_2983_;
goto v_resetjp_2967_;
}
else
{
lean_inc(v_fst_2966_);
lean_dec(v___y_2963_);
v___x_2968_ = lean_box(0);
v_isShared_2969_ = v_isSharedCheck_2983_;
goto v_resetjp_2967_;
}
v_resetjp_2967_:
{
lean_object* v_val_2970_; lean_object* v___x_2972_; uint8_t v_isShared_2973_; uint8_t v_isSharedCheck_2982_; 
v_val_2970_ = lean_ctor_get(v_snd_2965_, 0);
v_isSharedCheck_2982_ = !lean_is_exclusive(v_snd_2965_);
if (v_isSharedCheck_2982_ == 0)
{
v___x_2972_ = v_snd_2965_;
v_isShared_2973_ = v_isSharedCheck_2982_;
goto v_resetjp_2971_;
}
else
{
lean_inc(v_val_2970_);
lean_dec(v_snd_2965_);
v___x_2972_ = lean_box(0);
v_isShared_2973_ = v_isSharedCheck_2982_;
goto v_resetjp_2971_;
}
v_resetjp_2971_:
{
lean_object* v___x_2974_; lean_object* v___x_2976_; 
lean_inc(v_fst_2966_);
v___x_2974_ = l_Lean_mkApp6(v___x_2958_, v___x_2948_, v_e_2874_, v___x_2950_, v_fst_2966_, v___x_2959_, v_val_2970_);
if (v_isShared_2973_ == 0)
{
lean_ctor_set(v___x_2972_, 0, v___x_2974_);
v___x_2976_ = v___x_2972_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2981_; 
v_reuseFailAlloc_2981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2981_, 0, v___x_2974_);
v___x_2976_ = v_reuseFailAlloc_2981_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
lean_object* v___x_2978_; 
if (v_isShared_2969_ == 0)
{
lean_ctor_set(v___x_2968_, 1, v___x_2976_);
v___x_2978_ = v___x_2968_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2980_; 
v_reuseFailAlloc_2980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2980_, 0, v_fst_2966_);
lean_ctor_set(v_reuseFailAlloc_2980_, 1, v___x_2976_);
v___x_2978_ = v_reuseFailAlloc_2980_;
goto v_reusejp_2977_;
}
v_reusejp_2977_:
{
uint8_t v_tag_2979_; 
v_tag_2979_ = 0;
struct lean_results_1 _res = {v___x_2978_, v_tag_2979_};
return _res;
}
}
}
}
}
else
{
lean_object* v_fst_2985_; lean_object* v___x_2987_; uint8_t v_isShared_2988_; uint8_t v_isSharedCheck_2996_; 
lean_dec(v_snd_2965_);
lean_dec_ref(v___x_2950_);
lean_dec_ref(v_e_2874_);
v_fst_2985_ = lean_ctor_get(v___y_2963_, 0);
v_isSharedCheck_2996_ = !lean_is_exclusive(v___y_2963_);
if (v_isSharedCheck_2996_ == 0)
{
lean_object* v_unused_2997_; 
v_unused_2997_ = lean_ctor_get(v___y_2963_, 1);
lean_dec(v_unused_2997_);
v___x_2987_ = v___y_2963_;
v_isShared_2988_ = v_isSharedCheck_2996_;
goto v_resetjp_2986_;
}
else
{
lean_inc(v_fst_2985_);
lean_dec(v___y_2963_);
v___x_2987_ = lean_box(0);
v_isShared_2988_ = v_isSharedCheck_2996_;
goto v_resetjp_2986_;
}
v_resetjp_2986_:
{
lean_object* v___x_2990_; 
if (v_isShared_2932_ == 0)
{
lean_ctor_set(v___x_2931_, 0, v___x_2959_);
v___x_2990_ = v___x_2931_;
goto v_reusejp_2989_;
}
else
{
lean_object* v_reuseFailAlloc_2995_; 
v_reuseFailAlloc_2995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2995_, 0, v___x_2959_);
v___x_2990_ = v_reuseFailAlloc_2995_;
goto v_reusejp_2989_;
}
v_reusejp_2989_:
{
lean_object* v___x_2992_; 
if (v_isShared_2988_ == 0)
{
lean_ctor_set(v___x_2987_, 1, v___x_2990_);
v___x_2992_ = v___x_2987_;
goto v_reusejp_2991_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v_fst_2985_);
lean_ctor_set(v_reuseFailAlloc_2994_, 1, v___x_2990_);
v___x_2992_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2991_;
}
v_reusejp_2991_:
{
uint8_t v_tag_2993_; 
v_tag_2993_ = 0;
struct lean_results_1 _res = {v___x_2992_, v_tag_2993_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_2959_);
lean_dec_ref(v___x_2950_);
lean_del_object(v___x_2931_);
lean_dec_ref(v_e_2874_);
struct lean_results_1 _res = {v___y_2963_, v___y_2964_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3000_; 
lean_dec_ref(v___x_2938_);
lean_dec_ref(v___x_2935_);
lean_del_object(v___x_2931_);
lean_dec(v___y_2918_);
lean_dec_ref(v_arg_2904_);
lean_dec_ref(v_arg_2903_);
lean_dec_ref(v_e_2874_);
v_tag_3000_ = 1;
struct lean_results_1 _res = {v___y_2941_, v_tag_3000_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; 
lean_dec(v___y_2927_);
lean_dec_ref_known(v___x_2922_, 2);
lean_dec(v___y_2918_);
lean_dec_ref(v_arg_2903_);
v___x_3005_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17);
v___x_3006_ = l_Lean_MessageData_ofExpr(v_e_2874_);
v___x_3007_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3007_, 0, v___x_3005_);
lean_ctor_set(v___x_3007_, 1, v___x_3006_);
v___x_3008_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19);
v___x_3009_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3009_, 0, v___x_3007_);
lean_ctor_set(v___x_3009_, 1, v___x_3008_);
v___x_3010_ = l_Lean_MessageData_ofExpr(v_arg_2904_);
v___x_3011_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3011_, 0, v___x_3009_);
lean_ctor_set(v___x_3011_, 1, v___x_3010_);
v___x_3012_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21);
v___x_3013_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3013_, 0, v___x_3011_);
lean_ctor_set(v___x_3013_, 1, v___x_3012_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(v___x_3013_, v_a_2879_, v_a_2880_, v_a_2881_, v_a_2882_);
}
}
else
{
uint8_t v_tag_3016_; 
lean_dec_ref_known(v___x_2922_, 2);
lean_dec(v___y_2918_);
lean_dec_ref(v_arg_2904_);
lean_dec_ref(v_arg_2903_);
lean_dec_ref(v_e_2874_);
v_tag_3016_ = 1;
struct lean_results_1 _res = {v___y_2927_, v_tag_3016_};
return _res;
}
}
else
{
uint8_t v_tag_3017_; 
lean_dec_ref_known(v___x_2922_, 2);
lean_dec(v___y_2918_);
lean_dec_ref(v_arg_2904_);
lean_dec_ref(v_arg_2903_);
lean_dec_ref(v_e_2874_);
v_tag_3017_ = 1;
struct lean_results_1 _res = {v___y_2925_, v_tag_3017_};
return _res;
}
}
else
{
uint8_t v_tag_3018_; 
lean_dec_ref_known(v___x_2922_, 2);
lean_dec(v___y_2918_);
lean_dec_ref(v_arg_2904_);
lean_dec_ref(v_arg_2903_);
lean_dec_ref(v_e_2874_);
v_tag_3018_ = 1;
struct lean_results_1 _res = {v___y_2923_, v_tag_3018_};
return _res;
}
}
else
{
uint8_t v_tag_3019_; 
lean_dec_ref(v_arg_2904_);
lean_dec_ref(v_arg_2903_);
lean_dec_ref(v_e_2874_);
v_tag_3019_ = 1;
struct lean_results_1 _res = {v___y_2918_, v_tag_3019_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3020_; 
lean_dec_ref(v_e_2874_);
v_tag_3020_ = 1;
struct lean_results_1 _res = {v___y_2897_, v_tag_3020_};
return _res;
}
}
v___jp_2884_:
{
lean_object* v___x_2885_; lean_object* v___x_2886_; uint8_t v_tag_2887_; 
v___x_2885_ = lean_box(0);
v___x_2886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2886_, 0, v_e_2874_);
lean_ctor_set(v___x_2886_, 1, v___x_2885_);
v_tag_2887_ = 0;
struct lean_results_1 _res = {v___x_2886_, v_tag_2887_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(lean_object* v_e_3021_, lean_object* v_op_3022_, lean_object* v_lhs_3023_, lean_object* v_rhs_3024_, lean_object* v_a_3025_, lean_object* v_a_3026_, lean_object* v_a_3027_, lean_object* v_a_3028_, lean_object* v_a_3029_, lean_object* v_a_3030_, lean_object* v_a_3031_, lean_object* v_a_3032_){
_start:
{
lean_object* v___y_3034_; uint8_t v___y_3035_; 
lean_inc_ref(v_lhs_3023_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_lhs_3023_, v_a_3025_, v_a_3026_, v_a_3027_, v_a_3028_, v_a_3029_, v_a_3030_, v_a_3031_, v_a_3032_);
v___y_3034_ = _res.v0;
v___y_3035_ = _res.v1;
}
if (v___y_3035_ == 0)
{
lean_object* v_fst_3036_; lean_object* v_snd_3037_; lean_object* v___x_3039_; uint8_t v_isShared_3040_; uint8_t v_isSharedCheck_3060_; 
v_fst_3036_ = lean_ctor_get(v___y_3034_, 0);
v_snd_3037_ = lean_ctor_get(v___y_3034_, 1);
v_isSharedCheck_3060_ = !lean_is_exclusive(v___y_3034_);
if (v_isSharedCheck_3060_ == 0)
{
v___x_3039_ = v___y_3034_;
v_isShared_3040_ = v_isSharedCheck_3060_;
goto v_resetjp_3038_;
}
else
{
lean_inc(v_snd_3037_);
lean_inc(v_fst_3036_);
lean_dec(v___y_3034_);
v___x_3039_ = lean_box(0);
v_isShared_3040_ = v_isSharedCheck_3060_;
goto v_resetjp_3038_;
}
v_resetjp_3038_:
{
lean_object* v___y_3041_; uint8_t v___y_3042_; 
lean_inc_ref(v_rhs_3024_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_rhs_3024_, v_a_3025_, v_a_3026_, v_a_3027_, v_a_3028_, v_a_3029_, v_a_3030_, v_a_3031_, v_a_3032_);
v___y_3041_ = _res.v0;
v___y_3042_ = _res.v1;
}
if (v___y_3042_ == 0)
{
lean_object* v_fst_3043_; lean_object* v_snd_3044_; lean_object* v___x_3046_; uint8_t v_isShared_3047_; uint8_t v_isSharedCheck_3059_; 
v_fst_3043_ = lean_ctor_get(v___y_3041_, 0);
v_snd_3044_ = lean_ctor_get(v___y_3041_, 1);
v_isSharedCheck_3059_ = !lean_is_exclusive(v___y_3041_);
if (v_isSharedCheck_3059_ == 0)
{
v___x_3046_ = v___y_3041_;
v_isShared_3047_ = v_isSharedCheck_3059_;
goto v_resetjp_3045_;
}
else
{
lean_inc(v_snd_3044_);
lean_inc(v_fst_3043_);
lean_dec(v___y_3041_);
v___x_3046_ = lean_box(0);
v_isShared_3047_ = v_isSharedCheck_3059_;
goto v_resetjp_3045_;
}
v_resetjp_3045_:
{
if (!lean_is_scalar(v_snd_3037_))
{
lean_del_object(v___x_3039_);
lean_dec_ref(v_e_3021_);
goto v___jp_3048_;
}
else
{
if (!lean_is_scalar(v_snd_3044_))
{
lean_del_object(v___x_3039_);
lean_dec_ref(v_e_3021_);
goto v___jp_3048_;
}
else
{
lean_object* v___x_3056_; 
lean_del_object(v___x_3046_);
lean_dec(v_fst_3043_);
lean_dec(v_fst_3036_);
lean_dec_ref(v_rhs_3024_);
lean_dec_ref(v_lhs_3023_);
lean_dec_ref(v_op_3022_);
if (v_isShared_3040_ == 0)
{
lean_ctor_set(v___x_3039_, 1, v_snd_3044_);
lean_ctor_set(v___x_3039_, 0, v_e_3021_);
v___x_3056_ = v___x_3039_;
goto v_reusejp_3055_;
}
else
{
lean_object* v_reuseFailAlloc_3058_; 
v_reuseFailAlloc_3058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3058_, 0, v_e_3021_);
lean_ctor_set(v_reuseFailAlloc_3058_, 1, v_snd_3044_);
v___x_3056_ = v_reuseFailAlloc_3058_;
goto v_reusejp_3055_;
}
v_reusejp_3055_:
{
uint8_t v_tag_3057_; 
v_tag_3057_ = 0;
struct lean_results_1 _res = {v___x_3056_, v_tag_3057_};
return _res;
}
}
}
v___jp_3048_:
{
lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3052_; 
lean_inc(v_fst_3043_);
lean_inc(v_fst_3036_);
lean_inc_ref(v_op_3022_);
v___x_3049_ = l_Lean_mkAppB(v_op_3022_, v_fst_3036_, v_fst_3043_);
v___x_3050_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082(v_op_3022_, v_lhs_3023_, v_fst_3036_, v_rhs_3024_, v_fst_3043_, v_snd_3037_, v_snd_3044_);
if (v_isShared_3047_ == 0)
{
lean_ctor_set(v___x_3046_, 1, v___x_3050_);
lean_ctor_set(v___x_3046_, 0, v___x_3049_);
v___x_3052_ = v___x_3046_;
goto v_reusejp_3051_;
}
else
{
lean_object* v_reuseFailAlloc_3054_; 
v_reuseFailAlloc_3054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3054_, 0, v___x_3049_);
lean_ctor_set(v_reuseFailAlloc_3054_, 1, v___x_3050_);
v___x_3052_ = v_reuseFailAlloc_3054_;
goto v_reusejp_3051_;
}
v_reusejp_3051_:
{
uint8_t v_tag_3053_; 
v_tag_3053_ = 0;
struct lean_results_1 _res = {v___x_3052_, v_tag_3053_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_3039_);
lean_dec(v_snd_3037_);
lean_dec(v_fst_3036_);
lean_dec_ref(v_rhs_3024_);
lean_dec_ref(v_lhs_3023_);
lean_dec_ref(v_op_3022_);
lean_dec_ref(v_e_3021_);
struct lean_results_1 _res = {v___y_3041_, v___y_3042_};
return _res;
}
}
}
else
{
lean_dec_ref(v_rhs_3024_);
lean_dec_ref(v_lhs_3023_);
lean_dec_ref(v_op_3022_);
lean_dec_ref(v_e_3021_);
struct lean_results_1 _res = {v___y_3034_, v___y_3035_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary___boxed(lean_object* v_e_3061_, lean_object* v_op_3062_, lean_object* v_lhs_3063_, lean_object* v_rhs_3064_, lean_object* v_a_3065_, lean_object* v_a_3066_, lean_object* v_a_3067_, lean_object* v_a_3068_, lean_object* v_a_3069_, lean_object* v_a_3070_, lean_object* v_a_3071_, lean_object* v_a_3072_, lean_object* v_a_3073_){
_start:
{
lean_object* v_res_3074_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(v_e_3061_, v_op_3062_, v_lhs_3063_, v_rhs_3064_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_);
v_res_3074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3074_, 0, _res.v0);
}
lean_dec(v_a_3072_);
lean_dec_ref(v_a_3071_);
lean_dec(v_a_3070_);
lean_dec_ref(v_a_3069_);
lean_dec(v_a_3068_);
lean_dec_ref(v_a_3067_);
lean_dec(v_a_3066_);
lean_dec_ref(v_a_3065_);
return v_res_3074_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___boxed(lean_object* v_e_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_, lean_object* v_a_3081_, lean_object* v_a_3082_, lean_object* v_a_3083_, lean_object* v_a_3084_){
_start:
{
lean_object* v_res_3085_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_e_3075_, v_a_3076_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_, v_a_3081_, v_a_3082_, v_a_3083_);
v_res_3085_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3085_, 0, _res.v0);
}
lean_dec(v_a_3083_);
lean_dec_ref(v_a_3082_);
lean_dec(v_a_3081_);
lean_dec_ref(v_a_3080_);
lean_dec(v_a_3079_);
lean_dec_ref(v_a_3078_);
lean_dec(v_a_3077_);
lean_dec_ref(v_a_3076_);
return v_res_3085_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4(lean_object* v_00_u03b1_3086_, lean_object* v_name_3087_, uint8_t v_bi_3088_, lean_object* v_type_3089_, lean_object* v_k_3090_, uint8_t v_kind_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(v_name_3087_, v_bi_3088_, v_type_3089_, v_k_3090_, v_kind_3091_, v___y_3092_, v___y_3093_, v___y_3094_, v___y_3095_, v___y_3096_, v___y_3097_, v___y_3098_, v___y_3099_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___boxed(lean_object* v_00_u03b1_3103_, lean_object* v_name_3104_, lean_object* v_bi_3105_, lean_object* v_type_3106_, lean_object* v_k_3107_, lean_object* v_kind_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_){
_start:
{
uint8_t v_bi_boxed_3118_; uint8_t v_kind_boxed_3119_; lean_object* v_res_3120_; 
v_bi_boxed_3118_ = lean_unbox(v_bi_3105_);
v_kind_boxed_3119_ = lean_unbox(v_kind_3108_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4(v_00_u03b1_3103_, v_name_3104_, v_bi_boxed_3118_, v_type_3106_, v_k_3107_, v_kind_boxed_3119_, v___y_3109_, v___y_3110_, v___y_3111_, v___y_3112_, v___y_3113_, v___y_3114_, v___y_3115_, v___y_3116_);
v_res_3120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3120_, 0, _res.v0);
}
lean_dec(v___y_3116_);
lean_dec_ref(v___y_3115_);
lean_dec(v___y_3114_);
lean_dec_ref(v___y_3113_);
lean_dec(v___y_3112_);
lean_dec_ref(v___y_3111_);
lean_dec(v___y_3110_);
lean_dec_ref(v___y_3109_);
return v_res_3120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5(lean_object* v_declName_3121_, lean_object* v_us_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(v_declName_3121_, v_us_3122_, v___y_3126_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___boxed(lean_object* v_declName_3134_, lean_object* v_us_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_){
_start:
{
lean_object* v_res_3145_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5(v_declName_3134_, v_us_3135_, v___y_3136_, v___y_3137_, v___y_3138_, v___y_3139_, v___y_3140_, v___y_3141_, v___y_3142_, v___y_3143_);
v_res_3145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3145_, 0, _res.v0);
}
lean_dec(v___y_3143_);
lean_dec_ref(v___y_3142_);
lean_dec(v___y_3141_);
lean_dec_ref(v___y_3140_);
lean_dec(v___y_3139_);
lean_dec_ref(v___y_3138_);
lean_dec(v___y_3137_);
lean_dec_ref(v___y_3136_);
return v_res_3145_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6(lean_object* v_f_3146_, lean_object* v_a_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(v_f_3146_, v_a_3147_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___boxed(lean_object* v_f_3159_, lean_object* v_a_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_){
_start:
{
lean_object* v_res_3170_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6(v_f_3159_, v_a_3160_, v___y_3161_, v___y_3162_, v___y_3163_, v___y_3164_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_);
v_res_3170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3170_, 0, _res.v0);
}
lean_dec(v___y_3168_);
lean_dec_ref(v___y_3167_);
lean_dec(v___y_3166_);
lean_dec_ref(v___y_3165_);
lean_dec(v___y_3164_);
lean_dec_ref(v___y_3163_);
lean_dec(v___y_3162_);
lean_dec_ref(v___y_3161_);
return v_res_3170_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1(lean_object* v_00_u03b2_3171_, lean_object* v_k_3172_, lean_object* v_v_3173_, lean_object* v_t_3174_, lean_object* v_hl_3175_){
_start:
{
lean_object* v___x_3176_; 
v___x_3176_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_k_3172_, v_v_3173_, v_t_3174_);
return v___x_3176_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3(lean_object* v_as_3177_, size_t v_sz_3178_, size_t v_i_3179_, lean_object* v_b_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(v_as_3177_, v_sz_3178_, v_i_3179_, v_b_3180_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___boxed(lean_object* v_as_3192_, lean_object* v_sz_3193_, lean_object* v_i_3194_, lean_object* v_b_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_){
_start:
{
size_t v_sz_boxed_3205_; size_t v_i_boxed_3206_; lean_object* v_res_3207_; 
v_sz_boxed_3205_ = lean_unbox_usize(v_sz_3193_);
lean_dec(v_sz_3193_);
v_i_boxed_3206_ = lean_unbox_usize(v_i_3194_);
lean_dec(v_i_3194_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3(v_as_3192_, v_sz_boxed_3205_, v_i_boxed_3206_, v_b_3195_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_, v___y_3201_, v___y_3202_, v___y_3203_);
v_res_3207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3207_, 0, _res.v0);
}
lean_dec(v___y_3203_);
lean_dec_ref(v___y_3202_);
lean_dec(v___y_3201_);
lean_dec_ref(v___y_3200_);
lean_dec(v___y_3199_);
lean_dec_ref(v___y_3198_);
lean_dec(v___y_3197_);
lean_dec_ref(v___y_3196_);
lean_dec_ref(v_as_3192_);
return v_res_3207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7(lean_object* v_00_u03b1_3208_, lean_object* v_msg_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(v_msg_3209_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___boxed(lean_object* v_00_u03b1_3221_, lean_object* v_msg_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_){
_start:
{
lean_object* v_res_3232_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7(v_00_u03b1_3221_, v_msg_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_);
v_res_3232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3232_, 0, _res.v0);
}
lean_dec(v___y_3230_);
lean_dec_ref(v___y_3229_);
lean_dec(v___y_3228_);
lean_dec_ref(v___y_3227_);
lean_dec(v___y_3226_);
lean_dec_ref(v___y_3225_);
lean_dec(v___y_3224_);
lean_dec_ref(v___y_3223_);
return v_res_3232_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns(lean_object* v_e_3240_, lean_object* v_a_3241_, lean_object* v_a_3242_, lean_object* v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_){
_start:
{
lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___y_3251_; uint8_t v___y_3252_; 
v___x_3248_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__0));
v___x_3249_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__2));
v___x_3250_ = lean_st_mk_ref(v___x_3249_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_e_3240_, v___x_3248_, v___x_3250_, v_a_3241_, v_a_3242_, v_a_3243_, v_a_3244_, v_a_3245_, v_a_3246_);
v___y_3251_ = _res.v0;
v___y_3252_ = _res.v1;
}
if (v___y_3252_ == 0)
{
lean_object* v___x_3253_; lean_object* v_fst_3254_; lean_object* v_snd_3255_; lean_object* v___x_3257_; uint8_t v_isShared_3258_; uint8_t v_isSharedCheck_3264_; 
v___x_3253_ = lean_st_ref_get(v___x_3250_);
lean_dec(v___x_3250_);
v_fst_3254_ = lean_ctor_get(v___y_3251_, 0);
v_snd_3255_ = lean_ctor_get(v___y_3251_, 1);
v_isSharedCheck_3264_ = !lean_is_exclusive(v___y_3251_);
if (v_isSharedCheck_3264_ == 0)
{
v___x_3257_ = v___y_3251_;
v_isShared_3258_ = v_isSharedCheck_3264_;
goto v_resetjp_3256_;
}
else
{
lean_inc(v_snd_3255_);
lean_inc(v_fst_3254_);
lean_dec(v___y_3251_);
v___x_3257_ = lean_box(0);
v_isShared_3258_ = v_isSharedCheck_3264_;
goto v_resetjp_3256_;
}
v_resetjp_3256_:
{
lean_object* v___x_3260_; 
if (v_isShared_3258_ == 0)
{
lean_ctor_set(v___x_3257_, 1, v___x_3253_);
lean_ctor_set(v___x_3257_, 0, v_snd_3255_);
v___x_3260_ = v___x_3257_;
goto v_reusejp_3259_;
}
else
{
lean_object* v_reuseFailAlloc_3263_; 
v_reuseFailAlloc_3263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3263_, 0, v_snd_3255_);
lean_ctor_set(v_reuseFailAlloc_3263_, 1, v___x_3253_);
v___x_3260_ = v_reuseFailAlloc_3263_;
goto v_reusejp_3259_;
}
v_reusejp_3259_:
{
lean_object* v___x_3261_; uint8_t v_tag_3262_; 
v___x_3261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3261_, 0, v_fst_3254_);
lean_ctor_set(v___x_3261_, 1, v___x_3260_);
v_tag_3262_ = 0;
struct lean_results_1 _res = {v___x_3261_, v_tag_3262_};
return _res;
}
}
}
else
{
uint8_t v_tag_3265_; 
lean_dec(v___x_3250_);
v_tag_3265_ = 1;
struct lean_results_1 _res = {v___y_3251_, v_tag_3265_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___boxed(lean_object* v_e_3266_, lean_object* v_a_3267_, lean_object* v_a_3268_, lean_object* v_a_3269_, lean_object* v_a_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_){
_start:
{
lean_object* v_res_3274_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns(v_e_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_);
v_res_3274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3274_, 0, _res.v0);
}
lean_dec(v_a_3272_);
lean_dec_ref(v_a_3271_);
lean_dec(v_a_3270_);
lean_dec_ref(v_a_3269_);
lean_dec(v_a_3268_);
lean_dec_ref(v_a_3267_);
return v_res_3274_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize(lean_object* v_cfg_3283_, lean_object* v_hyp_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_, lean_object* v_a_3287_, lean_object* v_a_3288_, lean_object* v_a_3289_, lean_object* v_a_3290_){
_start:
{
lean_object* v_config_3292_; lean_object* v_maxSteps_3293_; lean_object* v_type_3294_; lean_object* v___x_3295_; lean_object* v_cfg_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___y_3299_; uint8_t v___y_3300_; 
v_config_3292_ = lean_ctor_get(v_cfg_3283_, 5);
v_maxSteps_3293_ = lean_ctor_get(v_config_3292_, 1);
v_type_3294_ = lean_ctor_get(v_hyp_3284_, 1);
v___x_3295_ = lean_unsigned_to_nat(2u);
lean_inc(v_maxSteps_3293_);
v_cfg_3296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cfg_3296_, 0, v_maxSteps_3293_);
lean_ctor_set(v_cfg_3296_, 1, v___x_3295_);
v___x_3297_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__1));
lean_inc_ref(v_type_3294_);
v___x_3298_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_3298_, 0, v_type_3294_);
lean_inc_ref(v_cfg_3296_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_3298_, v___x_3297_, v_cfg_3296_, v_a_3285_, v_a_3286_, v_a_3287_, v_a_3288_, v_a_3289_, v_a_3290_);
v___y_3299_ = _res.v0;
v___y_3300_ = _res.v1;
}
if (v___y_3300_ == 0)
{
lean_object* v___y_3301_; uint8_t v___y_3302_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_3284_, v___y_3299_, v_a_3286_, v_a_3287_, v_a_3288_, v_a_3289_, v_a_3290_);
v___y_3301_ = _res.v0;
v___y_3302_ = _res.v1;
}
if (v___y_3302_ == 0)
{
lean_object* v_type_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___y_3306_; uint8_t v___y_3307_; 
v_type_3303_ = lean_ctor_get(v___y_3301_, 1);
v___x_3304_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__3));
lean_inc_ref(v_type_3303_);
v___x_3305_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_3305_, 0, v_type_3303_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_3305_, v___x_3304_, v_cfg_3296_, v_a_3285_, v_a_3286_, v_a_3287_, v_a_3288_, v_a_3289_, v_a_3290_);
v___y_3306_ = _res.v0;
v___y_3307_ = _res.v1;
}
if (v___y_3307_ == 0)
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v___y_3301_, v___y_3306_, v_a_3286_, v_a_3287_, v_a_3288_, v_a_3289_, v_a_3290_);
}
else
{
uint8_t v_tag_3310_; 
lean_dec(v___y_3301_);
v_tag_3310_ = 1;
struct lean_results_1 _res = {v___y_3306_, v_tag_3310_};
return _res;
}
}
else
{
lean_dec_ref_known(v_cfg_3296_, 2);
struct lean_results_1 _res = {v___y_3301_, v___y_3302_};
return _res;
}
}
else
{
uint8_t v_tag_3311_; 
lean_dec_ref_known(v_cfg_3296_, 2);
lean_dec_ref(v_hyp_3284_);
v_tag_3311_ = 1;
struct lean_results_1 _res = {v___y_3299_, v_tag_3311_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___boxed(lean_object* v_cfg_3312_, lean_object* v_hyp_3313_, lean_object* v_a_3314_, lean_object* v_a_3315_, lean_object* v_a_3316_, lean_object* v_a_3317_, lean_object* v_a_3318_, lean_object* v_a_3319_, lean_object* v_a_3320_){
_start:
{
lean_object* v_res_3321_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize(v_cfg_3312_, v_hyp_3313_, v_a_3314_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_, v_a_3319_);
v_res_3321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3321_, 0, _res.v0);
}
lean_dec(v_a_3319_);
lean_dec_ref(v_a_3318_);
lean_dec(v_a_3317_);
lean_dec_ref(v_a_3316_);
lean_dec(v_a_3315_);
lean_dec_ref(v_a_3314_);
lean_dec_ref(v_cfg_3312_);
return v_res_3321_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg(lean_object* v_decls_3322_, lean_object* v_x_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_){
_start:
{
lean_object* v___f_3331_; lean_object* v___y_3332_; uint8_t v___y_3333_; 
lean_inc(v___y_3325_);
lean_inc_ref(v___y_3324_);
v___f_3331_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_3331_, 0, v_x_3323_);
lean_closure_set(v___f_3331_, 1, v___y_3324_);
lean_closure_set(v___f_3331_, 2, v___y_3325_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_3322_, v___f_3331_, v___y_3326_, v___y_3327_, v___y_3328_, v___y_3329_);
v___y_3332_ = _res.v0;
v___y_3333_ = _res.v1;
}
if (v___y_3333_ == 0)
{
struct lean_results_1 _res = {v___y_3332_, v___y_3333_};
return _res;
}
else
{
uint8_t v_tag_3334_; 
v_tag_3334_ = 1;
struct lean_results_1 _res = {v___y_3332_, v_tag_3334_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg___boxed(lean_object* v_decls_3335_, lean_object* v_x_3336_, lean_object* v___y_3337_, lean_object* v___y_3338_, lean_object* v___y_3339_, lean_object* v___y_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_){
_start:
{
lean_object* v_res_3344_; 
{
struct lean_results_1 _res = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg(v_decls_3335_, v_x_3336_, v___y_3337_, v___y_3338_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
v_res_3344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3344_, 0, _res.v0);
}
lean_dec(v___y_3342_);
lean_dec_ref(v___y_3341_);
lean_dec(v___y_3340_);
lean_dec_ref(v___y_3339_);
lean_dec(v___y_3338_);
lean_dec_ref(v___y_3337_);
return v_res_3344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2(lean_object* v_00_u03b1_3345_, lean_object* v_decls_3346_, lean_object* v_x_3347_, lean_object* v___y_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_){
_start:
{
return l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg(v_decls_3346_, v_x_3347_, v___y_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___boxed(lean_object* v_00_u03b1_3357_, lean_object* v_decls_3358_, lean_object* v_x_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_){
_start:
{
lean_object* v_res_3367_; 
{
struct lean_results_1 _res = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2(v_00_u03b1_3357_, v_decls_3358_, v_x_3359_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_);
v_res_3367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3367_, 0, _res.v0);
}
lean_dec(v___y_3365_);
lean_dec_ref(v___y_3364_);
lean_dec(v___y_3363_);
lean_dec_ref(v___y_3362_);
lean_dec(v___y_3361_);
lean_dec_ref(v___y_3360_);
return v_res_3367_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2(void){
_start:
{
lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; 
v___x_3372_ = lean_box(0);
v___x_3373_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0);
v___x_3374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3374_, 0, v___x_3373_);
lean_ctor_set(v___x_3374_, 1, v___x_3372_);
return v___x_3374_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3(void){
_start:
{
lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___x_3375_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2);
v___x_3376_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__1));
v___x_3377_ = l_Lean_mkConst(v___x_3376_, v___x_3375_);
return v___x_3377_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0(lean_object* v_fst_3378_, lean_object* v_name_3379_, lean_object* v_source_3380_, lean_object* v_a_3381_, lean_object* v_fst_3382_, lean_object* v_value_3383_, lean_object* v_type_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_){
_start:
{
lean_object* v___y_3392_; uint8_t v___y_3393_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_fst_3378_, v___y_3385_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_, v___y_3390_);
v___y_3392_ = _res.v0;
v___y_3393_ = _res.v1;
}
if (v___y_3393_ == 0)
{
lean_object* v___y_3395_; 
if (!lean_is_scalar(v_fst_3382_))
{
lean_object* v_val_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; 
v_val_3399_ = lean_ctor_get(v_fst_3382_, 0);
lean_inc(v_val_3399_);
lean_dec_ref_known(v_fst_3382_, 1);
v___x_3400_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3);
lean_inc(v___y_3392_);
v___x_3401_ = l_Lean_mkApp4(v___x_3400_, v_type_3384_, v___y_3392_, v_val_3399_, v_value_3383_);
v___y_3395_ = v___x_3401_;
goto v___jp_3394_;
}
else
{
lean_dec_ref(v_type_3384_);
v___y_3395_ = v_value_3383_;
goto v___jp_3394_;
}
v___jp_3394_:
{
lean_object* v___x_3396_; lean_object* v___x_3397_; uint8_t v_tag_3398_; 
v___x_3396_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3396_, 0, v_name_3379_);
lean_ctor_set(v___x_3396_, 1, v___y_3392_);
lean_ctor_set(v___x_3396_, 2, v___y_3395_);
lean_ctor_set(v___x_3396_, 3, v_source_3380_);
v___x_3397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3397_, 0, v_a_3381_);
lean_ctor_set(v___x_3397_, 1, v___x_3396_);
v_tag_3398_ = 0;
struct lean_results_1 _res = {v___x_3397_, v_tag_3398_};
return _res;
}
}
else
{
uint8_t v_tag_3402_; 
lean_dec_ref(v_type_3384_);
lean_dec_ref(v_value_3383_);
lean_dec(v_fst_3382_);
lean_dec(v_a_3381_);
lean_dec(v_source_3380_);
lean_dec(v_name_3379_);
v_tag_3402_ = 1;
struct lean_results_1 _res = {v___y_3392_, v_tag_3402_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___boxed(lean_object* v_fst_3403_, lean_object* v_name_3404_, lean_object* v_source_3405_, lean_object* v_a_3406_, lean_object* v_fst_3407_, lean_object* v_value_3408_, lean_object* v_type_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_){
_start:
{
lean_object* v_res_3417_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0(v_fst_3403_, v_name_3404_, v_source_3405_, v_a_3406_, v_fst_3407_, v_value_3408_, v_type_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_);
v_res_3417_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3417_, 0, _res.v0);
}
lean_dec(v___y_3415_);
lean_dec_ref(v___y_3414_);
lean_dec(v___y_3413_);
lean_dec_ref(v___y_3412_);
lean_dec(v___y_3411_);
lean_dec_ref(v___y_3410_);
return v_res_3417_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(lean_object* v_as_3418_, size_t v_sz_3419_, size_t v_i_3420_, lean_object* v_b_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_){
_start:
{
uint8_t v___x_3427_; 
v___x_3427_ = lean_usize_dec_lt(v_i_3420_, v_sz_3419_);
if (v___x_3427_ == 0)
{
uint8_t v_tag_3428_; 
v_tag_3428_ = 0;
struct lean_results_1 _res = {v_b_3421_, v_tag_3428_};
return _res;
}
else
{
lean_object* v_a_3429_; lean_object* v_snd_3430_; lean_object* v_snd_3431_; lean_object* v_fst_3432_; lean_object* v_fst_3433_; lean_object* v_fst_3434_; lean_object* v_snd_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; uint8_t v___x_3442_; uint8_t v___x_3443_; lean_object* v___y_3444_; uint8_t v___y_3445_; 
v_a_3429_ = lean_array_uget_borrowed(v_as_3418_, v_i_3420_);
v_snd_3430_ = lean_ctor_get(v_a_3429_, 1);
v_snd_3431_ = lean_ctor_get(v_snd_3430_, 1);
v_fst_3432_ = lean_ctor_get(v_a_3429_, 0);
v_fst_3433_ = lean_ctor_get(v_snd_3430_, 0);
v_fst_3434_ = lean_ctor_get(v_snd_3431_, 0);
v_snd_3435_ = lean_ctor_get(v_snd_3431_, 1);
lean_inc(v_fst_3432_);
v___x_3436_ = l_Lean_LocalDecl_toExpr(v_fst_3432_);
lean_inc(v_fst_3434_);
v___x_3437_ = l_Lean_LocalDecl_toExpr(v_fst_3434_);
v___x_3438_ = lean_unsigned_to_nat(2u);
v___x_3439_ = lean_mk_empty_array_with_capacity(v___x_3438_);
v___x_3440_ = lean_array_push(v___x_3439_, v___x_3436_);
v___x_3441_ = lean_array_push(v___x_3440_, v___x_3437_);
v___x_3442_ = 0;
v___x_3443_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3441_, v_b_3421_, v___x_3442_, v___x_3427_, v___x_3442_, v___x_3427_, v___x_3443_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_);
v___y_3444_ = _res.v0;
v___y_3445_ = _res.v1;
}
lean_dec_ref(v___x_3441_);
if (v___y_3445_ == 0)
{
lean_object* v___x_3446_; size_t v___x_3447_; size_t v___x_3448_; 
lean_inc(v_snd_3435_);
lean_inc(v_fst_3433_);
v___x_3446_ = l_Lean_mkAppB(v___y_3444_, v_fst_3433_, v_snd_3435_);
v___x_3447_ = ((size_t)1ULL);
v___x_3448_ = lean_usize_add(v_i_3420_, v___x_3447_);
v_i_3420_ = v___x_3448_;
v_b_3421_ = v___x_3446_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3444_, v___y_3445_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg___boxed(lean_object* v_as_3451_, lean_object* v_sz_3452_, lean_object* v_i_3453_, lean_object* v_b_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_){
_start:
{
size_t v_sz_boxed_3460_; size_t v_i_boxed_3461_; lean_object* v_res_3462_; 
v_sz_boxed_3460_ = lean_unbox_usize(v_sz_3452_);
lean_dec(v_sz_3452_);
v_i_boxed_3461_ = lean_unbox_usize(v_i_3453_);
lean_dec(v_i_3453_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(v_as_3451_, v_sz_boxed_3460_, v_i_boxed_3461_, v_b_3454_, v___y_3455_, v___y_3456_, v___y_3457_, v___y_3458_);
v_res_3462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3462_, 0, _res.v0);
}
lean_dec(v___y_3458_);
lean_dec_ref(v___y_3457_);
lean_dec(v___y_3456_);
lean_dec_ref(v___y_3455_);
lean_dec_ref(v_as_3451_);
return v_res_3462_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_3463_, lean_object* v_x_3464_, lean_object* v_x_3465_, lean_object* v_x_3466_){
_start:
{
lean_object* v_ks_3467_; lean_object* v_vs_3468_; lean_object* v___x_3470_; uint8_t v_isShared_3471_; uint8_t v_isSharedCheck_3492_; 
v_ks_3467_ = lean_ctor_get(v_x_3463_, 0);
v_vs_3468_ = lean_ctor_get(v_x_3463_, 1);
v_isSharedCheck_3492_ = !lean_is_exclusive(v_x_3463_);
if (v_isSharedCheck_3492_ == 0)
{
v___x_3470_ = v_x_3463_;
v_isShared_3471_ = v_isSharedCheck_3492_;
goto v_resetjp_3469_;
}
else
{
lean_inc(v_vs_3468_);
lean_inc(v_ks_3467_);
lean_dec(v_x_3463_);
v___x_3470_ = lean_box(0);
v_isShared_3471_ = v_isSharedCheck_3492_;
goto v_resetjp_3469_;
}
v_resetjp_3469_:
{
lean_object* v___x_3472_; uint8_t v___x_3473_; 
v___x_3472_ = lean_array_get_size(v_ks_3467_);
v___x_3473_ = lean_nat_dec_lt(v_x_3464_, v___x_3472_);
if (v___x_3473_ == 0)
{
lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3477_; 
lean_dec(v_x_3464_);
v___x_3474_ = lean_array_push(v_ks_3467_, v_x_3465_);
v___x_3475_ = lean_array_push(v_vs_3468_, v_x_3466_);
if (v_isShared_3471_ == 0)
{
lean_ctor_set(v___x_3470_, 1, v___x_3475_);
lean_ctor_set(v___x_3470_, 0, v___x_3474_);
v___x_3477_ = v___x_3470_;
goto v_reusejp_3476_;
}
else
{
lean_object* v_reuseFailAlloc_3478_; 
v_reuseFailAlloc_3478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3478_, 0, v___x_3474_);
lean_ctor_set(v_reuseFailAlloc_3478_, 1, v___x_3475_);
v___x_3477_ = v_reuseFailAlloc_3478_;
goto v_reusejp_3476_;
}
v_reusejp_3476_:
{
return v___x_3477_;
}
}
else
{
lean_object* v_k_x27_3479_; uint8_t v___x_3480_; 
v_k_x27_3479_ = lean_array_fget_borrowed(v_ks_3467_, v_x_3464_);
v___x_3480_ = l_Lean_instBEqMVarId_beq(v_x_3465_, v_k_x27_3479_);
if (v___x_3480_ == 0)
{
lean_object* v___x_3482_; 
if (v_isShared_3471_ == 0)
{
v___x_3482_ = v___x_3470_;
goto v_reusejp_3481_;
}
else
{
lean_object* v_reuseFailAlloc_3486_; 
v_reuseFailAlloc_3486_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3486_, 0, v_ks_3467_);
lean_ctor_set(v_reuseFailAlloc_3486_, 1, v_vs_3468_);
v___x_3482_ = v_reuseFailAlloc_3486_;
goto v_reusejp_3481_;
}
v_reusejp_3481_:
{
lean_object* v___x_3483_; lean_object* v___x_3484_; 
v___x_3483_ = lean_unsigned_to_nat(1u);
v___x_3484_ = lean_nat_add(v_x_3464_, v___x_3483_);
lean_dec(v_x_3464_);
v_x_3463_ = v___x_3482_;
v_x_3464_ = v___x_3484_;
goto _start;
}
}
else
{
lean_object* v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3490_; 
v___x_3487_ = lean_array_fset(v_ks_3467_, v_x_3464_, v_x_3465_);
v___x_3488_ = lean_array_fset(v_vs_3468_, v_x_3464_, v_x_3466_);
lean_dec(v_x_3464_);
if (v_isShared_3471_ == 0)
{
lean_ctor_set(v___x_3470_, 1, v___x_3488_);
lean_ctor_set(v___x_3470_, 0, v___x_3487_);
v___x_3490_ = v___x_3470_;
goto v_reusejp_3489_;
}
else
{
lean_object* v_reuseFailAlloc_3491_; 
v_reuseFailAlloc_3491_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3491_, 0, v___x_3487_);
lean_ctor_set(v_reuseFailAlloc_3491_, 1, v___x_3488_);
v___x_3490_ = v_reuseFailAlloc_3491_;
goto v_reusejp_3489_;
}
v_reusejp_3489_:
{
return v___x_3490_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4___redArg(lean_object* v_n_3493_, lean_object* v_k_3494_, lean_object* v_v_3495_){
_start:
{
lean_object* v___x_3496_; lean_object* v___x_3497_; 
v___x_3496_ = lean_unsigned_to_nat(0u);
v___x_3497_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_n_3493_, v___x_3496_, v_k_3494_, v_v_3495_);
return v___x_3497_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_3498_; 
v___x_3498_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_3498_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(lean_object* v_x_3499_, size_t v_x_3500_, size_t v_x_3501_, lean_object* v_x_3502_, lean_object* v_x_3503_){
_start:
{
if (lean_ptr_tag(v_x_3499_) == 0)
{
lean_object* v_es_3504_; size_t v___x_3505_; size_t v___x_3506_; lean_object* v_j_3507_; lean_object* v___x_3508_; uint8_t v___x_3509_; 
v_es_3504_ = lean_ctor_get(v_x_3499_, 0);
v___x_3505_ = ((size_t)31ULL);
v___x_3506_ = lean_usize_land(v_x_3500_, v___x_3505_);
v_j_3507_ = lean_usize_to_nat(v___x_3506_);
v___x_3508_ = lean_array_get_size(v_es_3504_);
v___x_3509_ = lean_nat_dec_lt(v_j_3507_, v___x_3508_);
if (v___x_3509_ == 0)
{
lean_dec(v_j_3507_);
lean_dec(v_x_3503_);
lean_dec(v_x_3502_);
return v_x_3499_;
}
else
{
lean_object* v___x_3511_; uint8_t v_isShared_3512_; uint8_t v_isSharedCheck_3549_; 
lean_inc_ref(v_es_3504_);
v_isSharedCheck_3549_ = !lean_is_exclusive(v_x_3499_);
if (v_isSharedCheck_3549_ == 0)
{
lean_object* v_unused_3550_; 
v_unused_3550_ = lean_ctor_get(v_x_3499_, 0);
lean_dec(v_unused_3550_);
v___x_3511_ = v_x_3499_;
v_isShared_3512_ = v_isSharedCheck_3549_;
goto v_resetjp_3510_;
}
else
{
lean_dec(v_x_3499_);
v___x_3511_ = lean_box(0);
v_isShared_3512_ = v_isSharedCheck_3549_;
goto v_resetjp_3510_;
}
v_resetjp_3510_:
{
lean_object* v_xs_3513_; lean_object* v_v_3514_; lean_object* v___x_3515_; lean_object* v_xs_x27_3516_; lean_object* v___y_3518_; 
v_xs_3513_ = lean_ensure_exclusive_array(v_es_3504_);
v_v_3514_ = lean_array_fget_borrowed(v_xs_3513_, v_j_3507_);
v___x_3515_ = lean_box(0);
v_xs_x27_3516_ = lean_array_fset_exclusive_no_dec(v_xs_3513_, v_j_3507_, v___x_3515_);
switch(lean_obj_tag(v_v_3514_))
{
case 0:
{
lean_object* v_key_3523_; lean_object* v_val_3524_; lean_object* v___x_3526_; uint8_t v_isShared_3527_; uint8_t v_isSharedCheck_3534_; 
v_key_3523_ = lean_ctor_get(v_v_3514_, 0);
v_val_3524_ = lean_ctor_get(v_v_3514_, 1);
v_isSharedCheck_3534_ = !lean_is_exclusive(v_v_3514_);
if (v_isSharedCheck_3534_ == 0)
{
v___x_3526_ = v_v_3514_;
v_isShared_3527_ = v_isSharedCheck_3534_;
goto v_resetjp_3525_;
}
else
{
lean_inc(v_val_3524_);
lean_inc(v_key_3523_);
lean_dec(v_v_3514_);
v___x_3526_ = lean_box(0);
v_isShared_3527_ = v_isSharedCheck_3534_;
goto v_resetjp_3525_;
}
v_resetjp_3525_:
{
uint8_t v___x_3528_; 
v___x_3528_ = l_Lean_instBEqMVarId_beq(v_x_3502_, v_key_3523_);
if (v___x_3528_ == 0)
{
lean_object* v___x_3529_; lean_object* v___x_3530_; 
lean_del_object(v___x_3526_);
v___x_3529_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3523_, v_val_3524_, v_x_3502_, v_x_3503_);
v___x_3530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3530_, 0, v___x_3529_);
v___y_3518_ = v___x_3530_;
goto v___jp_3517_;
}
else
{
lean_object* v___x_3532_; 
lean_dec(v_val_3524_);
lean_dec(v_key_3523_);
if (v_isShared_3527_ == 0)
{
lean_ctor_set(v___x_3526_, 1, v_x_3503_);
lean_ctor_set(v___x_3526_, 0, v_x_3502_);
v___x_3532_ = v___x_3526_;
goto v_reusejp_3531_;
}
else
{
lean_object* v_reuseFailAlloc_3533_; 
v_reuseFailAlloc_3533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3533_, 0, v_x_3502_);
lean_ctor_set(v_reuseFailAlloc_3533_, 1, v_x_3503_);
v___x_3532_ = v_reuseFailAlloc_3533_;
goto v_reusejp_3531_;
}
v_reusejp_3531_:
{
v___y_3518_ = v___x_3532_;
goto v___jp_3517_;
}
}
}
}
case 1:
{
lean_object* v_node_3535_; lean_object* v___x_3537_; uint8_t v_isShared_3538_; uint8_t v_isSharedCheck_3547_; 
v_node_3535_ = lean_ctor_get(v_v_3514_, 0);
v_isSharedCheck_3547_ = !lean_is_exclusive(v_v_3514_);
if (v_isSharedCheck_3547_ == 0)
{
v___x_3537_ = v_v_3514_;
v_isShared_3538_ = v_isSharedCheck_3547_;
goto v_resetjp_3536_;
}
else
{
lean_inc(v_node_3535_);
lean_dec(v_v_3514_);
v___x_3537_ = lean_box(0);
v_isShared_3538_ = v_isSharedCheck_3547_;
goto v_resetjp_3536_;
}
v_resetjp_3536_:
{
size_t v___x_3539_; size_t v___x_3540_; size_t v___x_3541_; size_t v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3545_; 
v___x_3539_ = ((size_t)5ULL);
v___x_3540_ = lean_usize_shift_right(v_x_3500_, v___x_3539_);
v___x_3541_ = ((size_t)1ULL);
v___x_3542_ = lean_usize_add(v_x_3501_, v___x_3541_);
v___x_3543_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_node_3535_, v___x_3540_, v___x_3542_, v_x_3502_, v_x_3503_);
if (v_isShared_3538_ == 0)
{
lean_ctor_set(v___x_3537_, 0, v___x_3543_);
v___x_3545_ = v___x_3537_;
goto v_reusejp_3544_;
}
else
{
lean_object* v_reuseFailAlloc_3546_; 
v_reuseFailAlloc_3546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3546_, 0, v___x_3543_);
v___x_3545_ = v_reuseFailAlloc_3546_;
goto v_reusejp_3544_;
}
v_reusejp_3544_:
{
v___y_3518_ = v___x_3545_;
goto v___jp_3517_;
}
}
}
case 2:
{
lean_object* v___x_3548_; 
v___x_3548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3548_, 0, v_x_3502_);
lean_ctor_set(v___x_3548_, 1, v_x_3503_);
v___y_3518_ = v___x_3548_;
goto v___jp_3517_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3517_:
{
lean_object* v___x_3519_; lean_object* v___x_3521_; 
v___x_3519_ = lean_array_fset(v_xs_x27_3516_, v_j_3507_, v___y_3518_);
lean_dec(v_j_3507_);
if (v_isShared_3512_ == 0)
{
lean_ctor_set(v___x_3511_, 0, v___x_3519_);
v___x_3521_ = v___x_3511_;
goto v_reusejp_3520_;
}
else
{
lean_object* v_reuseFailAlloc_3522_; 
v_reuseFailAlloc_3522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3522_, 0, v___x_3519_);
v___x_3521_ = v_reuseFailAlloc_3522_;
goto v_reusejp_3520_;
}
v_reusejp_3520_:
{
return v___x_3521_;
}
}
}
}
}
else
{
lean_object* v_ks_3551_; lean_object* v_vs_3552_; lean_object* v___x_3554_; uint8_t v_isShared_3555_; uint8_t v_isSharedCheck_3570_; 
v_ks_3551_ = lean_ctor_get(v_x_3499_, 0);
v_vs_3552_ = lean_ctor_get(v_x_3499_, 1);
v_isSharedCheck_3570_ = !lean_is_exclusive(v_x_3499_);
if (v_isSharedCheck_3570_ == 0)
{
v___x_3554_ = v_x_3499_;
v_isShared_3555_ = v_isSharedCheck_3570_;
goto v_resetjp_3553_;
}
else
{
lean_inc(v_vs_3552_);
lean_inc(v_ks_3551_);
lean_dec(v_x_3499_);
v___x_3554_ = lean_box(0);
v_isShared_3555_ = v_isSharedCheck_3570_;
goto v_resetjp_3553_;
}
v_resetjp_3553_:
{
lean_object* v___x_3557_; 
if (v_isShared_3555_ == 0)
{
v___x_3557_ = v___x_3554_;
goto v_reusejp_3556_;
}
else
{
lean_object* v_reuseFailAlloc_3569_; 
v_reuseFailAlloc_3569_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3569_, 0, v_ks_3551_);
lean_ctor_set(v_reuseFailAlloc_3569_, 1, v_vs_3552_);
v___x_3557_ = v_reuseFailAlloc_3569_;
goto v_reusejp_3556_;
}
v_reusejp_3556_:
{
lean_object* v_newNode_3558_; size_t v___x_3559_; uint8_t v___x_3560_; 
v_newNode_3558_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4___redArg(v___x_3557_, v_x_3502_, v_x_3503_);
v___x_3559_ = ((size_t)7ULL);
v___x_3560_ = lean_usize_dec_le(v___x_3559_, v_x_3501_);
if (v___x_3560_ == 0)
{
lean_object* v___x_3561_; lean_object* v___x_3562_; uint8_t v___x_3563_; 
v___x_3561_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3558_);
v___x_3562_ = lean_unsigned_to_nat(4u);
v___x_3563_ = lean_nat_dec_lt(v___x_3561_, v___x_3562_);
lean_dec(v___x_3561_);
if (v___x_3563_ == 0)
{
lean_object* v_ks_3564_; lean_object* v_vs_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; 
v_ks_3564_ = lean_ctor_get(v_newNode_3558_, 0);
lean_inc_ref(v_ks_3564_);
v_vs_3565_ = lean_ctor_get(v_newNode_3558_, 1);
lean_inc_ref(v_vs_3565_);
lean_dec_ref(v_newNode_3558_);
v___x_3566_ = lean_unsigned_to_nat(0u);
v___x_3567_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_3568_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(v_x_3501_, v_ks_3564_, v_vs_3565_, v___x_3566_, v___x_3567_);
lean_dec_ref(v_vs_3565_);
lean_dec_ref(v_ks_3564_);
return v___x_3568_;
}
else
{
return v_newNode_3558_;
}
}
else
{
return v_newNode_3558_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(size_t v_depth_3571_, lean_object* v_keys_3572_, lean_object* v_vals_3573_, lean_object* v_i_3574_, lean_object* v_entries_3575_){
_start:
{
lean_object* v___x_3576_; uint8_t v___x_3577_; 
v___x_3576_ = lean_array_get_size(v_keys_3572_);
v___x_3577_ = lean_nat_dec_lt(v_i_3574_, v___x_3576_);
if (v___x_3577_ == 0)
{
lean_dec(v_i_3574_);
return v_entries_3575_;
}
else
{
lean_object* v_k_3578_; lean_object* v_v_3579_; uint64_t v___x_3580_; size_t v_h_3581_; size_t v___x_3582_; lean_object* v___x_3583_; size_t v___x_3584_; size_t v___x_3585_; size_t v___x_3586_; size_t v_h_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; 
v_k_3578_ = lean_array_fget_borrowed(v_keys_3572_, v_i_3574_);
v_v_3579_ = lean_array_fget_borrowed(v_vals_3573_, v_i_3574_);
v___x_3580_ = l_Lean_instHashableMVarId_hash(v_k_3578_);
v_h_3581_ = lean_uint64_to_usize(v___x_3580_);
v___x_3582_ = ((size_t)5ULL);
v___x_3583_ = lean_unsigned_to_nat(1u);
v___x_3584_ = ((size_t)1ULL);
v___x_3585_ = lean_usize_sub(v_depth_3571_, v___x_3584_);
v___x_3586_ = lean_usize_mul(v___x_3582_, v___x_3585_);
v_h_3587_ = lean_usize_shift_right(v_h_3581_, v___x_3586_);
v___x_3588_ = lean_nat_add(v_i_3574_, v___x_3583_);
lean_dec(v_i_3574_);
lean_inc(v_v_3579_);
lean_inc(v_k_3578_);
v___x_3589_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_entries_3575_, v_h_3587_, v_depth_3571_, v_k_3578_, v_v_3579_);
v_i_3574_ = v___x_3588_;
v_entries_3575_ = v___x_3589_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_depth_3591_, lean_object* v_keys_3592_, lean_object* v_vals_3593_, lean_object* v_i_3594_, lean_object* v_entries_3595_){
_start:
{
size_t v_depth_boxed_3596_; lean_object* v_res_3597_; 
v_depth_boxed_3596_ = lean_unbox_usize(v_depth_3591_);
lean_dec(v_depth_3591_);
v_res_3597_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_boxed_3596_, v_keys_3592_, v_vals_3593_, v_i_3594_, v_entries_3595_);
lean_dec_ref(v_vals_3593_);
lean_dec_ref(v_keys_3592_);
return v_res_3597_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_3598_, lean_object* v_x_3599_, lean_object* v_x_3600_, lean_object* v_x_3601_, lean_object* v_x_3602_){
_start:
{
size_t v_x_8613__boxed_3603_; size_t v_x_8614__boxed_3604_; lean_object* v_res_3605_; 
v_x_8613__boxed_3603_ = lean_unbox_usize(v_x_3599_);
lean_dec(v_x_3599_);
v_x_8614__boxed_3604_ = lean_unbox_usize(v_x_3600_);
lean_dec(v_x_3600_);
v_res_3605_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_x_3598_, v_x_8613__boxed_3603_, v_x_8614__boxed_3604_, v_x_3601_, v_x_3602_);
return v_res_3605_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1___redArg(lean_object* v_x_3606_, lean_object* v_x_3607_, lean_object* v_x_3608_){
_start:
{
uint64_t v___x_3609_; size_t v___x_3610_; size_t v___x_3611_; lean_object* v___x_3612_; 
v___x_3609_ = l_Lean_instHashableMVarId_hash(v_x_3607_);
v___x_3610_ = lean_uint64_to_usize(v___x_3609_);
v___x_3611_ = ((size_t)1ULL);
v___x_3612_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_x_3606_, v___x_3610_, v___x_3611_, v_x_3607_, v_x_3608_);
return v___x_3612_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(lean_object* v_mvarId_3613_, lean_object* v_val_3614_, lean_object* v___y_3615_){
_start:
{
lean_object* v___x_3617_; lean_object* v_mctx_3618_; lean_object* v_cache_3619_; lean_object* v_zetaDeltaFVarIds_3620_; lean_object* v_postponed_3621_; lean_object* v_diag_3622_; lean_object* v___x_3624_; uint8_t v_isShared_3625_; uint8_t v_isSharedCheck_3651_; 
v___x_3617_ = lean_st_ref_take(v___y_3615_);
v_mctx_3618_ = lean_ctor_get(v___x_3617_, 0);
v_cache_3619_ = lean_ctor_get(v___x_3617_, 1);
v_zetaDeltaFVarIds_3620_ = lean_ctor_get(v___x_3617_, 2);
v_postponed_3621_ = lean_ctor_get(v___x_3617_, 3);
v_diag_3622_ = lean_ctor_get(v___x_3617_, 4);
v_isSharedCheck_3651_ = !lean_is_exclusive(v___x_3617_);
if (v_isSharedCheck_3651_ == 0)
{
v___x_3624_ = v___x_3617_;
v_isShared_3625_ = v_isSharedCheck_3651_;
goto v_resetjp_3623_;
}
else
{
lean_inc(v_diag_3622_);
lean_inc(v_postponed_3621_);
lean_inc(v_zetaDeltaFVarIds_3620_);
lean_inc(v_cache_3619_);
lean_inc(v_mctx_3618_);
lean_dec(v___x_3617_);
v___x_3624_ = lean_box(0);
v_isShared_3625_ = v_isSharedCheck_3651_;
goto v_resetjp_3623_;
}
v_resetjp_3623_:
{
lean_object* v_depth_3626_; lean_object* v_levelAssignDepth_3627_; lean_object* v_lmvarCounter_3628_; lean_object* v_mvarCounter_3629_; lean_object* v_lDecls_3630_; lean_object* v_decls_3631_; lean_object* v_userNames_3632_; lean_object* v_lAssignment_3633_; lean_object* v_eAssignment_3634_; lean_object* v_dAssignment_3635_; lean_object* v_instanceTypedMVars_3636_; lean_object* v___x_3638_; uint8_t v_isShared_3639_; uint8_t v_isSharedCheck_3650_; 
v_depth_3626_ = lean_ctor_get(v_mctx_3618_, 0);
v_levelAssignDepth_3627_ = lean_ctor_get(v_mctx_3618_, 1);
v_lmvarCounter_3628_ = lean_ctor_get(v_mctx_3618_, 2);
v_mvarCounter_3629_ = lean_ctor_get(v_mctx_3618_, 3);
v_lDecls_3630_ = lean_ctor_get(v_mctx_3618_, 4);
v_decls_3631_ = lean_ctor_get(v_mctx_3618_, 5);
v_userNames_3632_ = lean_ctor_get(v_mctx_3618_, 6);
v_lAssignment_3633_ = lean_ctor_get(v_mctx_3618_, 7);
v_eAssignment_3634_ = lean_ctor_get(v_mctx_3618_, 8);
v_dAssignment_3635_ = lean_ctor_get(v_mctx_3618_, 9);
v_instanceTypedMVars_3636_ = lean_ctor_get(v_mctx_3618_, 10);
v_isSharedCheck_3650_ = !lean_is_exclusive(v_mctx_3618_);
if (v_isSharedCheck_3650_ == 0)
{
v___x_3638_ = v_mctx_3618_;
v_isShared_3639_ = v_isSharedCheck_3650_;
goto v_resetjp_3637_;
}
else
{
lean_inc(v_instanceTypedMVars_3636_);
lean_inc(v_dAssignment_3635_);
lean_inc(v_eAssignment_3634_);
lean_inc(v_lAssignment_3633_);
lean_inc(v_userNames_3632_);
lean_inc(v_decls_3631_);
lean_inc(v_lDecls_3630_);
lean_inc(v_mvarCounter_3629_);
lean_inc(v_lmvarCounter_3628_);
lean_inc(v_levelAssignDepth_3627_);
lean_inc(v_depth_3626_);
lean_dec(v_mctx_3618_);
v___x_3638_ = lean_box(0);
v_isShared_3639_ = v_isSharedCheck_3650_;
goto v_resetjp_3637_;
}
v_resetjp_3637_:
{
lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3643_; 
v___x_3640_ = lean_box(0);
v___x_3641_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1___redArg(v_eAssignment_3634_, v_mvarId_3613_, v_val_3614_);
if (v_isShared_3639_ == 0)
{
lean_ctor_set(v___x_3638_, 8, v___x_3641_);
v___x_3643_ = v___x_3638_;
goto v_reusejp_3642_;
}
else
{
lean_object* v_reuseFailAlloc_3649_; 
v_reuseFailAlloc_3649_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_3649_, 0, v_depth_3626_);
lean_ctor_set(v_reuseFailAlloc_3649_, 1, v_levelAssignDepth_3627_);
lean_ctor_set(v_reuseFailAlloc_3649_, 2, v_lmvarCounter_3628_);
lean_ctor_set(v_reuseFailAlloc_3649_, 3, v_mvarCounter_3629_);
lean_ctor_set(v_reuseFailAlloc_3649_, 4, v_lDecls_3630_);
lean_ctor_set(v_reuseFailAlloc_3649_, 5, v_decls_3631_);
lean_ctor_set(v_reuseFailAlloc_3649_, 6, v_userNames_3632_);
lean_ctor_set(v_reuseFailAlloc_3649_, 7, v_lAssignment_3633_);
lean_ctor_set(v_reuseFailAlloc_3649_, 8, v___x_3641_);
lean_ctor_set(v_reuseFailAlloc_3649_, 9, v_dAssignment_3635_);
lean_ctor_set(v_reuseFailAlloc_3649_, 10, v_instanceTypedMVars_3636_);
v___x_3643_ = v_reuseFailAlloc_3649_;
goto v_reusejp_3642_;
}
v_reusejp_3642_:
{
lean_object* v___x_3645_; 
if (v_isShared_3625_ == 0)
{
lean_ctor_set(v___x_3624_, 0, v___x_3643_);
v___x_3645_ = v___x_3624_;
goto v_reusejp_3644_;
}
else
{
lean_object* v_reuseFailAlloc_3648_; 
v_reuseFailAlloc_3648_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3648_, 0, v___x_3643_);
lean_ctor_set(v_reuseFailAlloc_3648_, 1, v_cache_3619_);
lean_ctor_set(v_reuseFailAlloc_3648_, 2, v_zetaDeltaFVarIds_3620_);
lean_ctor_set(v_reuseFailAlloc_3648_, 3, v_postponed_3621_);
lean_ctor_set(v_reuseFailAlloc_3648_, 4, v_diag_3622_);
v___x_3645_ = v_reuseFailAlloc_3648_;
goto v_reusejp_3644_;
}
v_reusejp_3644_:
{
lean_object* v___x_3646_; uint8_t v_tag_3647_; 
v___x_3646_ = lean_st_ref_put(v___y_3615_, v___x_3645_);
v_tag_3647_ = 0;
struct lean_results_1 _res = {v___x_3640_, v_tag_3647_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg___boxed(lean_object* v_mvarId_3652_, lean_object* v_val_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_){
_start:
{
lean_object* v_res_3656_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(v_mvarId_3652_, v_val_3653_, v___y_3654_);
v_res_3656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3656_, 0, _res.v0);
}
lean_dec(v___y_3654_);
return v_res_3656_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1(lean_object* v_g_3657_, lean_object* v_snd_3658_, lean_object* v_fst_3659_, lean_object* v_name_3660_, lean_object* v_source_3661_, lean_object* v_fst_3662_, lean_object* v_value_3663_, lean_object* v_type_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_){
_start:
{
lean_object* v___y_3672_; uint8_t v___y_3673_; 
lean_inc(v_g_3657_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_g_3657_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_);
v___y_3672_ = _res.v0;
v___y_3673_ = _res.v1;
}
if (v___y_3673_ == 0)
{
lean_object* v___y_3674_; uint8_t v___y_3675_; 
lean_inc(v_g_3657_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_g_3657_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_);
v___y_3674_ = _res.v0;
v___y_3675_ = _res.v1;
}
if (v___y_3675_ == 0)
{
lean_object* v___y_3676_; uint8_t v___y_3677_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_3672_, v___y_3674_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_);
v___y_3676_ = _res.v0;
v___y_3677_ = _res.v1;
}
if (v___y_3677_ == 0)
{
lean_object* v___x_3678_; lean_object* v___x_3679_; size_t v_sz_3680_; size_t v___x_3681_; lean_object* v___y_3682_; uint8_t v___y_3683_; 
v___x_3678_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip(v_snd_3658_);
v___x_3679_ = l_Array_reverse___redArg(v___x_3678_);
v_sz_3680_ = lean_array_size(v___x_3679_);
v___x_3681_ = ((size_t)0ULL);
lean_inc(v___y_3676_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(v___x_3679_, v_sz_3680_, v___x_3681_, v___y_3676_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_);
v___y_3682_ = _res.v0;
v___y_3683_ = _res.v1;
}
lean_dec_ref(v___x_3679_);
if (v___y_3683_ == 0)
{
lean_object* v___y_3684_; uint8_t v___y_3685_; lean_object* v___x_3686_; lean_object* v___y_3687_; uint8_t v___y_3688_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(v_g_3657_, v___y_3682_, v___y_3668_);
v___y_3684_ = _res.v0;
v___y_3685_ = _res.v1;
}
lean_dec(v___y_3684_);
v___x_3686_ = l_Lean_Expr_mvarId_x21(v___y_3676_);
lean_dec(v___y_3676_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessMVar(v___x_3686_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_);
v___y_3687_ = _res.v0;
v___y_3688_ = _res.v1;
}
if (v___y_3688_ == 0)
{
lean_object* v___f_3689_; 
lean_inc(v___y_3687_);
v___f_3689_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___boxed), 14, 7);
lean_closure_set(v___f_3689_, 0, v_fst_3659_);
lean_closure_set(v___f_3689_, 1, v_name_3660_);
lean_closure_set(v___f_3689_, 2, v_source_3661_);
lean_closure_set(v___f_3689_, 3, v___y_3687_);
lean_closure_set(v___f_3689_, 4, v_fst_3662_);
lean_closure_set(v___f_3689_, 5, v_value_3663_);
lean_closure_set(v___f_3689_, 6, v_type_3664_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v___y_3687_, v___f_3689_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_);
}
else
{
uint8_t v_tag_3692_; 
lean_dec_ref(v_type_3664_);
lean_dec_ref(v_value_3663_);
lean_dec(v_fst_3662_);
lean_dec(v_source_3661_);
lean_dec(v_name_3660_);
lean_dec_ref(v_fst_3659_);
v_tag_3692_ = 1;
struct lean_results_1 _res = {v___y_3687_, v_tag_3692_};
return _res;
}
}
else
{
uint8_t v_tag_3693_; 
lean_dec(v___y_3676_);
lean_dec_ref(v_type_3664_);
lean_dec_ref(v_value_3663_);
lean_dec(v_fst_3662_);
lean_dec(v_source_3661_);
lean_dec(v_name_3660_);
lean_dec_ref(v_fst_3659_);
lean_dec(v_g_3657_);
v_tag_3693_ = 1;
struct lean_results_1 _res = {v___y_3682_, v_tag_3693_};
return _res;
}
}
else
{
uint8_t v_tag_3694_; 
lean_dec_ref(v_type_3664_);
lean_dec_ref(v_value_3663_);
lean_dec(v_fst_3662_);
lean_dec(v_source_3661_);
lean_dec(v_name_3660_);
lean_dec_ref(v_fst_3659_);
lean_dec(v_g_3657_);
v_tag_3694_ = 1;
struct lean_results_1 _res = {v___y_3676_, v_tag_3694_};
return _res;
}
}
else
{
uint8_t v_tag_3695_; 
lean_dec(v___y_3672_);
lean_dec_ref(v_type_3664_);
lean_dec_ref(v_value_3663_);
lean_dec(v_fst_3662_);
lean_dec(v_source_3661_);
lean_dec(v_name_3660_);
lean_dec_ref(v_fst_3659_);
lean_dec(v_g_3657_);
v_tag_3695_ = 1;
struct lean_results_1 _res = {v___y_3674_, v_tag_3695_};
return _res;
}
}
else
{
uint8_t v_tag_3696_; 
lean_dec_ref(v_type_3664_);
lean_dec_ref(v_value_3663_);
lean_dec(v_fst_3662_);
lean_dec(v_source_3661_);
lean_dec(v_name_3660_);
lean_dec_ref(v_fst_3659_);
lean_dec(v_g_3657_);
v_tag_3696_ = 1;
struct lean_results_1 _res = {v___y_3672_, v_tag_3696_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1___boxed(lean_object* v_g_3697_, lean_object* v_snd_3698_, lean_object* v_fst_3699_, lean_object* v_name_3700_, lean_object* v_source_3701_, lean_object* v_fst_3702_, lean_object* v_value_3703_, lean_object* v_type_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_){
_start:
{
lean_object* v_res_3712_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1(v_g_3697_, v_snd_3698_, v_fst_3699_, v_name_3700_, v_source_3701_, v_fst_3702_, v_value_3703_, v_type_3704_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_);
v_res_3712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3712_, 0, _res.v0);
}
lean_dec(v___y_3710_);
lean_dec_ref(v___y_3709_);
lean_dec(v___y_3708_);
lean_dec_ref(v___y_3707_);
lean_dec(v___y_3706_);
lean_dec_ref(v___y_3705_);
lean_dec_ref(v_snd_3698_);
return v_res_3712_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize(lean_object* v_g_3713_, lean_object* v_hyp_3714_, lean_object* v_cfg_3715_, lean_object* v_a_3716_, lean_object* v_a_3717_, lean_object* v_a_3718_, lean_object* v_a_3719_, lean_object* v_a_3720_, lean_object* v_a_3721_){
_start:
{
lean_object* v___y_3723_; uint8_t v___y_3724_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize(v_cfg_3715_, v_hyp_3714_, v_a_3716_, v_a_3717_, v_a_3718_, v_a_3719_, v_a_3720_, v_a_3721_);
v___y_3723_ = _res.v0;
v___y_3724_ = _res.v1;
}
if (v___y_3724_ == 0)
{
lean_object* v_name_3725_; lean_object* v_type_3726_; lean_object* v_value_3727_; lean_object* v_source_3728_; lean_object* v___y_3729_; uint8_t v___y_3730_; 
v_name_3725_ = lean_ctor_get(v___y_3723_, 0);
lean_inc(v_name_3725_);
v_type_3726_ = lean_ctor_get(v___y_3723_, 1);
lean_inc_ref_n(v_type_3726_, 2);
v_value_3727_ = lean_ctor_get(v___y_3723_, 2);
lean_inc_ref(v_value_3727_);
v_source_3728_ = lean_ctor_get(v___y_3723_, 3);
lean_inc(v_source_3728_);
lean_dec(v___y_3723_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns(v_type_3726_, v_a_3716_, v_a_3717_, v_a_3718_, v_a_3719_, v_a_3720_, v_a_3721_);
v___y_3729_ = _res.v0;
v___y_3730_ = _res.v1;
}
if (v___y_3730_ == 0)
{
lean_object* v_snd_3731_; lean_object* v_snd_3732_; lean_object* v_fst_3733_; lean_object* v_fst_3734_; lean_object* v_skFnDecls_3735_; lean_object* v_skHypDecls_3736_; lean_object* v___f_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; 
v_snd_3731_ = lean_ctor_get(v___y_3729_, 1);
lean_inc(v_snd_3731_);
v_snd_3732_ = lean_ctor_get(v_snd_3731_, 1);
lean_inc(v_snd_3732_);
v_fst_3733_ = lean_ctor_get(v___y_3729_, 0);
lean_inc(v_fst_3733_);
lean_dec(v___y_3729_);
v_fst_3734_ = lean_ctor_get(v_snd_3731_, 0);
lean_inc(v_fst_3734_);
lean_dec(v_snd_3731_);
v_skFnDecls_3735_ = lean_ctor_get(v_snd_3732_, 0);
lean_inc_ref(v_skFnDecls_3735_);
v_skHypDecls_3736_ = lean_ctor_get(v_snd_3732_, 2);
lean_inc_ref(v_skHypDecls_3736_);
lean_inc(v_g_3713_);
v___f_3737_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1___boxed), 15, 8);
lean_closure_set(v___f_3737_, 0, v_g_3713_);
lean_closure_set(v___f_3737_, 1, v_snd_3732_);
lean_closure_set(v___f_3737_, 2, v_fst_3733_);
lean_closure_set(v___f_3737_, 3, v_name_3725_);
lean_closure_set(v___f_3737_, 4, v_source_3728_);
lean_closure_set(v___f_3737_, 5, v_fst_3734_);
lean_closure_set(v___f_3737_, 6, v_value_3727_);
lean_closure_set(v___f_3737_, 7, v_type_3726_);
v___x_3738_ = l_Array_append___redArg(v_skFnDecls_3735_, v_skHypDecls_3736_);
lean_dec_ref(v_skHypDecls_3736_);
v___x_3739_ = lean_array_to_list(v___x_3738_);
v___x_3740_ = lean_alloc_closure((void*)(l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___boxed), 10, 3);
lean_closure_set(v___x_3740_, 0, lean_box(0));
lean_closure_set(v___x_3740_, 1, v___x_3739_);
lean_closure_set(v___x_3740_, 2, v___f_3737_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_g_3713_, v___x_3740_, v_a_3716_, v_a_3717_, v_a_3718_, v_a_3719_, v_a_3720_, v_a_3721_);
}
else
{
uint8_t v_tag_3743_; 
lean_dec(v_source_3728_);
lean_dec_ref(v_value_3727_);
lean_dec_ref(v_type_3726_);
lean_dec(v_name_3725_);
lean_dec(v_g_3713_);
v_tag_3743_ = 1;
struct lean_results_1 _res = {v___y_3729_, v_tag_3743_};
return _res;
}
}
else
{
uint8_t v_tag_3744_; 
lean_dec(v_g_3713_);
v_tag_3744_ = 1;
struct lean_results_1 _res = {v___y_3723_, v_tag_3744_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___boxed(lean_object* v_g_3745_, lean_object* v_hyp_3746_, lean_object* v_cfg_3747_, lean_object* v_a_3748_, lean_object* v_a_3749_, lean_object* v_a_3750_, lean_object* v_a_3751_, lean_object* v_a_3752_, lean_object* v_a_3753_, lean_object* v_a_3754_){
_start:
{
lean_object* v_res_3755_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize(v_g_3745_, v_hyp_3746_, v_cfg_3747_, v_a_3748_, v_a_3749_, v_a_3750_, v_a_3751_, v_a_3752_, v_a_3753_);
v_res_3755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3755_, 0, _res.v0);
}
lean_dec(v_a_3753_);
lean_dec_ref(v_a_3752_);
lean_dec(v_a_3751_);
lean_dec_ref(v_a_3750_);
lean_dec(v_a_3749_);
lean_dec_ref(v_a_3748_);
lean_dec_ref(v_cfg_3747_);
return v_res_3755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0(lean_object* v_as_3756_, size_t v_sz_3757_, size_t v_i_3758_, lean_object* v_b_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(v_as_3756_, v_sz_3757_, v_i_3758_, v_b_3759_, v___y_3762_, v___y_3763_, v___y_3764_, v___y_3765_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___boxed(lean_object* v_as_3769_, lean_object* v_sz_3770_, lean_object* v_i_3771_, lean_object* v_b_3772_, lean_object* v___y_3773_, lean_object* v___y_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_){
_start:
{
size_t v_sz_boxed_3780_; size_t v_i_boxed_3781_; lean_object* v_res_3782_; 
v_sz_boxed_3780_ = lean_unbox_usize(v_sz_3770_);
lean_dec(v_sz_3770_);
v_i_boxed_3781_ = lean_unbox_usize(v_i_3771_);
lean_dec(v_i_3771_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0(v_as_3769_, v_sz_boxed_3780_, v_i_boxed_3781_, v_b_3772_, v___y_3773_, v___y_3774_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_);
v_res_3782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3782_, 0, _res.v0);
}
lean_dec(v___y_3778_);
lean_dec_ref(v___y_3777_);
lean_dec(v___y_3776_);
lean_dec_ref(v___y_3775_);
lean_dec(v___y_3774_);
lean_dec_ref(v___y_3773_);
lean_dec_ref(v_as_3769_);
return v_res_3782_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1(lean_object* v_mvarId_3783_, lean_object* v_val_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_, lean_object* v___y_3790_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(v_mvarId_3783_, v_val_3784_, v___y_3788_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___boxed(lean_object* v_mvarId_3794_, lean_object* v_val_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_){
_start:
{
lean_object* v_res_3803_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1(v_mvarId_3794_, v_val_3795_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_, v___y_3801_);
v_res_3803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3803_, 0, _res.v0);
}
lean_dec(v___y_3801_);
lean_dec_ref(v___y_3800_);
lean_dec(v___y_3799_);
lean_dec_ref(v___y_3798_);
lean_dec(v___y_3797_);
lean_dec_ref(v___y_3796_);
return v_res_3803_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1(lean_object* v_00_u03b2_3804_, lean_object* v_x_3805_, lean_object* v_x_3806_, lean_object* v_x_3807_){
_start:
{
lean_object* v___x_3808_; 
v___x_3808_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1___redArg(v_x_3805_, v_x_3806_, v_x_3807_);
return v___x_3808_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_3809_, lean_object* v_x_3810_, size_t v_x_3811_, size_t v_x_3812_, lean_object* v_x_3813_, lean_object* v_x_3814_){
_start:
{
lean_object* v___x_3815_; 
v___x_3815_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_x_3810_, v_x_3811_, v_x_3812_, v_x_3813_, v_x_3814_);
return v___x_3815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_3816_, lean_object* v_x_3817_, lean_object* v_x_3818_, lean_object* v_x_3819_, lean_object* v_x_3820_, lean_object* v_x_3821_){
_start:
{
size_t v_x_9028__boxed_3822_; size_t v_x_9029__boxed_3823_; lean_object* v_res_3824_; 
v_x_9028__boxed_3822_ = lean_unbox_usize(v_x_3818_);
lean_dec(v_x_3818_);
v_x_9029__boxed_3823_ = lean_unbox_usize(v_x_3819_);
lean_dec(v_x_3819_);
v_res_3824_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3(v_00_u03b2_3816_, v_x_3817_, v_x_9028__boxed_3822_, v_x_9029__boxed_3823_, v_x_3820_, v_x_3821_);
return v_res_3824_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_3825_, lean_object* v_n_3826_, lean_object* v_k_3827_, lean_object* v_v_3828_){
_start:
{
lean_object* v___x_3829_; 
v___x_3829_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4___redArg(v_n_3826_, v_k_3827_, v_v_3828_);
return v___x_3829_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_3830_, size_t v_depth_3831_, lean_object* v_keys_3832_, lean_object* v_vals_3833_, lean_object* v_heq_3834_, lean_object* v_i_3835_, lean_object* v_entries_3836_){
_start:
{
lean_object* v___x_3837_; 
v___x_3837_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_3831_, v_keys_3832_, v_vals_3833_, v_i_3835_, v_entries_3836_);
return v___x_3837_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b2_3838_, lean_object* v_depth_3839_, lean_object* v_keys_3840_, lean_object* v_vals_3841_, lean_object* v_heq_3842_, lean_object* v_i_3843_, lean_object* v_entries_3844_){
_start:
{
size_t v_depth_boxed_3845_; lean_object* v_res_3846_; 
v_depth_boxed_3845_ = lean_unbox_usize(v_depth_3839_);
lean_dec(v_depth_3839_);
v_res_3846_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5(v_00_u03b2_3838_, v_depth_boxed_3845_, v_keys_3840_, v_vals_3841_, v_heq_3842_, v_i_3843_, v_entries_3844_);
lean_dec_ref(v_vals_3841_);
lean_dec_ref(v_keys_3840_);
return v_res_3846_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_3847_, lean_object* v_x_3848_, lean_object* v_x_3849_, lean_object* v_x_3850_, lean_object* v_x_3851_){
_start:
{
lean_object* v___x_3852_; 
v___x_3852_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_x_3848_, v_x_3849_, v_x_3850_, v_x_3851_);
return v___x_3852_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0(lean_object* v_x_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_, lean_object* v___y_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_, lean_object* v___y_3862_){
_start:
{
lean_object* v___x_3864_; 
lean_inc(v___y_3858_);
lean_inc_ref(v___y_3857_);
lean_inc(v___y_3856_);
lean_inc_ref(v___y_3855_);
lean_inc(v___y_3854_);
v___x_3864_ = lean_apply_10(v_x_3853_, v___y_3854_, v___y_3855_, v___y_3856_, v___y_3857_, v___y_3858_, v___y_3859_, v___y_3860_, v___y_3861_, v___y_3862_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3864_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3864_);
lean_dec_ref(v___x_3864_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0___boxed(lean_object* v_x_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_, lean_object* v___y_3875_){
_start:
{
lean_object* v_res_3876_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0(v_x_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_, v___y_3873_, v___y_3874_);
v_res_3876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3876_, 0, _res.v0);
}
lean_dec(v___y_3870_);
lean_dec_ref(v___y_3869_);
lean_dec(v___y_3868_);
lean_dec_ref(v___y_3867_);
lean_dec(v___y_3866_);
return v_res_3876_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(lean_object* v_mvarId_3877_, lean_object* v_x_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_){
_start:
{
lean_object* v___f_3889_; lean_object* v___y_3890_; uint8_t v___y_3891_; 
lean_inc(v___y_3883_);
lean_inc_ref(v___y_3882_);
lean_inc(v___y_3881_);
lean_inc_ref(v___y_3880_);
lean_inc(v___y_3879_);
v___f_3889_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_3889_, 0, v_x_3878_);
lean_closure_set(v___f_3889_, 1, v___y_3879_);
lean_closure_set(v___f_3889_, 2, v___y_3880_);
lean_closure_set(v___f_3889_, 3, v___y_3881_);
lean_closure_set(v___f_3889_, 4, v___y_3882_);
lean_closure_set(v___f_3889_, 5, v___y_3883_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3877_, v___f_3889_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_);
v___y_3890_ = _res.v0;
v___y_3891_ = _res.v1;
}
if (v___y_3891_ == 0)
{
struct lean_results_1 _res = {v___y_3890_, v___y_3891_};
return _res;
}
else
{
uint8_t v_tag_3892_; 
v_tag_3892_ = 1;
struct lean_results_1 _res = {v___y_3890_, v_tag_3892_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___boxed(lean_object* v_mvarId_3893_, lean_object* v_x_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_){
_start:
{
lean_object* v_res_3905_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_mvarId_3893_, v_x_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_);
v_res_3905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3905_, 0, _res.v0);
}
lean_dec(v___y_3903_);
lean_dec_ref(v___y_3902_);
lean_dec(v___y_3901_);
lean_dec_ref(v___y_3900_);
lean_dec(v___y_3899_);
lean_dec_ref(v___y_3898_);
lean_dec(v___y_3897_);
lean_dec_ref(v___y_3896_);
lean_dec(v___y_3895_);
return v_res_3905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0(lean_object* v_00_u03b1_3906_, lean_object* v_mvarId_3907_, lean_object* v_x_3908_, lean_object* v___y_3909_, lean_object* v___y_3910_, lean_object* v___y_3911_, lean_object* v___y_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_, lean_object* v___y_3917_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_mvarId_3907_, v_x_3908_, v___y_3909_, v___y_3910_, v___y_3911_, v___y_3912_, v___y_3913_, v___y_3914_, v___y_3915_, v___y_3916_, v___y_3917_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___boxed(lean_object* v_00_u03b1_3921_, lean_object* v_mvarId_3922_, lean_object* v_x_3923_, lean_object* v___y_3924_, lean_object* v___y_3925_, lean_object* v___y_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_){
_start:
{
lean_object* v_res_3934_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0(v_00_u03b1_3921_, v_mvarId_3922_, v_x_3923_, v___y_3924_, v___y_3925_, v___y_3926_, v___y_3927_, v___y_3928_, v___y_3929_, v___y_3930_, v___y_3931_, v___y_3932_);
v_res_3934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3934_, 0, _res.v0);
}
lean_dec(v___y_3932_);
lean_dec_ref(v___y_3931_);
lean_dec(v___y_3930_);
lean_dec_ref(v___y_3929_);
lean_dec(v___y_3928_);
lean_dec_ref(v___y_3927_);
lean_dec(v___y_3926_);
lean_dec_ref(v___y_3925_);
lean_dec(v___y_3924_);
return v_res_3934_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(lean_object* v_mvarId_3935_, lean_object* v_x_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_){
_start:
{
lean_object* v___y_3942_; uint8_t v___y_3943_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3935_, v_x_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_);
v___y_3942_ = _res.v0;
v___y_3943_ = _res.v1;
}
if (v___y_3943_ == 0)
{
uint8_t v_tag_3944_; 
v_tag_3944_ = 0;
struct lean_results_1 _res = {v___y_3942_, v_tag_3944_};
return _res;
}
else
{
uint8_t v_tag_3945_; 
v_tag_3945_ = 1;
struct lean_results_1 _res = {v___y_3942_, v_tag_3945_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg___boxed(lean_object* v_mvarId_3946_, lean_object* v_x_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_, lean_object* v___y_3952_){
_start:
{
lean_object* v_res_3953_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(v_mvarId_3946_, v_x_3947_, v___y_3948_, v___y_3949_, v___y_3950_, v___y_3951_);
v_res_3953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3953_, 0, _res.v0);
}
lean_dec(v___y_3951_);
lean_dec_ref(v___y_3950_);
lean_dec(v___y_3949_);
lean_dec_ref(v___y_3948_);
return v_res_3953_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2(lean_object* v_00_u03b1_3954_, lean_object* v_mvarId_3955_, lean_object* v_x_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_, lean_object* v___y_3960_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(v_mvarId_3955_, v_x_3956_, v___y_3957_, v___y_3958_, v___y_3959_, v___y_3960_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___boxed(lean_object* v_00_u03b1_3964_, lean_object* v_mvarId_3965_, lean_object* v_x_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_){
_start:
{
lean_object* v_res_3972_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2(v_00_u03b1_3964_, v_mvarId_3965_, v_x_3966_, v___y_3967_, v___y_3968_, v___y_3969_, v___y_3970_);
v_res_3972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3972_, 0, _res.v0);
}
lean_dec(v___y_3970_);
lean_dec_ref(v___y_3969_);
lean_dec(v___y_3968_);
lean_dec_ref(v___y_3967_);
return v_res_3972_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2(lean_object* v_snd_3973_, lean_object* v_a_3974_, lean_object* v_cfg_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_){
_start:
{
return l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize(v_snd_3973_, v_a_3974_, v_cfg_3975_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2___boxed(lean_object* v_snd_3988_, lean_object* v_a_3989_, lean_object* v_cfg_3990_, lean_object* v___y_3991_, lean_object* v___y_3992_, lean_object* v___y_3993_, lean_object* v___y_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_){
_start:
{
lean_object* v_res_4001_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2(v_snd_3988_, v_a_3989_, v_cfg_3990_, v___y_3991_, v___y_3992_, v___y_3993_, v___y_3994_, v___y_3995_, v___y_3996_, v___y_3997_, v___y_3998_, v___y_3999_);
v_res_4001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4001_, 0, _res.v0);
}
lean_dec(v___y_3999_);
lean_dec_ref(v___y_3998_);
lean_dec(v___y_3997_);
lean_dec_ref(v___y_3996_);
lean_dec(v___y_3995_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3993_);
lean_dec_ref(v___y_3992_);
lean_dec(v___y_3991_);
lean_dec_ref(v_cfg_3990_);
return v_res_4001_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0(lean_object* v_e_4002_){
_start:
{
lean_object* v___x_4003_; uint8_t v___x_4004_; 
v___x_4003_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__1));
v___x_4004_ = l_Lean_Expr_isConstOf(v_e_4002_, v___x_4003_);
return v___x_4004_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0___boxed(lean_object* v_e_4005_){
_start:
{
uint8_t v_res_4006_; lean_object* v_r_4007_; 
v_res_4006_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0(v_e_4005_);
lean_dec_ref(v_e_4005_);
v_r_4007_ = lean_box(v_res_4006_);
return v_r_4007_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1(lean_object* v_hyp_4008_, lean_object* v_cfg_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_){
_start:
{
return l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall(v_hyp_4008_, v_cfg_4009_, v___y_4013_, v___y_4014_, v___y_4015_, v___y_4016_, v___y_4017_, v___y_4018_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1___boxed(lean_object* v_hyp_4022_, lean_object* v_cfg_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_){
_start:
{
lean_object* v_res_4034_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1(v_hyp_4022_, v_cfg_4023_, v___y_4024_, v___y_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_, v___y_4030_, v___y_4031_, v___y_4032_);
v_res_4034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4034_, 0, _res.v0);
}
lean_dec(v___y_4032_);
lean_dec_ref(v___y_4031_);
lean_dec(v___y_4030_);
lean_dec_ref(v___y_4029_);
lean_dec(v___y_4028_);
lean_dec_ref(v___y_4027_);
lean_dec(v___y_4026_);
lean_dec_ref(v___y_4025_);
lean_dec(v___y_4024_);
lean_dec_ref(v_cfg_4023_);
return v_res_4034_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1(lean_object* v_cfg_4036_, lean_object* v_as_4037_, size_t v_sz_4038_, size_t v_i_4039_, lean_object* v_b_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_, lean_object* v___y_4044_, lean_object* v___y_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_){
_start:
{
uint8_t v___x_4051_; 
v___x_4051_ = lean_usize_dec_lt(v_i_4039_, v_sz_4038_);
if (v___x_4051_ == 0)
{
uint8_t v_tag_4052_; 
lean_dec_ref(v_cfg_4036_);
v_tag_4052_ = 0;
struct lean_results_1 _res = {v_b_4040_, v_tag_4052_};
return _res;
}
else
{
lean_object* v_fst_4053_; lean_object* v_snd_4054_; lean_object* v___x_4056_; uint8_t v_isShared_4057_; uint8_t v_isSharedCheck_4092_; 
v_fst_4053_ = lean_ctor_get(v_b_4040_, 0);
v_snd_4054_ = lean_ctor_get(v_b_4040_, 1);
v_isSharedCheck_4092_ = !lean_is_exclusive(v_b_4040_);
if (v_isSharedCheck_4092_ == 0)
{
v___x_4056_ = v_b_4040_;
v_isShared_4057_ = v_isSharedCheck_4092_;
goto v_resetjp_4055_;
}
else
{
lean_inc(v_snd_4054_);
lean_inc(v_fst_4053_);
lean_dec(v_b_4040_);
v___x_4056_ = lean_box(0);
v_isShared_4057_ = v_isSharedCheck_4092_;
goto v_resetjp_4055_;
}
v_resetjp_4055_:
{
lean_object* v_g_4059_; lean_object* v_hyp_4060_; lean_object* v___y_4061_; lean_object* v___y_4062_; lean_object* v___y_4063_; lean_object* v___y_4064_; lean_object* v___y_4065_; lean_object* v___y_4066_; lean_object* v___y_4067_; lean_object* v___y_4068_; lean_object* v___y_4069_; lean_object* v_a_4082_; lean_object* v_type_4083_; lean_object* v___f_4084_; lean_object* v___x_4085_; 
v_a_4082_ = lean_array_uget_borrowed(v_as_4037_, v_i_4039_);
v_type_4083_ = lean_ctor_get(v_a_4082_, 1);
v___f_4084_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___closed__0));
v___x_4085_ = lean_find_expr(v___f_4084_, v_type_4083_);
if (!lean_is_scalar(v___x_4085_))
{
lean_object* v___f_4086_; lean_object* v___y_4087_; uint8_t v___y_4088_; 
lean_dec_ref_known(v___x_4085_, 1);
lean_inc_ref(v_cfg_4036_);
lean_inc(v_a_4082_);
lean_inc(v_snd_4054_);
v___f_4086_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2___boxed), 13, 3);
lean_closure_set(v___f_4086_, 0, v_snd_4054_);
lean_closure_set(v___f_4086_, 1, v_a_4082_);
lean_closure_set(v___f_4086_, 2, v_cfg_4036_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_snd_4054_, v___f_4086_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_, v___y_4046_, v___y_4047_, v___y_4048_, v___y_4049_);
v___y_4087_ = _res.v0;
v___y_4088_ = _res.v1;
}
if (v___y_4088_ == 0)
{
lean_object* v_fst_4089_; lean_object* v_snd_4090_; 
v_fst_4089_ = lean_ctor_get(v___y_4087_, 0);
lean_inc(v_fst_4089_);
v_snd_4090_ = lean_ctor_get(v___y_4087_, 1);
lean_inc(v_snd_4090_);
lean_dec(v___y_4087_);
v_g_4059_ = v_fst_4089_;
v_hyp_4060_ = v_snd_4090_;
v___y_4061_ = v___y_4041_;
v___y_4062_ = v___y_4042_;
v___y_4063_ = v___y_4043_;
v___y_4064_ = v___y_4044_;
v___y_4065_ = v___y_4045_;
v___y_4066_ = v___y_4046_;
v___y_4067_ = v___y_4047_;
v___y_4068_ = v___y_4048_;
v___y_4069_ = v___y_4049_;
goto v___jp_4058_;
}
else
{
uint8_t v_tag_4091_; 
lean_del_object(v___x_4056_);
lean_dec(v_fst_4053_);
lean_dec_ref(v_cfg_4036_);
v_tag_4091_ = 1;
struct lean_results_1 _res = {v___y_4087_, v_tag_4091_};
return _res;
}
}
else
{
lean_inc(v_a_4082_);
v_g_4059_ = v_snd_4054_;
v_hyp_4060_ = v_a_4082_;
v___y_4061_ = v___y_4041_;
v___y_4062_ = v___y_4042_;
v___y_4063_ = v___y_4043_;
v___y_4064_ = v___y_4044_;
v___y_4065_ = v___y_4045_;
v___y_4066_ = v___y_4046_;
v___y_4067_ = v___y_4047_;
v___y_4068_ = v___y_4048_;
v___y_4069_ = v___y_4049_;
goto v___jp_4058_;
}
v___jp_4058_:
{
lean_object* v___f_4070_; lean_object* v___y_4071_; uint8_t v___y_4072_; 
lean_inc_ref(v_cfg_4036_);
v___f_4070_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1___boxed), 12, 2);
lean_closure_set(v___f_4070_, 0, v_hyp_4060_);
lean_closure_set(v___f_4070_, 1, v_cfg_4036_);
lean_inc(v_g_4059_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_g_4059_, v___f_4070_, v___y_4061_, v___y_4062_, v___y_4063_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
v___y_4071_ = _res.v0;
v___y_4072_ = _res.v1;
}
if (v___y_4072_ == 0)
{
lean_object* v___x_4073_; lean_object* v___x_4075_; 
v___x_4073_ = lean_array_push(v_fst_4053_, v___y_4071_);
if (v_isShared_4057_ == 0)
{
lean_ctor_set(v___x_4056_, 1, v_g_4059_);
lean_ctor_set(v___x_4056_, 0, v___x_4073_);
v___x_4075_ = v___x_4056_;
goto v_reusejp_4074_;
}
else
{
lean_object* v_reuseFailAlloc_4080_; 
v_reuseFailAlloc_4080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4080_, 0, v___x_4073_);
lean_ctor_set(v_reuseFailAlloc_4080_, 1, v_g_4059_);
v___x_4075_ = v_reuseFailAlloc_4080_;
goto v_reusejp_4074_;
}
v_reusejp_4074_:
{
size_t v___x_4076_; size_t v___x_4077_; 
v___x_4076_ = ((size_t)1ULL);
v___x_4077_ = lean_usize_add(v_i_4039_, v___x_4076_);
v_i_4039_ = v___x_4077_;
v_b_4040_ = v___x_4075_;
goto _start;
}
}
else
{
uint8_t v_tag_4081_; 
lean_dec(v_g_4059_);
lean_del_object(v___x_4056_);
lean_dec(v_fst_4053_);
lean_dec_ref(v_cfg_4036_);
v_tag_4081_ = 1;
struct lean_results_1 _res = {v___y_4071_, v_tag_4081_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___boxed(lean_object* v_cfg_4093_, lean_object* v_as_4094_, lean_object* v_sz_4095_, lean_object* v_i_4096_, lean_object* v_b_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_, lean_object* v___y_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_){
_start:
{
size_t v_sz_boxed_4108_; size_t v_i_boxed_4109_; lean_object* v_res_4110_; 
v_sz_boxed_4108_ = lean_unbox_usize(v_sz_4095_);
lean_dec(v_sz_4095_);
v_i_boxed_4109_ = lean_unbox_usize(v_i_4096_);
lean_dec(v_i_4096_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1(v_cfg_4093_, v_as_4094_, v_sz_boxed_4108_, v_i_boxed_4109_, v_b_4097_, v___y_4098_, v___y_4099_, v___y_4100_, v___y_4101_, v___y_4102_, v___y_4103_, v___y_4104_, v___y_4105_, v___y_4106_);
v_res_4110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4110_, 0, _res.v0);
}
lean_dec(v___y_4106_);
lean_dec_ref(v___y_4105_);
lean_dec(v___y_4104_);
lean_dec_ref(v___y_4103_);
lean_dec(v___y_4102_);
lean_dec_ref(v___y_4101_);
lean_dec(v___y_4100_);
lean_dec_ref(v___y_4099_);
lean_dec(v___y_4098_);
lean_dec_ref(v_as_4094_);
return v_res_4110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_epr___lam__0(lean_object* v_fst_4111_, lean_object* v_cfg_4112_, lean_object* v_snd_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_){
_start:
{
lean_object* v___y_4124_; uint8_t v___y_4125_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf(v_fst_4111_, v_cfg_4112_, v___y_4117_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_);
v___y_4124_ = _res.v0;
v___y_4125_ = _res.v1;
}
if (v___y_4125_ == 0)
{
lean_object* v___y_4126_; uint8_t v___y_4127_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten(v___y_4124_, v___y_4117_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_);
v___y_4126_ = _res.v0;
v___y_4127_ = _res.v1;
}
lean_dec(v___y_4124_);
if (v___y_4127_ == 0)
{
lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___x_4130_; size_t v_sz_4131_; size_t v___x_4132_; lean_object* v___y_4133_; uint8_t v___y_4134_; 
v___x_4128_ = lean_array_get_size(v___y_4126_);
v___x_4129_ = lean_mk_empty_array_with_capacity(v___x_4128_);
v___x_4130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4130_, 0, v___x_4129_);
lean_ctor_set(v___x_4130_, 1, v_snd_4113_);
v_sz_4131_ = lean_array_size(v___y_4126_);
v___x_4132_ = ((size_t)0ULL);
lean_inc_ref(v_cfg_4112_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1(v_cfg_4112_, v___y_4126_, v_sz_4131_, v___x_4132_, v___x_4130_, v___y_4114_, v___y_4115_, v___y_4116_, v___y_4117_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_);
v___y_4133_ = _res.v0;
v___y_4134_ = _res.v1;
}
lean_dec(v___y_4126_);
if (v___y_4134_ == 0)
{
lean_object* v_fst_4135_; lean_object* v_snd_4136_; lean_object* v___x_4138_; uint8_t v_isShared_4139_; uint8_t v_isSharedCheck_4148_; 
v_fst_4135_ = lean_ctor_get(v___y_4133_, 0);
v_snd_4136_ = lean_ctor_get(v___y_4133_, 1);
v_isSharedCheck_4148_ = !lean_is_exclusive(v___y_4133_);
if (v_isSharedCheck_4148_ == 0)
{
v___x_4138_ = v___y_4133_;
v_isShared_4139_ = v_isSharedCheck_4148_;
goto v_resetjp_4137_;
}
else
{
lean_inc(v_snd_4136_);
lean_inc(v_fst_4135_);
lean_dec(v___y_4133_);
v___x_4138_ = lean_box(0);
v_isShared_4139_ = v_isSharedCheck_4148_;
goto v_resetjp_4137_;
}
v_resetjp_4137_:
{
lean_object* v___x_4141_; 
if (v_isShared_4139_ == 0)
{
lean_ctor_set(v___x_4138_, 1, v_fst_4135_);
lean_ctor_set(v___x_4138_, 0, v_snd_4136_);
v___x_4141_ = v___x_4138_;
goto v_reusejp_4140_;
}
else
{
lean_object* v_reuseFailAlloc_4147_; 
v_reuseFailAlloc_4147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4147_, 0, v_snd_4136_);
lean_ctor_set(v_reuseFailAlloc_4147_, 1, v_fst_4135_);
v___x_4141_ = v_reuseFailAlloc_4147_;
goto v_reusejp_4140_;
}
v_reusejp_4140_:
{
lean_object* v___x_4142_; lean_object* v___y_4143_; uint8_t v___y_4144_; 
v___x_4142_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_bvDecide(v___x_4141_, v_cfg_4112_, v___y_4114_, v___y_4115_, v___y_4116_, v___y_4117_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_);
v___y_4143_ = _res.v0;
v___y_4144_ = _res.v1;
}
if (v___y_4144_ == 0)
{
uint8_t v_tag_4145_; 
lean_dec(v___y_4143_);
v_tag_4145_ = 0;
struct lean_results_1 _res = {v___x_4142_, v_tag_4145_};
return _res;
}
else
{
uint8_t v_tag_4146_; 
v_tag_4146_ = 1;
struct lean_results_1 _res = {v___y_4143_, v_tag_4146_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4149_; 
lean_dec_ref(v_cfg_4112_);
v_tag_4149_ = 1;
struct lean_results_1 _res = {v___y_4133_, v_tag_4149_};
return _res;
}
}
else
{
uint8_t v_tag_4150_; 
lean_dec(v_snd_4113_);
lean_dec_ref(v_cfg_4112_);
v_tag_4150_ = 1;
struct lean_results_1 _res = {v___y_4126_, v_tag_4150_};
return _res;
}
}
else
{
uint8_t v_tag_4151_; 
lean_dec(v_snd_4113_);
lean_dec_ref(v_cfg_4112_);
v_tag_4151_ = 1;
struct lean_results_1 _res = {v___y_4124_, v_tag_4151_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__0___boxed(lean_object* v_fst_4152_, lean_object* v_cfg_4153_, lean_object* v_snd_4154_, lean_object* v___y_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_, lean_object* v___y_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_, lean_object* v___y_4163_, lean_object* v___y_4164_){
_start:
{
lean_object* v_res_4165_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_epr___lam__0(v_fst_4152_, v_cfg_4153_, v_snd_4154_, v___y_4155_, v___y_4156_, v___y_4157_, v___y_4158_, v___y_4159_, v___y_4160_, v___y_4161_, v___y_4162_, v___y_4163_);
v_res_4165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4165_, 0, _res.v0);
}
lean_dec(v___y_4163_);
lean_dec_ref(v___y_4162_);
lean_dec(v___y_4161_);
lean_dec_ref(v___y_4160_);
lean_dec(v___y_4159_);
lean_dec_ref(v___y_4158_);
lean_dec(v___y_4157_);
lean_dec_ref(v___y_4156_);
lean_dec(v___y_4155_);
return v_res_4165_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_epr___lam__1(lean_object* v_g_4166_, lean_object* v_cfg_4167_, lean_object* v___y_4168_, lean_object* v___y_4169_, lean_object* v___y_4170_, lean_object* v___y_4171_, lean_object* v___y_4172_, lean_object* v___y_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_){
_start:
{
lean_object* v___y_4178_; uint8_t v___y_4179_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps(v_g_4166_, v___y_4171_, v___y_4172_, v___y_4173_, v___y_4174_, v___y_4175_, v___y_4176_);
v___y_4178_ = _res.v0;
v___y_4179_ = _res.v1;
}
if (v___y_4179_ == 0)
{
lean_object* v_fst_4180_; lean_object* v_snd_4181_; lean_object* v___f_4182_; lean_object* v___y_4183_; uint8_t v___y_4184_; 
v_fst_4180_ = lean_ctor_get(v___y_4178_, 0);
lean_inc(v_fst_4180_);
v_snd_4181_ = lean_ctor_get(v___y_4178_, 1);
lean_inc_n(v_snd_4181_, 3);
lean_dec(v___y_4178_);
v___f_4182_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_epr___lam__0___boxed), 13, 3);
lean_closure_set(v___f_4182_, 0, v_fst_4180_);
lean_closure_set(v___f_4182_, 1, v_cfg_4167_);
lean_closure_set(v___f_4182_, 2, v_snd_4181_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty(v_snd_4181_, v___y_4171_, v___y_4172_, v___y_4173_, v___y_4174_, v___y_4175_, v___y_4176_);
v___y_4183_ = _res.v0;
v___y_4184_ = _res.v1;
}
if (v___y_4184_ == 0)
{
lean_dec(v___y_4183_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_snd_4181_, v___f_4182_, v___y_4168_, v___y_4169_, v___y_4170_, v___y_4171_, v___y_4172_, v___y_4173_, v___y_4174_, v___y_4175_, v___y_4176_);
}
else
{
lean_dec_ref(v___f_4182_);
lean_dec(v_snd_4181_);
struct lean_results_1 _res = {v___y_4183_, v___y_4184_};
return _res;
}
}
else
{
uint8_t v_tag_4187_; 
lean_dec_ref(v_cfg_4167_);
v_tag_4187_ = 1;
struct lean_results_1 _res = {v___y_4178_, v_tag_4187_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__1___boxed(lean_object* v_g_4188_, lean_object* v_cfg_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_, lean_object* v___y_4195_, lean_object* v___y_4196_, lean_object* v___y_4197_, lean_object* v___y_4198_, lean_object* v___y_4199_){
_start:
{
lean_object* v_res_4200_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_epr___lam__1(v_g_4188_, v_cfg_4189_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_, v___y_4194_, v___y_4195_, v___y_4196_, v___y_4197_, v___y_4198_);
v_res_4200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4200_, 0, _res.v0);
}
lean_dec(v___y_4198_);
lean_dec_ref(v___y_4197_);
lean_dec(v___y_4196_);
lean_dec_ref(v___y_4195_);
lean_dec(v___y_4194_);
lean_dec_ref(v___y_4193_);
lean_dec(v___y_4192_);
lean_dec_ref(v___y_4191_);
lean_dec(v___y_4190_);
return v_res_4200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_epr___lam__2(lean_object* v___x_4201_, lean_object* v___f_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_){
_start:
{
lean_object* v___y_4208_; uint8_t v___y_4209_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDefaultParams(v___x_4201_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_);
v___y_4208_ = _res.v0;
v___y_4209_ = _res.v1;
}
if (v___y_4209_ == 0)
{
lean_object* v___x_4210_; 
v___x_4210_ = lean_box(0);
return l_Lean_Meta_Grind_GrindM_run___redArg(v___f_4202_, v___y_4208_, v___x_4210_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_);
}
else
{
uint8_t v_tag_4213_; 
lean_dec_ref(v___f_4202_);
v_tag_4213_ = 1;
struct lean_results_1 _res = {v___y_4208_, v_tag_4213_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__2___boxed(lean_object* v___x_4214_, lean_object* v___f_4215_, lean_object* v___y_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_, lean_object* v___y_4219_, lean_object* v___y_4220_){
_start:
{
lean_object* v_res_4221_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_epr___lam__2(v___x_4214_, v___f_4215_, v___y_4216_, v___y_4217_, v___y_4218_, v___y_4219_);
v_res_4221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4221_, 0, _res.v0);
}
lean_dec(v___y_4219_);
lean_dec_ref(v___y_4218_);
lean_dec(v___y_4217_);
lean_dec_ref(v___y_4216_);
return v_res_4221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_epr(lean_object* v_g_4238_, lean_object* v_cfg_4239_, lean_object* v_a_4240_, lean_object* v_a_4241_, lean_object* v_a_4242_, lean_object* v_a_4243_){
_start:
{
lean_object* v___f_4245_; lean_object* v___x_4246_; lean_object* v___f_4247_; 
lean_inc(v_g_4238_);
v___f_4245_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_epr___lam__1___boxed), 12, 2);
lean_closure_set(v___f_4245_, 0, v_g_4238_);
lean_closure_set(v___f_4245_, 1, v_cfg_4239_);
v___x_4246_ = ((lean_object*)(l_Lean_Meta_Tactic_epr___closed__0));
v___f_4247_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_epr___lam__2___boxed), 7, 2);
lean_closure_set(v___f_4247_, 0, v___x_4246_);
lean_closure_set(v___f_4247_, 1, v___f_4245_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(v_g_4238_, v___f_4247_, v_a_4240_, v_a_4241_, v_a_4242_, v_a_4243_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___boxed(lean_object* v_g_4250_, lean_object* v_cfg_4251_, lean_object* v_a_4252_, lean_object* v_a_4253_, lean_object* v_a_4254_, lean_object* v_a_4255_, lean_object* v_a_4256_){
_start:
{
lean_object* v_res_4257_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_epr(v_g_4250_, v_cfg_4251_, v_a_4252_, v_a_4253_, v_a_4254_, v_a_4255_);
v_res_4257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4257_, 0, _res.v0);
}
lean_dec(v_a_4255_);
lean_dec_ref(v_a_4254_);
lean_dec(v_a_4253_);
lean_dec_ref(v_a_4252_);
return v_res_4257_;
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
