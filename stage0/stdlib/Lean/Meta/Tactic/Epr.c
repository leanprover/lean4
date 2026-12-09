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
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Expr_collectFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "forall_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 145, 235, 56, 9, 236, 160, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1_value;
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
static const lean_ctor_object l_Lean_Meta_Tactic_epr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*18 + 40, .m_other = 18, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(9) << 1) | 1)),((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(100000) << 1) | 1)),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(10000) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(16) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1048576) << 1) | 1)),((lean_object*)(((size_t)(10) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 1, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 1, 1, 0, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 1, 1, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 0, 0, 0, 0, 0)}};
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
if (lean_obj_tag(v___x_74_) == 0)
{
lean_object* v___x_75_; 
lean_dec_ref_known(v___x_74_, 1);
v___x_75_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
if (lean_obj_tag(v___x_75_) == 0)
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
if (lean_obj_tag(v___x_130_) == 0)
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
if (lean_obj_tag(v_x_172_) == 0)
{
uint8_t v___x_173_; 
v___x_173_ = 0;
return v___x_173_;
}
else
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
if (lean_obj_tag(v___x_214_) == 0)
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
if (lean_obj_tag(v_x_229_) == 0)
{
return v_x_229_;
}
else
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
if (lean_obj_tag(v_x_283_) == 0)
{
return v_x_282_;
}
else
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
lean_object* v_es_315_; lean_object* v___x_316_; lean_object* v_source_317_; lean_object* v_target_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
v_es_315_ = lean_array_fget(v_source_311_, v_i_310_);
v___x_316_ = lean_box(0);
v_source_317_ = lean_array_fset(v_source_311_, v_i_310_, v___x_316_);
v_target_318_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12___redArg(v_target_312_, v_es_315_);
v___x_319_ = lean_unsigned_to_nat(1u);
v___x_320_ = lean_nat_add(v_i_310_, v___x_319_);
lean_dec(v_i_310_);
v_i_310_ = v___x_320_;
v_source_311_ = v_source_317_;
v_target_312_ = v_target_318_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8___redArg(lean_object* v_data_322_){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v_nbuckets_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_323_ = lean_array_get_size(v_data_322_);
v___x_324_ = lean_unsigned_to_nat(2u);
v_nbuckets_325_ = lean_nat_mul(v___x_323_, v___x_324_);
v___x_326_ = lean_unsigned_to_nat(0u);
v___x_327_ = lean_box(0);
v___x_328_ = lean_mk_array(v_nbuckets_325_, v___x_327_);
v___x_329_ = lean_array_propagate_mark(v_data_322_, v___x_328_);
v___x_330_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10___redArg(v___x_326_, v_data_322_, v___x_329_);
return v___x_330_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(lean_object* v_m_331_, lean_object* v_a_332_, lean_object* v_b_333_){
_start:
{
lean_object* v_size_334_; lean_object* v_buckets_335_; lean_object* v___x_336_; uint64_t v___x_337_; uint64_t v___x_338_; uint64_t v___x_339_; uint64_t v_fold_340_; uint64_t v___x_341_; uint64_t v___x_342_; uint64_t v___x_343_; size_t v___x_344_; size_t v___x_345_; size_t v___x_346_; size_t v___x_347_; size_t v___x_348_; lean_object* v_bkt_349_; uint8_t v___x_350_; 
v_size_334_ = lean_ctor_get(v_m_331_, 0);
v_buckets_335_ = lean_ctor_get(v_m_331_, 1);
v___x_336_ = lean_array_get_size(v_buckets_335_);
v___x_337_ = l_Lean_instHashableFVarId_hash(v_a_332_);
v___x_338_ = 32ULL;
v___x_339_ = lean_uint64_shift_right(v___x_337_, v___x_338_);
v_fold_340_ = lean_uint64_xor(v___x_337_, v___x_339_);
v___x_341_ = 16ULL;
v___x_342_ = lean_uint64_shift_right(v_fold_340_, v___x_341_);
v___x_343_ = lean_uint64_xor(v_fold_340_, v___x_342_);
v___x_344_ = lean_uint64_to_usize(v___x_343_);
v___x_345_ = lean_usize_of_nat(v___x_336_);
v___x_346_ = ((size_t)1ULL);
v___x_347_ = lean_usize_sub(v___x_345_, v___x_346_);
v___x_348_ = lean_usize_land(v___x_344_, v___x_347_);
v_bkt_349_ = lean_array_uget_borrowed(v_buckets_335_, v___x_348_);
v___x_350_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_332_, v_bkt_349_);
if (v___x_350_ == 0)
{
lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_371_; 
lean_inc_ref(v_buckets_335_);
lean_inc(v_size_334_);
v_isSharedCheck_371_ = !lean_is_exclusive(v_m_331_);
if (v_isSharedCheck_371_ == 0)
{
lean_object* v_unused_372_; lean_object* v_unused_373_; 
v_unused_372_ = lean_ctor_get(v_m_331_, 1);
lean_dec(v_unused_372_);
v_unused_373_ = lean_ctor_get(v_m_331_, 0);
lean_dec(v_unused_373_);
v___x_352_ = v_m_331_;
v_isShared_353_ = v_isSharedCheck_371_;
goto v_resetjp_351_;
}
else
{
lean_dec(v_m_331_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_371_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v___x_354_; lean_object* v_size_x27_355_; lean_object* v___x_356_; lean_object* v_buckets_x27_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; uint8_t v___x_363_; 
v___x_354_ = lean_unsigned_to_nat(1u);
v_size_x27_355_ = lean_nat_add(v_size_334_, v___x_354_);
lean_dec(v_size_334_);
lean_inc(v_bkt_349_);
v___x_356_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_356_, 0, v_a_332_);
lean_ctor_set(v___x_356_, 1, v_b_333_);
lean_ctor_set(v___x_356_, 2, v_bkt_349_);
v_buckets_x27_357_ = lean_array_uset(v_buckets_335_, v___x_348_, v___x_356_);
v___x_358_ = lean_unsigned_to_nat(4u);
v___x_359_ = lean_nat_mul(v_size_x27_355_, v___x_358_);
v___x_360_ = lean_unsigned_to_nat(3u);
v___x_361_ = lean_nat_div(v___x_359_, v___x_360_);
lean_dec(v___x_359_);
v___x_362_ = lean_array_get_size(v_buckets_x27_357_);
v___x_363_ = lean_nat_dec_le(v___x_361_, v___x_362_);
lean_dec(v___x_361_);
if (v___x_363_ == 0)
{
lean_object* v_val_364_; lean_object* v___x_366_; 
v_val_364_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8___redArg(v_buckets_x27_357_);
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 1, v_val_364_);
lean_ctor_set(v___x_352_, 0, v_size_x27_355_);
v___x_366_ = v___x_352_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_size_x27_355_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_val_364_);
v___x_366_ = v_reuseFailAlloc_367_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
return v___x_366_;
}
}
else
{
lean_object* v___x_369_; 
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 1, v_buckets_x27_357_);
lean_ctor_set(v___x_352_, 0, v_size_x27_355_);
v___x_369_ = v___x_352_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v_size_x27_355_);
lean_ctor_set(v_reuseFailAlloc_370_, 1, v_buckets_x27_357_);
v___x_369_ = v_reuseFailAlloc_370_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
return v___x_369_;
}
}
}
}
else
{
lean_dec(v_b_333_);
lean_dec(v_a_332_);
return v_m_331_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16(lean_object* v_as_381_, size_t v_sz_382_, size_t v_i_383_, lean_object* v_b_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
uint8_t v___x_392_; 
v___x_392_ = lean_usize_dec_lt(v_i_383_, v_sz_382_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; 
v___x_393_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_393_, 0, v_b_384_);
return v___x_393_;
}
else
{
lean_object* v_snd_394_; lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_564_; 
v_snd_394_ = lean_ctor_get(v_b_384_, 1);
v_isSharedCheck_564_ = !lean_is_exclusive(v_b_384_);
if (v_isSharedCheck_564_ == 0)
{
lean_object* v_unused_565_; 
v_unused_565_ = lean_ctor_get(v_b_384_, 0);
lean_dec(v_unused_565_);
v___x_396_ = v_b_384_;
v_isShared_397_ = v_isSharedCheck_564_;
goto v_resetjp_395_;
}
else
{
lean_inc(v_snd_394_);
lean_dec(v_b_384_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_564_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
lean_object* v___x_398_; lean_object* v_a_400_; lean_object* v_a_407_; 
v___x_398_ = lean_box(0);
v_a_407_ = lean_array_uget_borrowed(v_as_381_, v_i_383_);
if (lean_obj_tag(v_a_407_) == 0)
{
v_a_400_ = v_snd_394_;
goto v___jp_399_;
}
else
{
lean_object* v_val_408_; uint8_t v___x_409_; 
v_val_408_ = lean_ctor_get(v_a_407_, 0);
v___x_409_ = l_Lean_LocalDecl_isImplementationDetail(v_val_408_);
if (v___x_409_ == 0)
{
uint8_t v___x_410_; 
v___x_410_ = l_Lean_LocalDecl_isLet(v_val_408_, v___x_409_);
if (v___x_410_ == 0)
{
lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_411_ = l_Lean_LocalDecl_type(v_val_408_);
v___x_412_ = l_Lean_Meta_Sym_instantiateMVarsS(v___x_411_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_412_) == 0)
{
lean_object* v_a_413_; lean_object* v___y_415_; lean_object* v___y_416_; lean_object* v___y_417_; lean_object* v___y_418_; lean_object* v___y_419_; lean_object* v___y_420_; 
v_a_413_ = lean_ctor_get(v___x_412_, 0);
lean_inc(v_a_413_);
lean_dec_ref_known(v___x_412_, 1);
if (lean_obj_tag(v_a_413_) == 3)
{
lean_object* v_u_508_; 
v_u_508_ = lean_ctor_get(v_a_413_, 0);
if (lean_obj_tag(v_u_508_) == 1)
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; 
lean_inc_ref(v_u_508_);
lean_dec_ref_known(v_a_413_, 1);
v___x_509_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_510_ = lean_box(0);
v___x_511_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_511_, 0, v_u_508_);
lean_ctor_set(v___x_511_, 1, v___x_510_);
v___x_512_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_509_, v___x_511_, v___y_386_);
if (lean_obj_tag(v___x_512_) == 0)
{
lean_object* v_a_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
v_a_513_ = lean_ctor_get(v___x_512_, 0);
lean_inc(v_a_513_);
lean_dec_ref_known(v___x_512_, 1);
lean_inc(v_val_408_);
v___x_514_ = l_Lean_LocalDecl_toExpr(v_val_408_);
v___x_515_ = l_Lean_Meta_Sym_shareCommonInc(v___x_514_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_515_) == 0)
{
lean_object* v_a_516_; lean_object* v___x_517_; 
v_a_516_ = lean_ctor_get(v___x_515_, 0);
lean_inc(v_a_516_);
lean_dec_ref_known(v___x_515_, 1);
v___x_517_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_513_, v_a_516_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_517_) == 0)
{
lean_object* v_a_518_; lean_object* v___x_519_; 
v_a_518_ = lean_ctor_get(v___x_517_, 0);
lean_inc(v_a_518_);
lean_dec_ref_known(v___x_517_, 1);
v___x_519_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_518_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_519_) == 0)
{
lean_object* v_a_520_; 
v_a_520_ = lean_ctor_get(v___x_519_, 0);
lean_inc(v_a_520_);
lean_dec_ref_known(v___x_519_, 1);
if (lean_obj_tag(v_a_520_) == 0)
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_521_ = l_Lean_LocalDecl_fvarId(v_val_408_);
v___x_522_ = lean_box(0);
v___x_523_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_394_, v___x_521_, v___x_522_);
v_a_400_ = v___x_523_;
goto v___jp_399_;
}
else
{
lean_dec_ref_known(v_a_520_, 1);
v_a_400_ = v_snd_394_;
goto v___jp_399_;
}
}
else
{
lean_object* v_a_524_; lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_531_; 
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_524_ = lean_ctor_get(v___x_519_, 0);
v_isSharedCheck_531_ = !lean_is_exclusive(v___x_519_);
if (v_isSharedCheck_531_ == 0)
{
v___x_526_ = v___x_519_;
v_isShared_527_ = v_isSharedCheck_531_;
goto v_resetjp_525_;
}
else
{
lean_inc(v_a_524_);
lean_dec(v___x_519_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_531_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
lean_object* v___x_529_; 
if (v_isShared_527_ == 0)
{
v___x_529_ = v___x_526_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_a_524_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
}
else
{
lean_object* v_a_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_539_; 
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_532_ = lean_ctor_get(v___x_517_, 0);
v_isSharedCheck_539_ = !lean_is_exclusive(v___x_517_);
if (v_isSharedCheck_539_ == 0)
{
v___x_534_ = v___x_517_;
v_isShared_535_ = v_isSharedCheck_539_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_a_532_);
lean_dec(v___x_517_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_539_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_537_; 
if (v_isShared_535_ == 0)
{
v___x_537_ = v___x_534_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_a_532_);
v___x_537_ = v_reuseFailAlloc_538_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
return v___x_537_;
}
}
}
}
else
{
lean_object* v_a_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_547_; 
lean_dec(v_a_513_);
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_540_ = lean_ctor_get(v___x_515_, 0);
v_isSharedCheck_547_ = !lean_is_exclusive(v___x_515_);
if (v_isSharedCheck_547_ == 0)
{
v___x_542_ = v___x_515_;
v_isShared_543_ = v_isSharedCheck_547_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_a_540_);
lean_dec(v___x_515_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_547_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v___x_545_; 
if (v_isShared_543_ == 0)
{
v___x_545_ = v___x_542_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v_a_540_);
v___x_545_ = v_reuseFailAlloc_546_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
return v___x_545_;
}
}
}
}
else
{
lean_object* v_a_548_; lean_object* v___x_550_; uint8_t v_isShared_551_; uint8_t v_isSharedCheck_555_; 
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_548_ = lean_ctor_get(v___x_512_, 0);
v_isSharedCheck_555_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_555_ == 0)
{
v___x_550_ = v___x_512_;
v_isShared_551_ = v_isSharedCheck_555_;
goto v_resetjp_549_;
}
else
{
lean_inc(v_a_548_);
lean_dec(v___x_512_);
v___x_550_ = lean_box(0);
v_isShared_551_ = v_isSharedCheck_555_;
goto v_resetjp_549_;
}
v_resetjp_549_:
{
lean_object* v___x_553_; 
if (v_isShared_551_ == 0)
{
v___x_553_ = v___x_550_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v_a_548_);
v___x_553_ = v_reuseFailAlloc_554_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
return v___x_553_;
}
}
}
}
else
{
v___y_415_ = v___y_385_;
v___y_416_ = v___y_386_;
v___y_417_ = v___y_387_;
v___y_418_ = v___y_388_;
v___y_419_ = v___y_389_;
v___y_420_ = v___y_390_;
goto v___jp_414_;
}
}
else
{
v___y_415_ = v___y_385_;
v___y_416_ = v___y_386_;
v___y_417_ = v___y_387_;
v___y_418_ = v___y_388_;
v___y_419_ = v___y_389_;
v___y_420_ = v___y_390_;
goto v___jp_414_;
}
v___jp_414_:
{
if (lean_obj_tag(v_a_413_) == 1)
{
lean_object* v_fvarId_421_; uint8_t v___x_422_; 
v_fvarId_421_ = lean_ctor_get(v_a_413_, 0);
lean_inc(v_fvarId_421_);
lean_dec_ref_known(v_a_413_, 1);
v___x_422_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_394_, v_fvarId_421_);
if (v___x_422_ == 0)
{
lean_dec(v_fvarId_421_);
v_a_400_ = v_snd_394_;
goto v___jp_399_;
}
else
{
lean_object* v___x_423_; 
lean_inc(v_fvarId_421_);
v___x_423_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_421_, v___y_416_);
if (lean_obj_tag(v___x_423_) == 0)
{
lean_object* v_a_424_; lean_object* v___x_425_; 
v_a_424_ = lean_ctor_get(v___x_423_, 0);
lean_inc_n(v_a_424_, 2);
lean_dec_ref_known(v___x_423_, 1);
v___x_425_ = l_Lean_Meta_Sym_getLevel___redArg(v_a_424_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_);
if (lean_obj_tag(v___x_425_) == 0)
{
lean_object* v_a_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v_a_426_ = lean_ctor_get(v___x_425_, 0);
lean_inc(v_a_426_);
lean_dec_ref_known(v___x_425_, 1);
v___x_427_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_428_ = lean_box(0);
v___x_429_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_429_, 0, v_a_426_);
lean_ctor_set(v___x_429_, 1, v___x_428_);
lean_inc_ref(v___x_429_);
v___x_430_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_427_, v___x_429_, v___y_416_);
if (lean_obj_tag(v___x_430_) == 0)
{
lean_object* v_a_431_; lean_object* v___x_432_; 
v_a_431_ = lean_ctor_get(v___x_430_, 0);
lean_inc(v_a_431_);
lean_dec_ref_known(v___x_430_, 1);
lean_inc(v_a_424_);
v___x_432_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_431_, v_a_424_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_);
if (lean_obj_tag(v___x_432_) == 0)
{
lean_object* v_a_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v_a_433_ = lean_ctor_get(v___x_432_, 0);
lean_inc(v_a_433_);
lean_dec_ref_known(v___x_432_, 1);
v___x_434_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
v___x_435_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_434_, v___x_429_, v___y_416_);
if (lean_obj_tag(v___x_435_) == 0)
{
lean_object* v_a_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v_a_436_ = lean_ctor_get(v___x_435_, 0);
lean_inc(v_a_436_);
lean_dec_ref_known(v___x_435_, 1);
lean_inc(v_val_408_);
v___x_437_ = l_Lean_LocalDecl_toExpr(v_val_408_);
v___x_438_ = l_Lean_Meta_Sym_shareCommonInc(v___x_437_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_);
if (lean_obj_tag(v___x_438_) == 0)
{
lean_object* v_a_439_; lean_object* v___x_440_; 
v_a_439_ = lean_ctor_get(v___x_438_, 0);
lean_inc(v_a_439_);
lean_dec_ref_known(v___x_438_, 1);
v___x_440_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v_a_436_, v_a_424_, v_a_439_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_);
if (lean_obj_tag(v___x_440_) == 0)
{
lean_object* v_a_441_; lean_object* v___x_442_; 
v_a_441_ = lean_ctor_get(v___x_440_, 0);
lean_inc(v_a_441_);
lean_dec_ref_known(v___x_440_, 1);
v___x_442_ = l_Lean_Meta_Sym_registerInstance___redArg(v_a_433_, v_a_441_, v___y_416_);
if (lean_obj_tag(v___x_442_) == 0)
{
lean_object* v___x_443_; 
lean_dec_ref_known(v___x_442_, 1);
v___x_443_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_394_, v_fvarId_421_);
lean_dec(v_fvarId_421_);
v_a_400_ = v___x_443_;
goto v___jp_399_;
}
else
{
lean_object* v_a_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_451_; 
lean_dec(v_fvarId_421_);
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_444_ = lean_ctor_get(v___x_442_, 0);
v_isSharedCheck_451_ = !lean_is_exclusive(v___x_442_);
if (v_isSharedCheck_451_ == 0)
{
v___x_446_ = v___x_442_;
v_isShared_447_ = v_isSharedCheck_451_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_a_444_);
lean_dec(v___x_442_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_451_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v___x_449_; 
if (v_isShared_447_ == 0)
{
v___x_449_ = v___x_446_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_450_; 
v_reuseFailAlloc_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_450_, 0, v_a_444_);
v___x_449_ = v_reuseFailAlloc_450_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
return v___x_449_;
}
}
}
}
else
{
lean_object* v_a_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_459_; 
lean_dec(v_a_433_);
lean_dec(v_fvarId_421_);
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_452_ = lean_ctor_get(v___x_440_, 0);
v_isSharedCheck_459_ = !lean_is_exclusive(v___x_440_);
if (v_isSharedCheck_459_ == 0)
{
v___x_454_ = v___x_440_;
v_isShared_455_ = v_isSharedCheck_459_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_a_452_);
lean_dec(v___x_440_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_459_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v___x_457_; 
if (v_isShared_455_ == 0)
{
v___x_457_ = v___x_454_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v_a_452_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
return v___x_457_;
}
}
}
}
else
{
lean_object* v_a_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_467_; 
lean_dec(v_a_436_);
lean_dec(v_a_433_);
lean_dec(v_a_424_);
lean_dec(v_fvarId_421_);
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_460_ = lean_ctor_get(v___x_438_, 0);
v_isSharedCheck_467_ = !lean_is_exclusive(v___x_438_);
if (v_isSharedCheck_467_ == 0)
{
v___x_462_ = v___x_438_;
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_a_460_);
lean_dec(v___x_438_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_465_; 
if (v_isShared_463_ == 0)
{
v___x_465_ = v___x_462_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_a_460_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
}
else
{
lean_object* v_a_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_475_; 
lean_dec(v_a_433_);
lean_dec(v_a_424_);
lean_dec(v_fvarId_421_);
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_468_ = lean_ctor_get(v___x_435_, 0);
v_isSharedCheck_475_ = !lean_is_exclusive(v___x_435_);
if (v_isSharedCheck_475_ == 0)
{
v___x_470_ = v___x_435_;
v_isShared_471_ = v_isSharedCheck_475_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_a_468_);
lean_dec(v___x_435_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_475_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
lean_object* v___x_473_; 
if (v_isShared_471_ == 0)
{
v___x_473_ = v___x_470_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v_a_468_);
v___x_473_ = v_reuseFailAlloc_474_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
return v___x_473_;
}
}
}
}
else
{
lean_object* v_a_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_483_; 
lean_dec_ref_known(v___x_429_, 2);
lean_dec(v_a_424_);
lean_dec(v_fvarId_421_);
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_476_ = lean_ctor_get(v___x_432_, 0);
v_isSharedCheck_483_ = !lean_is_exclusive(v___x_432_);
if (v_isSharedCheck_483_ == 0)
{
v___x_478_ = v___x_432_;
v_isShared_479_ = v_isSharedCheck_483_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_a_476_);
lean_dec(v___x_432_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_483_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v___x_481_; 
if (v_isShared_479_ == 0)
{
v___x_481_ = v___x_478_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_482_; 
v_reuseFailAlloc_482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_482_, 0, v_a_476_);
v___x_481_ = v_reuseFailAlloc_482_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
return v___x_481_;
}
}
}
}
else
{
lean_object* v_a_484_; lean_object* v___x_486_; uint8_t v_isShared_487_; uint8_t v_isSharedCheck_491_; 
lean_dec_ref_known(v___x_429_, 2);
lean_dec(v_a_424_);
lean_dec(v_fvarId_421_);
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_484_ = lean_ctor_get(v___x_430_, 0);
v_isSharedCheck_491_ = !lean_is_exclusive(v___x_430_);
if (v_isSharedCheck_491_ == 0)
{
v___x_486_ = v___x_430_;
v_isShared_487_ = v_isSharedCheck_491_;
goto v_resetjp_485_;
}
else
{
lean_inc(v_a_484_);
lean_dec(v___x_430_);
v___x_486_ = lean_box(0);
v_isShared_487_ = v_isSharedCheck_491_;
goto v_resetjp_485_;
}
v_resetjp_485_:
{
lean_object* v___x_489_; 
if (v_isShared_487_ == 0)
{
v___x_489_ = v___x_486_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v_a_484_);
v___x_489_ = v_reuseFailAlloc_490_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
return v___x_489_;
}
}
}
}
else
{
lean_object* v_a_492_; lean_object* v___x_494_; uint8_t v_isShared_495_; uint8_t v_isSharedCheck_499_; 
lean_dec(v_a_424_);
lean_dec(v_fvarId_421_);
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_492_ = lean_ctor_get(v___x_425_, 0);
v_isSharedCheck_499_ = !lean_is_exclusive(v___x_425_);
if (v_isSharedCheck_499_ == 0)
{
v___x_494_ = v___x_425_;
v_isShared_495_ = v_isSharedCheck_499_;
goto v_resetjp_493_;
}
else
{
lean_inc(v_a_492_);
lean_dec(v___x_425_);
v___x_494_ = lean_box(0);
v_isShared_495_ = v_isSharedCheck_499_;
goto v_resetjp_493_;
}
v_resetjp_493_:
{
lean_object* v___x_497_; 
if (v_isShared_495_ == 0)
{
v___x_497_ = v___x_494_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v_a_492_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
return v___x_497_;
}
}
}
}
else
{
lean_object* v_a_500_; lean_object* v___x_502_; uint8_t v_isShared_503_; uint8_t v_isSharedCheck_507_; 
lean_dec(v_fvarId_421_);
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_500_ = lean_ctor_get(v___x_423_, 0);
v_isSharedCheck_507_ = !lean_is_exclusive(v___x_423_);
if (v_isSharedCheck_507_ == 0)
{
v___x_502_ = v___x_423_;
v_isShared_503_ = v_isSharedCheck_507_;
goto v_resetjp_501_;
}
else
{
lean_inc(v_a_500_);
lean_dec(v___x_423_);
v___x_502_ = lean_box(0);
v_isShared_503_ = v_isSharedCheck_507_;
goto v_resetjp_501_;
}
v_resetjp_501_:
{
lean_object* v___x_505_; 
if (v_isShared_503_ == 0)
{
v___x_505_ = v___x_502_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_a_500_);
v___x_505_ = v_reuseFailAlloc_506_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
return v___x_505_;
}
}
}
}
}
else
{
lean_dec(v_a_413_);
v_a_400_ = v_snd_394_;
goto v___jp_399_;
}
}
}
else
{
lean_object* v_a_556_; lean_object* v___x_558_; uint8_t v_isShared_559_; uint8_t v_isSharedCheck_563_; 
lean_del_object(v___x_396_);
lean_dec(v_snd_394_);
v_a_556_ = lean_ctor_get(v___x_412_, 0);
v_isSharedCheck_563_ = !lean_is_exclusive(v___x_412_);
if (v_isSharedCheck_563_ == 0)
{
v___x_558_ = v___x_412_;
v_isShared_559_ = v_isSharedCheck_563_;
goto v_resetjp_557_;
}
else
{
lean_inc(v_a_556_);
lean_dec(v___x_412_);
v___x_558_ = lean_box(0);
v_isShared_559_ = v_isSharedCheck_563_;
goto v_resetjp_557_;
}
v_resetjp_557_:
{
lean_object* v___x_561_; 
if (v_isShared_559_ == 0)
{
v___x_561_ = v___x_558_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v_a_556_);
v___x_561_ = v_reuseFailAlloc_562_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
return v___x_561_;
}
}
}
}
else
{
v_a_400_ = v_snd_394_;
goto v___jp_399_;
}
}
else
{
v_a_400_ = v_snd_394_;
goto v___jp_399_;
}
}
v___jp_399_:
{
lean_object* v___x_402_; 
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 1, v_a_400_);
lean_ctor_set(v___x_396_, 0, v___x_398_);
v___x_402_ = v___x_396_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v___x_398_);
lean_ctor_set(v_reuseFailAlloc_406_, 1, v_a_400_);
v___x_402_ = v_reuseFailAlloc_406_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
size_t v___x_403_; size_t v___x_404_; 
v___x_403_ = ((size_t)1ULL);
v___x_404_ = lean_usize_add(v_i_383_, v___x_403_);
v_i_383_ = v___x_404_;
v_b_384_ = v___x_402_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___boxed(lean_object* v_as_566_, lean_object* v_sz_567_, lean_object* v_i_568_, lean_object* v_b_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
size_t v_sz_boxed_577_; size_t v_i_boxed_578_; lean_object* v_res_579_; 
v_sz_boxed_577_ = lean_unbox_usize(v_sz_567_);
lean_dec(v_sz_567_);
v_i_boxed_578_ = lean_unbox_usize(v_i_568_);
lean_dec(v_i_568_);
v_res_579_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16(v_as_566_, v_sz_boxed_577_, v_i_boxed_578_, v_b_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_);
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec(v___y_571_);
lean_dec_ref(v___y_570_);
lean_dec_ref(v_as_566_);
return v_res_579_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11(lean_object* v_as_580_, size_t v_sz_581_, size_t v_i_582_, lean_object* v_b_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
uint8_t v___x_591_; 
v___x_591_ = lean_usize_dec_lt(v_i_582_, v_sz_581_);
if (v___x_591_ == 0)
{
lean_object* v___x_592_; 
v___x_592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_592_, 0, v_b_583_);
return v___x_592_;
}
else
{
lean_object* v_snd_593_; lean_object* v___x_595_; uint8_t v_isShared_596_; uint8_t v_isSharedCheck_763_; 
v_snd_593_ = lean_ctor_get(v_b_583_, 1);
v_isSharedCheck_763_ = !lean_is_exclusive(v_b_583_);
if (v_isSharedCheck_763_ == 0)
{
lean_object* v_unused_764_; 
v_unused_764_ = lean_ctor_get(v_b_583_, 0);
lean_dec(v_unused_764_);
v___x_595_ = v_b_583_;
v_isShared_596_ = v_isSharedCheck_763_;
goto v_resetjp_594_;
}
else
{
lean_inc(v_snd_593_);
lean_dec(v_b_583_);
v___x_595_ = lean_box(0);
v_isShared_596_ = v_isSharedCheck_763_;
goto v_resetjp_594_;
}
v_resetjp_594_:
{
lean_object* v___x_597_; lean_object* v_a_599_; lean_object* v_a_606_; 
v___x_597_ = lean_box(0);
v_a_606_ = lean_array_uget_borrowed(v_as_580_, v_i_582_);
if (lean_obj_tag(v_a_606_) == 0)
{
v_a_599_ = v_snd_593_;
goto v___jp_598_;
}
else
{
lean_object* v_val_607_; uint8_t v___x_608_; 
v_val_607_ = lean_ctor_get(v_a_606_, 0);
v___x_608_ = l_Lean_LocalDecl_isImplementationDetail(v_val_607_);
if (v___x_608_ == 0)
{
uint8_t v___x_609_; 
v___x_609_ = l_Lean_LocalDecl_isLet(v_val_607_, v___x_608_);
if (v___x_609_ == 0)
{
lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_610_ = l_Lean_LocalDecl_type(v_val_607_);
v___x_611_ = l_Lean_Meta_Sym_instantiateMVarsS(v___x_610_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
if (lean_obj_tag(v___x_611_) == 0)
{
lean_object* v_a_612_; lean_object* v___y_614_; lean_object* v___y_615_; lean_object* v___y_616_; lean_object* v___y_617_; lean_object* v___y_618_; lean_object* v___y_619_; 
v_a_612_ = lean_ctor_get(v___x_611_, 0);
lean_inc(v_a_612_);
lean_dec_ref_known(v___x_611_, 1);
if (lean_obj_tag(v_a_612_) == 3)
{
lean_object* v_u_707_; 
v_u_707_ = lean_ctor_get(v_a_612_, 0);
if (lean_obj_tag(v_u_707_) == 1)
{
lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
lean_inc_ref(v_u_707_);
lean_dec_ref_known(v_a_612_, 1);
v___x_708_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_709_ = lean_box(0);
v___x_710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_710_, 0, v_u_707_);
lean_ctor_set(v___x_710_, 1, v___x_709_);
v___x_711_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_708_, v___x_710_, v___y_585_);
if (lean_obj_tag(v___x_711_) == 0)
{
lean_object* v_a_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v_a_712_ = lean_ctor_get(v___x_711_, 0);
lean_inc(v_a_712_);
lean_dec_ref_known(v___x_711_, 1);
lean_inc(v_val_607_);
v___x_713_ = l_Lean_LocalDecl_toExpr(v_val_607_);
v___x_714_ = l_Lean_Meta_Sym_shareCommonInc(v___x_713_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
if (lean_obj_tag(v___x_714_) == 0)
{
lean_object* v_a_715_; lean_object* v___x_716_; 
v_a_715_ = lean_ctor_get(v___x_714_, 0);
lean_inc(v_a_715_);
lean_dec_ref_known(v___x_714_, 1);
v___x_716_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_712_, v_a_715_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
if (lean_obj_tag(v___x_716_) == 0)
{
lean_object* v_a_717_; lean_object* v___x_718_; 
v_a_717_ = lean_ctor_get(v___x_716_, 0);
lean_inc(v_a_717_);
lean_dec_ref_known(v___x_716_, 1);
v___x_718_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_717_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
if (lean_obj_tag(v___x_718_) == 0)
{
lean_object* v_a_719_; 
v_a_719_ = lean_ctor_get(v___x_718_, 0);
lean_inc(v_a_719_);
lean_dec_ref_known(v___x_718_, 1);
if (lean_obj_tag(v_a_719_) == 0)
{
lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_720_ = l_Lean_LocalDecl_fvarId(v_val_607_);
v___x_721_ = lean_box(0);
v___x_722_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_593_, v___x_720_, v___x_721_);
v_a_599_ = v___x_722_;
goto v___jp_598_;
}
else
{
lean_dec_ref_known(v_a_719_, 1);
v_a_599_ = v_snd_593_;
goto v___jp_598_;
}
}
else
{
lean_object* v_a_723_; lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_730_; 
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_723_ = lean_ctor_get(v___x_718_, 0);
v_isSharedCheck_730_ = !lean_is_exclusive(v___x_718_);
if (v_isSharedCheck_730_ == 0)
{
v___x_725_ = v___x_718_;
v_isShared_726_ = v_isSharedCheck_730_;
goto v_resetjp_724_;
}
else
{
lean_inc(v_a_723_);
lean_dec(v___x_718_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_730_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
lean_object* v___x_728_; 
if (v_isShared_726_ == 0)
{
v___x_728_ = v___x_725_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v_a_723_);
v___x_728_ = v_reuseFailAlloc_729_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
return v___x_728_;
}
}
}
}
else
{
lean_object* v_a_731_; lean_object* v___x_733_; uint8_t v_isShared_734_; uint8_t v_isSharedCheck_738_; 
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_731_ = lean_ctor_get(v___x_716_, 0);
v_isSharedCheck_738_ = !lean_is_exclusive(v___x_716_);
if (v_isSharedCheck_738_ == 0)
{
v___x_733_ = v___x_716_;
v_isShared_734_ = v_isSharedCheck_738_;
goto v_resetjp_732_;
}
else
{
lean_inc(v_a_731_);
lean_dec(v___x_716_);
v___x_733_ = lean_box(0);
v_isShared_734_ = v_isSharedCheck_738_;
goto v_resetjp_732_;
}
v_resetjp_732_:
{
lean_object* v___x_736_; 
if (v_isShared_734_ == 0)
{
v___x_736_ = v___x_733_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v_a_731_);
v___x_736_ = v_reuseFailAlloc_737_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
return v___x_736_;
}
}
}
}
else
{
lean_object* v_a_739_; lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_746_; 
lean_dec(v_a_712_);
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_739_ = lean_ctor_get(v___x_714_, 0);
v_isSharedCheck_746_ = !lean_is_exclusive(v___x_714_);
if (v_isSharedCheck_746_ == 0)
{
v___x_741_ = v___x_714_;
v_isShared_742_ = v_isSharedCheck_746_;
goto v_resetjp_740_;
}
else
{
lean_inc(v_a_739_);
lean_dec(v___x_714_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_746_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
lean_object* v___x_744_; 
if (v_isShared_742_ == 0)
{
v___x_744_ = v___x_741_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v_a_739_);
v___x_744_ = v_reuseFailAlloc_745_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
return v___x_744_;
}
}
}
}
else
{
lean_object* v_a_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_754_; 
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_747_ = lean_ctor_get(v___x_711_, 0);
v_isSharedCheck_754_ = !lean_is_exclusive(v___x_711_);
if (v_isSharedCheck_754_ == 0)
{
v___x_749_ = v___x_711_;
v_isShared_750_ = v_isSharedCheck_754_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_a_747_);
lean_dec(v___x_711_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_754_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v___x_752_; 
if (v_isShared_750_ == 0)
{
v___x_752_ = v___x_749_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v_a_747_);
v___x_752_ = v_reuseFailAlloc_753_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
return v___x_752_;
}
}
}
}
else
{
v___y_614_ = v___y_584_;
v___y_615_ = v___y_585_;
v___y_616_ = v___y_586_;
v___y_617_ = v___y_587_;
v___y_618_ = v___y_588_;
v___y_619_ = v___y_589_;
goto v___jp_613_;
}
}
else
{
v___y_614_ = v___y_584_;
v___y_615_ = v___y_585_;
v___y_616_ = v___y_586_;
v___y_617_ = v___y_587_;
v___y_618_ = v___y_588_;
v___y_619_ = v___y_589_;
goto v___jp_613_;
}
v___jp_613_:
{
if (lean_obj_tag(v_a_612_) == 1)
{
lean_object* v_fvarId_620_; uint8_t v___x_621_; 
v_fvarId_620_ = lean_ctor_get(v_a_612_, 0);
lean_inc(v_fvarId_620_);
lean_dec_ref_known(v_a_612_, 1);
v___x_621_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_593_, v_fvarId_620_);
if (v___x_621_ == 0)
{
lean_dec(v_fvarId_620_);
v_a_599_ = v_snd_593_;
goto v___jp_598_;
}
else
{
lean_object* v___x_622_; 
lean_inc(v_fvarId_620_);
v___x_622_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_620_, v___y_615_);
if (lean_obj_tag(v___x_622_) == 0)
{
lean_object* v_a_623_; lean_object* v___x_624_; 
v_a_623_ = lean_ctor_get(v___x_622_, 0);
lean_inc_n(v_a_623_, 2);
lean_dec_ref_known(v___x_622_, 1);
v___x_624_ = l_Lean_Meta_Sym_getLevel___redArg(v_a_623_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_);
if (lean_obj_tag(v___x_624_) == 0)
{
lean_object* v_a_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; 
v_a_625_ = lean_ctor_get(v___x_624_, 0);
lean_inc(v_a_625_);
lean_dec_ref_known(v___x_624_, 1);
v___x_626_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_627_ = lean_box(0);
v___x_628_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_628_, 0, v_a_625_);
lean_ctor_set(v___x_628_, 1, v___x_627_);
lean_inc_ref(v___x_628_);
v___x_629_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_626_, v___x_628_, v___y_615_);
if (lean_obj_tag(v___x_629_) == 0)
{
lean_object* v_a_630_; lean_object* v___x_631_; 
v_a_630_ = lean_ctor_get(v___x_629_, 0);
lean_inc(v_a_630_);
lean_dec_ref_known(v___x_629_, 1);
lean_inc(v_a_623_);
v___x_631_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_630_, v_a_623_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_);
if (lean_obj_tag(v___x_631_) == 0)
{
lean_object* v_a_632_; lean_object* v___x_633_; lean_object* v___x_634_; 
v_a_632_ = lean_ctor_get(v___x_631_, 0);
lean_inc(v_a_632_);
lean_dec_ref_known(v___x_631_, 1);
v___x_633_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
v___x_634_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_633_, v___x_628_, v___y_615_);
if (lean_obj_tag(v___x_634_) == 0)
{
lean_object* v_a_635_; lean_object* v___x_636_; lean_object* v___x_637_; 
v_a_635_ = lean_ctor_get(v___x_634_, 0);
lean_inc(v_a_635_);
lean_dec_ref_known(v___x_634_, 1);
lean_inc(v_val_607_);
v___x_636_ = l_Lean_LocalDecl_toExpr(v_val_607_);
v___x_637_ = l_Lean_Meta_Sym_shareCommonInc(v___x_636_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_);
if (lean_obj_tag(v___x_637_) == 0)
{
lean_object* v_a_638_; lean_object* v___x_639_; 
v_a_638_ = lean_ctor_get(v___x_637_, 0);
lean_inc(v_a_638_);
lean_dec_ref_known(v___x_637_, 1);
v___x_639_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v_a_635_, v_a_623_, v_a_638_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_);
if (lean_obj_tag(v___x_639_) == 0)
{
lean_object* v_a_640_; lean_object* v___x_641_; 
v_a_640_ = lean_ctor_get(v___x_639_, 0);
lean_inc(v_a_640_);
lean_dec_ref_known(v___x_639_, 1);
v___x_641_ = l_Lean_Meta_Sym_registerInstance___redArg(v_a_632_, v_a_640_, v___y_615_);
if (lean_obj_tag(v___x_641_) == 0)
{
lean_object* v___x_642_; 
lean_dec_ref_known(v___x_641_, 1);
v___x_642_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_593_, v_fvarId_620_);
lean_dec(v_fvarId_620_);
v_a_599_ = v___x_642_;
goto v___jp_598_;
}
else
{
lean_object* v_a_643_; lean_object* v___x_645_; uint8_t v_isShared_646_; uint8_t v_isSharedCheck_650_; 
lean_dec(v_fvarId_620_);
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_643_ = lean_ctor_get(v___x_641_, 0);
v_isSharedCheck_650_ = !lean_is_exclusive(v___x_641_);
if (v_isSharedCheck_650_ == 0)
{
v___x_645_ = v___x_641_;
v_isShared_646_ = v_isSharedCheck_650_;
goto v_resetjp_644_;
}
else
{
lean_inc(v_a_643_);
lean_dec(v___x_641_);
v___x_645_ = lean_box(0);
v_isShared_646_ = v_isSharedCheck_650_;
goto v_resetjp_644_;
}
v_resetjp_644_:
{
lean_object* v___x_648_; 
if (v_isShared_646_ == 0)
{
v___x_648_ = v___x_645_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_a_643_);
v___x_648_ = v_reuseFailAlloc_649_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
return v___x_648_;
}
}
}
}
else
{
lean_object* v_a_651_; lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_658_; 
lean_dec(v_a_632_);
lean_dec(v_fvarId_620_);
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_651_ = lean_ctor_get(v___x_639_, 0);
v_isSharedCheck_658_ = !lean_is_exclusive(v___x_639_);
if (v_isSharedCheck_658_ == 0)
{
v___x_653_ = v___x_639_;
v_isShared_654_ = v_isSharedCheck_658_;
goto v_resetjp_652_;
}
else
{
lean_inc(v_a_651_);
lean_dec(v___x_639_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_658_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
lean_object* v___x_656_; 
if (v_isShared_654_ == 0)
{
v___x_656_ = v___x_653_;
goto v_reusejp_655_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v_a_651_);
v___x_656_ = v_reuseFailAlloc_657_;
goto v_reusejp_655_;
}
v_reusejp_655_:
{
return v___x_656_;
}
}
}
}
else
{
lean_object* v_a_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_666_; 
lean_dec(v_a_635_);
lean_dec(v_a_632_);
lean_dec(v_a_623_);
lean_dec(v_fvarId_620_);
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_659_ = lean_ctor_get(v___x_637_, 0);
v_isSharedCheck_666_ = !lean_is_exclusive(v___x_637_);
if (v_isSharedCheck_666_ == 0)
{
v___x_661_ = v___x_637_;
v_isShared_662_ = v_isSharedCheck_666_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_a_659_);
lean_dec(v___x_637_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_666_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
lean_object* v___x_664_; 
if (v_isShared_662_ == 0)
{
v___x_664_ = v___x_661_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v_a_659_);
v___x_664_ = v_reuseFailAlloc_665_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
return v___x_664_;
}
}
}
}
else
{
lean_object* v_a_667_; lean_object* v___x_669_; uint8_t v_isShared_670_; uint8_t v_isSharedCheck_674_; 
lean_dec(v_a_632_);
lean_dec(v_a_623_);
lean_dec(v_fvarId_620_);
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_667_ = lean_ctor_get(v___x_634_, 0);
v_isSharedCheck_674_ = !lean_is_exclusive(v___x_634_);
if (v_isSharedCheck_674_ == 0)
{
v___x_669_ = v___x_634_;
v_isShared_670_ = v_isSharedCheck_674_;
goto v_resetjp_668_;
}
else
{
lean_inc(v_a_667_);
lean_dec(v___x_634_);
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
lean_object* v_a_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_682_; 
lean_dec_ref_known(v___x_628_, 2);
lean_dec(v_a_623_);
lean_dec(v_fvarId_620_);
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_675_ = lean_ctor_get(v___x_631_, 0);
v_isSharedCheck_682_ = !lean_is_exclusive(v___x_631_);
if (v_isSharedCheck_682_ == 0)
{
v___x_677_ = v___x_631_;
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_a_675_);
lean_dec(v___x_631_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v___x_680_; 
if (v_isShared_678_ == 0)
{
v___x_680_ = v___x_677_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_a_675_);
v___x_680_ = v_reuseFailAlloc_681_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
return v___x_680_;
}
}
}
}
else
{
lean_object* v_a_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_690_; 
lean_dec_ref_known(v___x_628_, 2);
lean_dec(v_a_623_);
lean_dec(v_fvarId_620_);
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_683_ = lean_ctor_get(v___x_629_, 0);
v_isSharedCheck_690_ = !lean_is_exclusive(v___x_629_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v___x_629_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_a_683_);
lean_dec(v___x_629_);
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
else
{
lean_object* v_a_691_; lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_698_; 
lean_dec(v_a_623_);
lean_dec(v_fvarId_620_);
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_691_ = lean_ctor_get(v___x_624_, 0);
v_isSharedCheck_698_ = !lean_is_exclusive(v___x_624_);
if (v_isSharedCheck_698_ == 0)
{
v___x_693_ = v___x_624_;
v_isShared_694_ = v_isSharedCheck_698_;
goto v_resetjp_692_;
}
else
{
lean_inc(v_a_691_);
lean_dec(v___x_624_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_698_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_696_; 
if (v_isShared_694_ == 0)
{
v___x_696_ = v___x_693_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_a_691_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
}
}
else
{
lean_object* v_a_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_706_; 
lean_dec(v_fvarId_620_);
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_699_ = lean_ctor_get(v___x_622_, 0);
v_isSharedCheck_706_ = !lean_is_exclusive(v___x_622_);
if (v_isSharedCheck_706_ == 0)
{
v___x_701_ = v___x_622_;
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_a_699_);
lean_dec(v___x_622_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_704_; 
if (v_isShared_702_ == 0)
{
v___x_704_ = v___x_701_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_a_699_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
return v___x_704_;
}
}
}
}
}
else
{
lean_dec(v_a_612_);
v_a_599_ = v_snd_593_;
goto v___jp_598_;
}
}
}
else
{
lean_object* v_a_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_762_; 
lean_del_object(v___x_595_);
lean_dec(v_snd_593_);
v_a_755_ = lean_ctor_get(v___x_611_, 0);
v_isSharedCheck_762_ = !lean_is_exclusive(v___x_611_);
if (v_isSharedCheck_762_ == 0)
{
v___x_757_ = v___x_611_;
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_a_755_);
lean_dec(v___x_611_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_760_; 
if (v_isShared_758_ == 0)
{
v___x_760_ = v___x_757_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_a_755_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
}
else
{
v_a_599_ = v_snd_593_;
goto v___jp_598_;
}
}
else
{
v_a_599_ = v_snd_593_;
goto v___jp_598_;
}
}
v___jp_598_:
{
lean_object* v___x_601_; 
if (v_isShared_596_ == 0)
{
lean_ctor_set(v___x_595_, 1, v_a_599_);
lean_ctor_set(v___x_595_, 0, v___x_597_);
v___x_601_ = v___x_595_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_605_; 
v_reuseFailAlloc_605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_605_, 0, v___x_597_);
lean_ctor_set(v_reuseFailAlloc_605_, 1, v_a_599_);
v___x_601_ = v_reuseFailAlloc_605_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
size_t v___x_602_; size_t v___x_603_; lean_object* v___x_604_; 
v___x_602_ = ((size_t)1ULL);
v___x_603_ = lean_usize_add(v_i_582_, v___x_602_);
v___x_604_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16(v_as_580_, v_sz_581_, v___x_603_, v___x_601_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
return v___x_604_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11___boxed(lean_object* v_as_765_, lean_object* v_sz_766_, lean_object* v_i_767_, lean_object* v_b_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_){
_start:
{
size_t v_sz_boxed_776_; size_t v_i_boxed_777_; lean_object* v_res_778_; 
v_sz_boxed_776_ = lean_unbox_usize(v_sz_766_);
lean_dec(v_sz_766_);
v_i_boxed_777_ = lean_unbox_usize(v_i_767_);
lean_dec(v_i_767_);
v_res_778_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11(v_as_765_, v_sz_boxed_776_, v_i_boxed_777_, v_b_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_);
lean_dec(v___y_774_);
lean_dec_ref(v___y_773_);
lean_dec(v___y_772_);
lean_dec_ref(v___y_771_);
lean_dec(v___y_770_);
lean_dec_ref(v___y_769_);
lean_dec_ref(v_as_765_);
return v_res_778_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16(lean_object* v_as_779_, size_t v_sz_780_, size_t v_i_781_, lean_object* v_b_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_){
_start:
{
uint8_t v___x_790_; 
v___x_790_ = lean_usize_dec_lt(v_i_781_, v_sz_780_);
if (v___x_790_ == 0)
{
lean_object* v___x_791_; 
v___x_791_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_791_, 0, v_b_782_);
return v___x_791_;
}
else
{
lean_object* v_snd_792_; lean_object* v___x_794_; uint8_t v_isShared_795_; uint8_t v_isSharedCheck_962_; 
v_snd_792_ = lean_ctor_get(v_b_782_, 1);
v_isSharedCheck_962_ = !lean_is_exclusive(v_b_782_);
if (v_isSharedCheck_962_ == 0)
{
lean_object* v_unused_963_; 
v_unused_963_ = lean_ctor_get(v_b_782_, 0);
lean_dec(v_unused_963_);
v___x_794_ = v_b_782_;
v_isShared_795_ = v_isSharedCheck_962_;
goto v_resetjp_793_;
}
else
{
lean_inc(v_snd_792_);
lean_dec(v_b_782_);
v___x_794_ = lean_box(0);
v_isShared_795_ = v_isSharedCheck_962_;
goto v_resetjp_793_;
}
v_resetjp_793_:
{
lean_object* v___x_796_; lean_object* v_a_798_; lean_object* v_a_805_; 
v___x_796_ = lean_box(0);
v_a_805_ = lean_array_uget_borrowed(v_as_779_, v_i_781_);
if (lean_obj_tag(v_a_805_) == 0)
{
v_a_798_ = v_snd_792_;
goto v___jp_797_;
}
else
{
lean_object* v_val_806_; uint8_t v___x_807_; 
v_val_806_ = lean_ctor_get(v_a_805_, 0);
v___x_807_ = l_Lean_LocalDecl_isImplementationDetail(v_val_806_);
if (v___x_807_ == 0)
{
uint8_t v___x_808_; 
v___x_808_ = l_Lean_LocalDecl_isLet(v_val_806_, v___x_807_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_809_ = l_Lean_LocalDecl_type(v_val_806_);
v___x_810_ = l_Lean_Meta_Sym_instantiateMVarsS(v___x_809_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_);
if (lean_obj_tag(v___x_810_) == 0)
{
lean_object* v_a_811_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; 
v_a_811_ = lean_ctor_get(v___x_810_, 0);
lean_inc(v_a_811_);
lean_dec_ref_known(v___x_810_, 1);
if (lean_obj_tag(v_a_811_) == 3)
{
lean_object* v_u_906_; 
v_u_906_ = lean_ctor_get(v_a_811_, 0);
if (lean_obj_tag(v_u_906_) == 1)
{
lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
lean_inc_ref(v_u_906_);
lean_dec_ref_known(v_a_811_, 1);
v___x_907_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_908_ = lean_box(0);
v___x_909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_909_, 0, v_u_906_);
lean_ctor_set(v___x_909_, 1, v___x_908_);
v___x_910_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_907_, v___x_909_, v___y_784_);
if (lean_obj_tag(v___x_910_) == 0)
{
lean_object* v_a_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v_a_911_ = lean_ctor_get(v___x_910_, 0);
lean_inc(v_a_911_);
lean_dec_ref_known(v___x_910_, 1);
lean_inc(v_val_806_);
v___x_912_ = l_Lean_LocalDecl_toExpr(v_val_806_);
v___x_913_ = l_Lean_Meta_Sym_shareCommonInc(v___x_912_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_);
if (lean_obj_tag(v___x_913_) == 0)
{
lean_object* v_a_914_; lean_object* v___x_915_; 
v_a_914_ = lean_ctor_get(v___x_913_, 0);
lean_inc(v_a_914_);
lean_dec_ref_known(v___x_913_, 1);
v___x_915_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_911_, v_a_914_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_);
if (lean_obj_tag(v___x_915_) == 0)
{
lean_object* v_a_916_; lean_object* v___x_917_; 
v_a_916_ = lean_ctor_get(v___x_915_, 0);
lean_inc(v_a_916_);
lean_dec_ref_known(v___x_915_, 1);
v___x_917_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_916_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_);
if (lean_obj_tag(v___x_917_) == 0)
{
lean_object* v_a_918_; 
v_a_918_ = lean_ctor_get(v___x_917_, 0);
lean_inc(v_a_918_);
lean_dec_ref_known(v___x_917_, 1);
if (lean_obj_tag(v_a_918_) == 0)
{
lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
v___x_919_ = l_Lean_LocalDecl_fvarId(v_val_806_);
v___x_920_ = lean_box(0);
v___x_921_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_792_, v___x_919_, v___x_920_);
v_a_798_ = v___x_921_;
goto v___jp_797_;
}
else
{
lean_dec_ref_known(v_a_918_, 1);
v_a_798_ = v_snd_792_;
goto v___jp_797_;
}
}
else
{
lean_object* v_a_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_929_; 
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_922_ = lean_ctor_get(v___x_917_, 0);
v_isSharedCheck_929_ = !lean_is_exclusive(v___x_917_);
if (v_isSharedCheck_929_ == 0)
{
v___x_924_ = v___x_917_;
v_isShared_925_ = v_isSharedCheck_929_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_a_922_);
lean_dec(v___x_917_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_929_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
lean_object* v___x_927_; 
if (v_isShared_925_ == 0)
{
v___x_927_ = v___x_924_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v_a_922_);
v___x_927_ = v_reuseFailAlloc_928_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
return v___x_927_;
}
}
}
}
else
{
lean_object* v_a_930_; lean_object* v___x_932_; uint8_t v_isShared_933_; uint8_t v_isSharedCheck_937_; 
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_930_ = lean_ctor_get(v___x_915_, 0);
v_isSharedCheck_937_ = !lean_is_exclusive(v___x_915_);
if (v_isSharedCheck_937_ == 0)
{
v___x_932_ = v___x_915_;
v_isShared_933_ = v_isSharedCheck_937_;
goto v_resetjp_931_;
}
else
{
lean_inc(v_a_930_);
lean_dec(v___x_915_);
v___x_932_ = lean_box(0);
v_isShared_933_ = v_isSharedCheck_937_;
goto v_resetjp_931_;
}
v_resetjp_931_:
{
lean_object* v___x_935_; 
if (v_isShared_933_ == 0)
{
v___x_935_ = v___x_932_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v_a_930_);
v___x_935_ = v_reuseFailAlloc_936_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
return v___x_935_;
}
}
}
}
else
{
lean_object* v_a_938_; lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_945_; 
lean_dec(v_a_911_);
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_938_ = lean_ctor_get(v___x_913_, 0);
v_isSharedCheck_945_ = !lean_is_exclusive(v___x_913_);
if (v_isSharedCheck_945_ == 0)
{
v___x_940_ = v___x_913_;
v_isShared_941_ = v_isSharedCheck_945_;
goto v_resetjp_939_;
}
else
{
lean_inc(v_a_938_);
lean_dec(v___x_913_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_945_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
lean_object* v___x_943_; 
if (v_isShared_941_ == 0)
{
v___x_943_ = v___x_940_;
goto v_reusejp_942_;
}
else
{
lean_object* v_reuseFailAlloc_944_; 
v_reuseFailAlloc_944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_944_, 0, v_a_938_);
v___x_943_ = v_reuseFailAlloc_944_;
goto v_reusejp_942_;
}
v_reusejp_942_:
{
return v___x_943_;
}
}
}
}
else
{
lean_object* v_a_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_953_; 
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_946_ = lean_ctor_get(v___x_910_, 0);
v_isSharedCheck_953_ = !lean_is_exclusive(v___x_910_);
if (v_isSharedCheck_953_ == 0)
{
v___x_948_ = v___x_910_;
v_isShared_949_ = v_isSharedCheck_953_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_a_946_);
lean_dec(v___x_910_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_953_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
lean_object* v___x_951_; 
if (v_isShared_949_ == 0)
{
v___x_951_ = v___x_948_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v_a_946_);
v___x_951_ = v_reuseFailAlloc_952_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
return v___x_951_;
}
}
}
}
else
{
v___y_813_ = v___y_783_;
v___y_814_ = v___y_784_;
v___y_815_ = v___y_785_;
v___y_816_ = v___y_786_;
v___y_817_ = v___y_787_;
v___y_818_ = v___y_788_;
goto v___jp_812_;
}
}
else
{
v___y_813_ = v___y_783_;
v___y_814_ = v___y_784_;
v___y_815_ = v___y_785_;
v___y_816_ = v___y_786_;
v___y_817_ = v___y_787_;
v___y_818_ = v___y_788_;
goto v___jp_812_;
}
v___jp_812_:
{
if (lean_obj_tag(v_a_811_) == 1)
{
lean_object* v_fvarId_819_; uint8_t v___x_820_; 
v_fvarId_819_ = lean_ctor_get(v_a_811_, 0);
lean_inc(v_fvarId_819_);
lean_dec_ref_known(v_a_811_, 1);
v___x_820_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_792_, v_fvarId_819_);
if (v___x_820_ == 0)
{
lean_dec(v_fvarId_819_);
v_a_798_ = v_snd_792_;
goto v___jp_797_;
}
else
{
lean_object* v___x_821_; 
lean_inc(v_fvarId_819_);
v___x_821_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_819_, v___y_814_);
if (lean_obj_tag(v___x_821_) == 0)
{
lean_object* v_a_822_; lean_object* v___x_823_; 
v_a_822_ = lean_ctor_get(v___x_821_, 0);
lean_inc_n(v_a_822_, 2);
lean_dec_ref_known(v___x_821_, 1);
v___x_823_ = l_Lean_Meta_Sym_getLevel___redArg(v_a_822_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
if (lean_obj_tag(v___x_823_) == 0)
{
lean_object* v_a_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v_a_824_ = lean_ctor_get(v___x_823_, 0);
lean_inc(v_a_824_);
lean_dec_ref_known(v___x_823_, 1);
v___x_825_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_826_ = lean_box(0);
v___x_827_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_827_, 0, v_a_824_);
lean_ctor_set(v___x_827_, 1, v___x_826_);
lean_inc_ref(v___x_827_);
v___x_828_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_825_, v___x_827_, v___y_814_);
if (lean_obj_tag(v___x_828_) == 0)
{
lean_object* v_a_829_; lean_object* v___x_830_; 
v_a_829_ = lean_ctor_get(v___x_828_, 0);
lean_inc(v_a_829_);
lean_dec_ref_known(v___x_828_, 1);
lean_inc(v_a_822_);
v___x_830_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_829_, v_a_822_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
if (lean_obj_tag(v___x_830_) == 0)
{
lean_object* v_a_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v_a_831_ = lean_ctor_get(v___x_830_, 0);
lean_inc(v_a_831_);
lean_dec_ref_known(v___x_830_, 1);
v___x_832_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
v___x_833_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_832_, v___x_827_, v___y_814_);
if (lean_obj_tag(v___x_833_) == 0)
{
lean_object* v_a_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v_a_834_ = lean_ctor_get(v___x_833_, 0);
lean_inc(v_a_834_);
lean_dec_ref_known(v___x_833_, 1);
lean_inc(v_val_806_);
v___x_835_ = l_Lean_LocalDecl_toExpr(v_val_806_);
v___x_836_ = l_Lean_Meta_Sym_shareCommonInc(v___x_835_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
if (lean_obj_tag(v___x_836_) == 0)
{
lean_object* v_a_837_; lean_object* v___x_838_; 
v_a_837_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_a_837_);
lean_dec_ref_known(v___x_836_, 1);
v___x_838_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v_a_834_, v_a_822_, v_a_837_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
if (lean_obj_tag(v___x_838_) == 0)
{
lean_object* v_a_839_; lean_object* v___x_840_; 
v_a_839_ = lean_ctor_get(v___x_838_, 0);
lean_inc(v_a_839_);
lean_dec_ref_known(v___x_838_, 1);
v___x_840_ = l_Lean_Meta_Sym_registerInstance___redArg(v_a_831_, v_a_839_, v___y_814_);
if (lean_obj_tag(v___x_840_) == 0)
{
lean_object* v___x_841_; 
lean_dec_ref_known(v___x_840_, 1);
v___x_841_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_792_, v_fvarId_819_);
lean_dec(v_fvarId_819_);
v_a_798_ = v___x_841_;
goto v___jp_797_;
}
else
{
lean_object* v_a_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_849_; 
lean_dec(v_fvarId_819_);
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_842_ = lean_ctor_get(v___x_840_, 0);
v_isSharedCheck_849_ = !lean_is_exclusive(v___x_840_);
if (v_isSharedCheck_849_ == 0)
{
v___x_844_ = v___x_840_;
v_isShared_845_ = v_isSharedCheck_849_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_a_842_);
lean_dec(v___x_840_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_849_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v___x_847_; 
if (v_isShared_845_ == 0)
{
v___x_847_ = v___x_844_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v_a_842_);
v___x_847_ = v_reuseFailAlloc_848_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
return v___x_847_;
}
}
}
}
else
{
lean_object* v_a_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_857_; 
lean_dec(v_a_831_);
lean_dec(v_fvarId_819_);
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_850_ = lean_ctor_get(v___x_838_, 0);
v_isSharedCheck_857_ = !lean_is_exclusive(v___x_838_);
if (v_isSharedCheck_857_ == 0)
{
v___x_852_ = v___x_838_;
v_isShared_853_ = v_isSharedCheck_857_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_a_850_);
lean_dec(v___x_838_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_857_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
lean_object* v___x_855_; 
if (v_isShared_853_ == 0)
{
v___x_855_ = v___x_852_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v_a_850_);
v___x_855_ = v_reuseFailAlloc_856_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
return v___x_855_;
}
}
}
}
else
{
lean_object* v_a_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_865_; 
lean_dec(v_a_834_);
lean_dec(v_a_831_);
lean_dec(v_a_822_);
lean_dec(v_fvarId_819_);
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_858_ = lean_ctor_get(v___x_836_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v___x_836_);
if (v_isSharedCheck_865_ == 0)
{
v___x_860_ = v___x_836_;
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_a_858_);
lean_dec(v___x_836_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v___x_863_; 
if (v_isShared_861_ == 0)
{
v___x_863_ = v___x_860_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v_a_858_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
return v___x_863_;
}
}
}
}
else
{
lean_object* v_a_866_; lean_object* v___x_868_; uint8_t v_isShared_869_; uint8_t v_isSharedCheck_873_; 
lean_dec(v_a_831_);
lean_dec(v_a_822_);
lean_dec(v_fvarId_819_);
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_866_ = lean_ctor_get(v___x_833_, 0);
v_isSharedCheck_873_ = !lean_is_exclusive(v___x_833_);
if (v_isSharedCheck_873_ == 0)
{
v___x_868_ = v___x_833_;
v_isShared_869_ = v_isSharedCheck_873_;
goto v_resetjp_867_;
}
else
{
lean_inc(v_a_866_);
lean_dec(v___x_833_);
v___x_868_ = lean_box(0);
v_isShared_869_ = v_isSharedCheck_873_;
goto v_resetjp_867_;
}
v_resetjp_867_:
{
lean_object* v___x_871_; 
if (v_isShared_869_ == 0)
{
v___x_871_ = v___x_868_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v_a_866_);
v___x_871_ = v_reuseFailAlloc_872_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
return v___x_871_;
}
}
}
}
else
{
lean_object* v_a_874_; lean_object* v___x_876_; uint8_t v_isShared_877_; uint8_t v_isSharedCheck_881_; 
lean_dec_ref_known(v___x_827_, 2);
lean_dec(v_a_822_);
lean_dec(v_fvarId_819_);
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_874_ = lean_ctor_get(v___x_830_, 0);
v_isSharedCheck_881_ = !lean_is_exclusive(v___x_830_);
if (v_isSharedCheck_881_ == 0)
{
v___x_876_ = v___x_830_;
v_isShared_877_ = v_isSharedCheck_881_;
goto v_resetjp_875_;
}
else
{
lean_inc(v_a_874_);
lean_dec(v___x_830_);
v___x_876_ = lean_box(0);
v_isShared_877_ = v_isSharedCheck_881_;
goto v_resetjp_875_;
}
v_resetjp_875_:
{
lean_object* v___x_879_; 
if (v_isShared_877_ == 0)
{
v___x_879_ = v___x_876_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_a_874_);
v___x_879_ = v_reuseFailAlloc_880_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
return v___x_879_;
}
}
}
}
else
{
lean_object* v_a_882_; lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_889_; 
lean_dec_ref_known(v___x_827_, 2);
lean_dec(v_a_822_);
lean_dec(v_fvarId_819_);
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_882_ = lean_ctor_get(v___x_828_, 0);
v_isSharedCheck_889_ = !lean_is_exclusive(v___x_828_);
if (v_isSharedCheck_889_ == 0)
{
v___x_884_ = v___x_828_;
v_isShared_885_ = v_isSharedCheck_889_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_a_882_);
lean_dec(v___x_828_);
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
v_reuseFailAlloc_888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v_a_882_);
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
else
{
lean_object* v_a_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_897_; 
lean_dec(v_a_822_);
lean_dec(v_fvarId_819_);
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_890_ = lean_ctor_get(v___x_823_, 0);
v_isSharedCheck_897_ = !lean_is_exclusive(v___x_823_);
if (v_isSharedCheck_897_ == 0)
{
v___x_892_ = v___x_823_;
v_isShared_893_ = v_isSharedCheck_897_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_a_890_);
lean_dec(v___x_823_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_897_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
lean_object* v___x_895_; 
if (v_isShared_893_ == 0)
{
v___x_895_ = v___x_892_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v_a_890_);
v___x_895_ = v_reuseFailAlloc_896_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
return v___x_895_;
}
}
}
}
else
{
lean_object* v_a_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_905_; 
lean_dec(v_fvarId_819_);
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_898_ = lean_ctor_get(v___x_821_, 0);
v_isSharedCheck_905_ = !lean_is_exclusive(v___x_821_);
if (v_isSharedCheck_905_ == 0)
{
v___x_900_ = v___x_821_;
v_isShared_901_ = v_isSharedCheck_905_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_a_898_);
lean_dec(v___x_821_);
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
v_reuseFailAlloc_904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_a_898_);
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
else
{
lean_dec(v_a_811_);
v_a_798_ = v_snd_792_;
goto v___jp_797_;
}
}
}
else
{
lean_object* v_a_954_; lean_object* v___x_956_; uint8_t v_isShared_957_; uint8_t v_isSharedCheck_961_; 
lean_del_object(v___x_794_);
lean_dec(v_snd_792_);
v_a_954_ = lean_ctor_get(v___x_810_, 0);
v_isSharedCheck_961_ = !lean_is_exclusive(v___x_810_);
if (v_isSharedCheck_961_ == 0)
{
v___x_956_ = v___x_810_;
v_isShared_957_ = v_isSharedCheck_961_;
goto v_resetjp_955_;
}
else
{
lean_inc(v_a_954_);
lean_dec(v___x_810_);
v___x_956_ = lean_box(0);
v_isShared_957_ = v_isSharedCheck_961_;
goto v_resetjp_955_;
}
v_resetjp_955_:
{
lean_object* v___x_959_; 
if (v_isShared_957_ == 0)
{
v___x_959_ = v___x_956_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v_a_954_);
v___x_959_ = v_reuseFailAlloc_960_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
return v___x_959_;
}
}
}
}
else
{
v_a_798_ = v_snd_792_;
goto v___jp_797_;
}
}
else
{
v_a_798_ = v_snd_792_;
goto v___jp_797_;
}
}
v___jp_797_:
{
lean_object* v___x_800_; 
if (v_isShared_795_ == 0)
{
lean_ctor_set(v___x_794_, 1, v_a_798_);
lean_ctor_set(v___x_794_, 0, v___x_796_);
v___x_800_ = v___x_794_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v___x_796_);
lean_ctor_set(v_reuseFailAlloc_804_, 1, v_a_798_);
v___x_800_ = v_reuseFailAlloc_804_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
size_t v___x_801_; size_t v___x_802_; 
v___x_801_ = ((size_t)1ULL);
v___x_802_ = lean_usize_add(v_i_781_, v___x_801_);
v_i_781_ = v___x_802_;
v_b_782_ = v___x_800_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16___boxed(lean_object* v_as_964_, lean_object* v_sz_965_, lean_object* v_i_966_, lean_object* v_b_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_){
_start:
{
size_t v_sz_boxed_975_; size_t v_i_boxed_976_; lean_object* v_res_977_; 
v_sz_boxed_975_ = lean_unbox_usize(v_sz_965_);
lean_dec(v_sz_965_);
v_i_boxed_976_ = lean_unbox_usize(v_i_966_);
lean_dec(v_i_966_);
v_res_977_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16(v_as_964_, v_sz_boxed_975_, v_i_boxed_976_, v_b_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_);
lean_dec(v___y_973_);
lean_dec_ref(v___y_972_);
lean_dec(v___y_971_);
lean_dec_ref(v___y_970_);
lean_dec(v___y_969_);
lean_dec_ref(v___y_968_);
lean_dec_ref(v_as_964_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14(lean_object* v_as_978_, size_t v_sz_979_, size_t v_i_980_, lean_object* v_b_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_){
_start:
{
uint8_t v___x_989_; 
v___x_989_ = lean_usize_dec_lt(v_i_980_, v_sz_979_);
if (v___x_989_ == 0)
{
lean_object* v___x_990_; 
v___x_990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_990_, 0, v_b_981_);
return v___x_990_;
}
else
{
lean_object* v_snd_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_1161_; 
v_snd_991_ = lean_ctor_get(v_b_981_, 1);
v_isSharedCheck_1161_ = !lean_is_exclusive(v_b_981_);
if (v_isSharedCheck_1161_ == 0)
{
lean_object* v_unused_1162_; 
v_unused_1162_ = lean_ctor_get(v_b_981_, 0);
lean_dec(v_unused_1162_);
v___x_993_ = v_b_981_;
v_isShared_994_ = v_isSharedCheck_1161_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_snd_991_);
lean_dec(v_b_981_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_1161_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_995_; lean_object* v_a_997_; lean_object* v_a_1004_; 
v___x_995_ = lean_box(0);
v_a_1004_ = lean_array_uget_borrowed(v_as_978_, v_i_980_);
if (lean_obj_tag(v_a_1004_) == 0)
{
v_a_997_ = v_snd_991_;
goto v___jp_996_;
}
else
{
lean_object* v_val_1005_; uint8_t v___x_1006_; 
v_val_1005_ = lean_ctor_get(v_a_1004_, 0);
v___x_1006_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1005_);
if (v___x_1006_ == 0)
{
uint8_t v___x_1007_; 
v___x_1007_ = l_Lean_LocalDecl_isLet(v_val_1005_, v___x_1006_);
if (v___x_1007_ == 0)
{
lean_object* v___x_1008_; lean_object* v___x_1009_; 
v___x_1008_ = l_Lean_LocalDecl_type(v_val_1005_);
v___x_1009_ = l_Lean_Meta_Sym_instantiateMVarsS(v___x_1008_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_);
if (lean_obj_tag(v___x_1009_) == 0)
{
lean_object* v_a_1010_; lean_object* v___y_1012_; lean_object* v___y_1013_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; 
v_a_1010_ = lean_ctor_get(v___x_1009_, 0);
lean_inc(v_a_1010_);
lean_dec_ref_known(v___x_1009_, 1);
if (lean_obj_tag(v_a_1010_) == 3)
{
lean_object* v_u_1105_; 
v_u_1105_ = lean_ctor_get(v_a_1010_, 0);
if (lean_obj_tag(v_u_1105_) == 1)
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
lean_inc_ref(v_u_1105_);
lean_dec_ref_known(v_a_1010_, 1);
v___x_1106_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_1107_ = lean_box(0);
v___x_1108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1108_, 0, v_u_1105_);
lean_ctor_set(v___x_1108_, 1, v___x_1107_);
v___x_1109_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_1106_, v___x_1108_, v___y_983_);
if (lean_obj_tag(v___x_1109_) == 0)
{
lean_object* v_a_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; 
v_a_1110_ = lean_ctor_get(v___x_1109_, 0);
lean_inc(v_a_1110_);
lean_dec_ref_known(v___x_1109_, 1);
lean_inc(v_val_1005_);
v___x_1111_ = l_Lean_LocalDecl_toExpr(v_val_1005_);
v___x_1112_ = l_Lean_Meta_Sym_shareCommonInc(v___x_1111_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_);
if (lean_obj_tag(v___x_1112_) == 0)
{
lean_object* v_a_1113_; lean_object* v___x_1114_; 
v_a_1113_ = lean_ctor_get(v___x_1112_, 0);
lean_inc(v_a_1113_);
lean_dec_ref_known(v___x_1112_, 1);
v___x_1114_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_1110_, v_a_1113_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_);
if (lean_obj_tag(v___x_1114_) == 0)
{
lean_object* v_a_1115_; lean_object* v___x_1116_; 
v_a_1115_ = lean_ctor_get(v___x_1114_, 0);
lean_inc(v_a_1115_);
lean_dec_ref_known(v___x_1114_, 1);
v___x_1116_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_1115_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_);
if (lean_obj_tag(v___x_1116_) == 0)
{
lean_object* v_a_1117_; 
v_a_1117_ = lean_ctor_get(v___x_1116_, 0);
lean_inc(v_a_1117_);
lean_dec_ref_known(v___x_1116_, 1);
if (lean_obj_tag(v_a_1117_) == 0)
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1118_ = l_Lean_LocalDecl_fvarId(v_val_1005_);
v___x_1119_ = lean_box(0);
v___x_1120_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_snd_991_, v___x_1118_, v___x_1119_);
v_a_997_ = v___x_1120_;
goto v___jp_996_;
}
else
{
lean_dec_ref_known(v_a_1117_, 1);
v_a_997_ = v_snd_991_;
goto v___jp_996_;
}
}
else
{
lean_object* v_a_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1128_; 
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1121_ = lean_ctor_get(v___x_1116_, 0);
v_isSharedCheck_1128_ = !lean_is_exclusive(v___x_1116_);
if (v_isSharedCheck_1128_ == 0)
{
v___x_1123_ = v___x_1116_;
v_isShared_1124_ = v_isSharedCheck_1128_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_a_1121_);
lean_dec(v___x_1116_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1128_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v___x_1126_; 
if (v_isShared_1124_ == 0)
{
v___x_1126_ = v___x_1123_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v_a_1121_);
v___x_1126_ = v_reuseFailAlloc_1127_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
return v___x_1126_;
}
}
}
}
else
{
lean_object* v_a_1129_; lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1136_; 
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1129_ = lean_ctor_get(v___x_1114_, 0);
v_isSharedCheck_1136_ = !lean_is_exclusive(v___x_1114_);
if (v_isSharedCheck_1136_ == 0)
{
v___x_1131_ = v___x_1114_;
v_isShared_1132_ = v_isSharedCheck_1136_;
goto v_resetjp_1130_;
}
else
{
lean_inc(v_a_1129_);
lean_dec(v___x_1114_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1136_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v___x_1134_; 
if (v_isShared_1132_ == 0)
{
v___x_1134_ = v___x_1131_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v_a_1129_);
v___x_1134_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
return v___x_1134_;
}
}
}
}
else
{
lean_object* v_a_1137_; lean_object* v___x_1139_; uint8_t v_isShared_1140_; uint8_t v_isSharedCheck_1144_; 
lean_dec(v_a_1110_);
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1137_ = lean_ctor_get(v___x_1112_, 0);
v_isSharedCheck_1144_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1144_ == 0)
{
v___x_1139_ = v___x_1112_;
v_isShared_1140_ = v_isSharedCheck_1144_;
goto v_resetjp_1138_;
}
else
{
lean_inc(v_a_1137_);
lean_dec(v___x_1112_);
v___x_1139_ = lean_box(0);
v_isShared_1140_ = v_isSharedCheck_1144_;
goto v_resetjp_1138_;
}
v_resetjp_1138_:
{
lean_object* v___x_1142_; 
if (v_isShared_1140_ == 0)
{
v___x_1142_ = v___x_1139_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1143_; 
v_reuseFailAlloc_1143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1143_, 0, v_a_1137_);
v___x_1142_ = v_reuseFailAlloc_1143_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
return v___x_1142_;
}
}
}
}
else
{
lean_object* v_a_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1152_; 
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1145_ = lean_ctor_get(v___x_1109_, 0);
v_isSharedCheck_1152_ = !lean_is_exclusive(v___x_1109_);
if (v_isSharedCheck_1152_ == 0)
{
v___x_1147_ = v___x_1109_;
v_isShared_1148_ = v_isSharedCheck_1152_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_a_1145_);
lean_dec(v___x_1109_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1152_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v___x_1150_; 
if (v_isShared_1148_ == 0)
{
v___x_1150_ = v___x_1147_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v_a_1145_);
v___x_1150_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
return v___x_1150_;
}
}
}
}
else
{
v___y_1012_ = v___y_982_;
v___y_1013_ = v___y_983_;
v___y_1014_ = v___y_984_;
v___y_1015_ = v___y_985_;
v___y_1016_ = v___y_986_;
v___y_1017_ = v___y_987_;
goto v___jp_1011_;
}
}
else
{
v___y_1012_ = v___y_982_;
v___y_1013_ = v___y_983_;
v___y_1014_ = v___y_984_;
v___y_1015_ = v___y_985_;
v___y_1016_ = v___y_986_;
v___y_1017_ = v___y_987_;
goto v___jp_1011_;
}
v___jp_1011_:
{
if (lean_obj_tag(v_a_1010_) == 1)
{
lean_object* v_fvarId_1018_; uint8_t v___x_1019_; 
v_fvarId_1018_ = lean_ctor_get(v_a_1010_, 0);
lean_inc(v_fvarId_1018_);
lean_dec_ref_known(v_a_1010_, 1);
v___x_1019_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_snd_991_, v_fvarId_1018_);
if (v___x_1019_ == 0)
{
lean_dec(v_fvarId_1018_);
v_a_997_ = v_snd_991_;
goto v___jp_996_;
}
else
{
lean_object* v___x_1020_; 
lean_inc(v_fvarId_1018_);
v___x_1020_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__1___redArg(v_fvarId_1018_, v___y_1013_);
if (lean_obj_tag(v___x_1020_) == 0)
{
lean_object* v_a_1021_; lean_object* v___x_1022_; 
v_a_1021_ = lean_ctor_get(v___x_1020_, 0);
lean_inc_n(v_a_1021_, 2);
lean_dec_ref_known(v___x_1020_, 1);
v___x_1022_ = l_Lean_Meta_Sym_getLevel___redArg(v_a_1021_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
if (lean_obj_tag(v___x_1022_) == 0)
{
lean_object* v_a_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v_a_1023_ = lean_ctor_get(v___x_1022_, 0);
lean_inc(v_a_1023_);
lean_dec_ref_known(v___x_1022_, 1);
v___x_1024_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_1025_ = lean_box(0);
v___x_1026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1026_, 0, v_a_1023_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
lean_inc_ref(v___x_1026_);
v___x_1027_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_1024_, v___x_1026_, v___y_1013_);
if (lean_obj_tag(v___x_1027_) == 0)
{
lean_object* v_a_1028_; lean_object* v___x_1029_; 
v_a_1028_ = lean_ctor_get(v___x_1027_, 0);
lean_inc(v_a_1028_);
lean_dec_ref_known(v___x_1027_, 1);
lean_inc(v_a_1021_);
v___x_1029_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__3(v_a_1028_, v_a_1021_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
if (lean_obj_tag(v___x_1029_) == 0)
{
lean_object* v_a_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; 
v_a_1030_ = lean_ctor_get(v___x_1029_, 0);
lean_inc(v_a_1030_);
lean_dec_ref_known(v___x_1029_, 1);
v___x_1031_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__3));
v___x_1032_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__2___redArg(v___x_1031_, v___x_1026_, v___y_1013_);
if (lean_obj_tag(v___x_1032_) == 0)
{
lean_object* v_a_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
v_a_1033_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_a_1033_);
lean_dec_ref_known(v___x_1032_, 1);
lean_inc(v_val_1005_);
v___x_1034_ = l_Lean_LocalDecl_toExpr(v_val_1005_);
v___x_1035_ = l_Lean_Meta_Sym_shareCommonInc(v___x_1034_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
if (lean_obj_tag(v___x_1035_) == 0)
{
lean_object* v_a_1036_; lean_object* v___x_1037_; 
v_a_1036_ = lean_ctor_get(v___x_1035_, 0);
lean_inc(v_a_1036_);
lean_dec_ref_known(v___x_1035_, 1);
v___x_1037_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__4(v_a_1033_, v_a_1021_, v_a_1036_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
if (lean_obj_tag(v___x_1037_) == 0)
{
lean_object* v_a_1038_; lean_object* v___x_1039_; 
v_a_1038_ = lean_ctor_get(v___x_1037_, 0);
lean_inc(v_a_1038_);
lean_dec_ref_known(v___x_1037_, 1);
v___x_1039_ = l_Lean_Meta_Sym_registerInstance___redArg(v_a_1030_, v_a_1038_, v___y_1013_);
if (lean_obj_tag(v___x_1039_) == 0)
{
lean_object* v___x_1040_; 
lean_dec_ref_known(v___x_1039_, 1);
v___x_1040_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_snd_991_, v_fvarId_1018_);
lean_dec(v_fvarId_1018_);
v_a_997_ = v___x_1040_;
goto v___jp_996_;
}
else
{
lean_object* v_a_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1048_; 
lean_dec(v_fvarId_1018_);
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1041_ = lean_ctor_get(v___x_1039_, 0);
v_isSharedCheck_1048_ = !lean_is_exclusive(v___x_1039_);
if (v_isSharedCheck_1048_ == 0)
{
v___x_1043_ = v___x_1039_;
v_isShared_1044_ = v_isSharedCheck_1048_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_a_1041_);
lean_dec(v___x_1039_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1048_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___x_1046_; 
if (v_isShared_1044_ == 0)
{
v___x_1046_ = v___x_1043_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v_a_1041_);
v___x_1046_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
return v___x_1046_;
}
}
}
}
else
{
lean_object* v_a_1049_; lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1056_; 
lean_dec(v_a_1030_);
lean_dec(v_fvarId_1018_);
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1049_ = lean_ctor_get(v___x_1037_, 0);
v_isSharedCheck_1056_ = !lean_is_exclusive(v___x_1037_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1051_ = v___x_1037_;
v_isShared_1052_ = v_isSharedCheck_1056_;
goto v_resetjp_1050_;
}
else
{
lean_inc(v_a_1049_);
lean_dec(v___x_1037_);
v___x_1051_ = lean_box(0);
v_isShared_1052_ = v_isSharedCheck_1056_;
goto v_resetjp_1050_;
}
v_resetjp_1050_:
{
lean_object* v___x_1054_; 
if (v_isShared_1052_ == 0)
{
v___x_1054_ = v___x_1051_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_a_1049_);
v___x_1054_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
return v___x_1054_;
}
}
}
}
else
{
lean_object* v_a_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1064_; 
lean_dec(v_a_1033_);
lean_dec(v_a_1030_);
lean_dec(v_a_1021_);
lean_dec(v_fvarId_1018_);
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1057_ = lean_ctor_get(v___x_1035_, 0);
v_isSharedCheck_1064_ = !lean_is_exclusive(v___x_1035_);
if (v_isSharedCheck_1064_ == 0)
{
v___x_1059_ = v___x_1035_;
v_isShared_1060_ = v_isSharedCheck_1064_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_a_1057_);
lean_dec(v___x_1035_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1064_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
lean_object* v___x_1062_; 
if (v_isShared_1060_ == 0)
{
v___x_1062_ = v___x_1059_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v_a_1057_);
v___x_1062_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
return v___x_1062_;
}
}
}
}
else
{
lean_object* v_a_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1072_; 
lean_dec(v_a_1030_);
lean_dec(v_a_1021_);
lean_dec(v_fvarId_1018_);
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1065_ = lean_ctor_get(v___x_1032_, 0);
v_isSharedCheck_1072_ = !lean_is_exclusive(v___x_1032_);
if (v_isSharedCheck_1072_ == 0)
{
v___x_1067_ = v___x_1032_;
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_a_1065_);
lean_dec(v___x_1032_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v___x_1070_; 
if (v_isShared_1068_ == 0)
{
v___x_1070_ = v___x_1067_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_a_1065_);
v___x_1070_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
return v___x_1070_;
}
}
}
}
else
{
lean_object* v_a_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1080_; 
lean_dec_ref_known(v___x_1026_, 2);
lean_dec(v_a_1021_);
lean_dec(v_fvarId_1018_);
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1073_ = lean_ctor_get(v___x_1029_, 0);
v_isSharedCheck_1080_ = !lean_is_exclusive(v___x_1029_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1075_ = v___x_1029_;
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_a_1073_);
lean_dec(v___x_1029_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v___x_1078_; 
if (v_isShared_1076_ == 0)
{
v___x_1078_ = v___x_1075_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_a_1073_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
return v___x_1078_;
}
}
}
}
else
{
lean_object* v_a_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1088_; 
lean_dec_ref_known(v___x_1026_, 2);
lean_dec(v_a_1021_);
lean_dec(v_fvarId_1018_);
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1081_ = lean_ctor_get(v___x_1027_, 0);
v_isSharedCheck_1088_ = !lean_is_exclusive(v___x_1027_);
if (v_isSharedCheck_1088_ == 0)
{
v___x_1083_ = v___x_1027_;
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_a_1081_);
lean_dec(v___x_1027_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1086_; 
if (v_isShared_1084_ == 0)
{
v___x_1086_ = v___x_1083_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_a_1081_);
v___x_1086_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
return v___x_1086_;
}
}
}
}
else
{
lean_object* v_a_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1096_; 
lean_dec(v_a_1021_);
lean_dec(v_fvarId_1018_);
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1089_ = lean_ctor_get(v___x_1022_, 0);
v_isSharedCheck_1096_ = !lean_is_exclusive(v___x_1022_);
if (v_isSharedCheck_1096_ == 0)
{
v___x_1091_ = v___x_1022_;
v_isShared_1092_ = v_isSharedCheck_1096_;
goto v_resetjp_1090_;
}
else
{
lean_inc(v_a_1089_);
lean_dec(v___x_1022_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1096_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v___x_1094_; 
if (v_isShared_1092_ == 0)
{
v___x_1094_ = v___x_1091_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v_a_1089_);
v___x_1094_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
return v___x_1094_;
}
}
}
}
else
{
lean_object* v_a_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1104_; 
lean_dec(v_fvarId_1018_);
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1097_ = lean_ctor_get(v___x_1020_, 0);
v_isSharedCheck_1104_ = !lean_is_exclusive(v___x_1020_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1099_ = v___x_1020_;
v_isShared_1100_ = v_isSharedCheck_1104_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_a_1097_);
lean_dec(v___x_1020_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1104_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v___x_1102_; 
if (v_isShared_1100_ == 0)
{
v___x_1102_ = v___x_1099_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v_a_1097_);
v___x_1102_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
return v___x_1102_;
}
}
}
}
}
else
{
lean_dec(v_a_1010_);
v_a_997_ = v_snd_991_;
goto v___jp_996_;
}
}
}
else
{
lean_object* v_a_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1160_; 
lean_del_object(v___x_993_);
lean_dec(v_snd_991_);
v_a_1153_ = lean_ctor_get(v___x_1009_, 0);
v_isSharedCheck_1160_ = !lean_is_exclusive(v___x_1009_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1155_ = v___x_1009_;
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_a_1153_);
lean_dec(v___x_1009_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1158_; 
if (v_isShared_1156_ == 0)
{
v___x_1158_ = v___x_1155_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v_a_1153_);
v___x_1158_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
return v___x_1158_;
}
}
}
}
else
{
v_a_997_ = v_snd_991_;
goto v___jp_996_;
}
}
else
{
v_a_997_ = v_snd_991_;
goto v___jp_996_;
}
}
v___jp_996_:
{
lean_object* v___x_999_; 
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 1, v_a_997_);
lean_ctor_set(v___x_993_, 0, v___x_995_);
v___x_999_ = v___x_993_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v_a_997_);
v___x_999_ = v_reuseFailAlloc_1003_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
size_t v___x_1000_; size_t v___x_1001_; lean_object* v___x_1002_; 
v___x_1000_ = ((size_t)1ULL);
v___x_1001_ = lean_usize_add(v_i_980_, v___x_1000_);
v___x_1002_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14_spec__16(v_as_978_, v_sz_979_, v___x_1001_, v___x_999_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_);
return v___x_1002_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14___boxed(lean_object* v_as_1163_, lean_object* v_sz_1164_, lean_object* v_i_1165_, lean_object* v_b_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_){
_start:
{
size_t v_sz_boxed_1174_; size_t v_i_boxed_1175_; lean_object* v_res_1176_; 
v_sz_boxed_1174_ = lean_unbox_usize(v_sz_1164_);
lean_dec(v_sz_1164_);
v_i_boxed_1175_ = lean_unbox_usize(v_i_1165_);
lean_dec(v_i_1165_);
v_res_1176_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14(v_as_1163_, v_sz_boxed_1174_, v_i_boxed_1175_, v_b_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec_ref(v_as_1163_);
return v_res_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(lean_object* v_init_1177_, lean_object* v_n_1178_, lean_object* v_b_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_){
_start:
{
if (lean_obj_tag(v_n_1178_) == 0)
{
lean_object* v_cs_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; size_t v_sz_1190_; size_t v___x_1191_; lean_object* v___x_1192_; 
v_cs_1187_ = lean_ctor_get(v_n_1178_, 0);
v___x_1188_ = lean_box(0);
v___x_1189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
lean_ctor_set(v___x_1189_, 1, v_b_1179_);
v_sz_1190_ = lean_array_size(v_cs_1187_);
v___x_1191_ = ((size_t)0ULL);
v___x_1192_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13(v_init_1177_, v_cs_1187_, v_sz_1190_, v___x_1191_, v___x_1189_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_);
if (lean_obj_tag(v___x_1192_) == 0)
{
lean_object* v_a_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1207_; 
v_a_1193_ = lean_ctor_get(v___x_1192_, 0);
v_isSharedCheck_1207_ = !lean_is_exclusive(v___x_1192_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1195_ = v___x_1192_;
v_isShared_1196_ = v_isSharedCheck_1207_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_a_1193_);
lean_dec(v___x_1192_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1207_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v_fst_1197_; 
v_fst_1197_ = lean_ctor_get(v_a_1193_, 0);
if (lean_obj_tag(v_fst_1197_) == 0)
{
lean_object* v_snd_1198_; lean_object* v___x_1199_; lean_object* v___x_1201_; 
v_snd_1198_ = lean_ctor_get(v_a_1193_, 1);
lean_inc(v_snd_1198_);
lean_dec(v_a_1193_);
v___x_1199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1199_, 0, v_snd_1198_);
if (v_isShared_1196_ == 0)
{
lean_ctor_set(v___x_1195_, 0, v___x_1199_);
v___x_1201_ = v___x_1195_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v___x_1199_);
v___x_1201_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
return v___x_1201_;
}
}
else
{
lean_object* v_val_1203_; lean_object* v___x_1205_; 
lean_inc_ref(v_fst_1197_);
lean_dec(v_a_1193_);
v_val_1203_ = lean_ctor_get(v_fst_1197_, 0);
lean_inc(v_val_1203_);
lean_dec_ref_known(v_fst_1197_, 1);
if (v_isShared_1196_ == 0)
{
lean_ctor_set(v___x_1195_, 0, v_val_1203_);
v___x_1205_ = v___x_1195_;
goto v_reusejp_1204_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_val_1203_);
v___x_1205_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1204_;
}
v_reusejp_1204_:
{
return v___x_1205_;
}
}
}
}
else
{
lean_object* v_a_1208_; lean_object* v___x_1210_; uint8_t v_isShared_1211_; uint8_t v_isSharedCheck_1215_; 
v_a_1208_ = lean_ctor_get(v___x_1192_, 0);
v_isSharedCheck_1215_ = !lean_is_exclusive(v___x_1192_);
if (v_isSharedCheck_1215_ == 0)
{
v___x_1210_ = v___x_1192_;
v_isShared_1211_ = v_isSharedCheck_1215_;
goto v_resetjp_1209_;
}
else
{
lean_inc(v_a_1208_);
lean_dec(v___x_1192_);
v___x_1210_ = lean_box(0);
v_isShared_1211_ = v_isSharedCheck_1215_;
goto v_resetjp_1209_;
}
v_resetjp_1209_:
{
lean_object* v___x_1213_; 
if (v_isShared_1211_ == 0)
{
v___x_1213_ = v___x_1210_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1214_; 
v_reuseFailAlloc_1214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1214_, 0, v_a_1208_);
v___x_1213_ = v_reuseFailAlloc_1214_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
return v___x_1213_;
}
}
}
}
else
{
lean_object* v_vs_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; size_t v_sz_1219_; size_t v___x_1220_; lean_object* v___x_1221_; 
v_vs_1216_ = lean_ctor_get(v_n_1178_, 0);
v___x_1217_ = lean_box(0);
v___x_1218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1217_);
lean_ctor_set(v___x_1218_, 1, v_b_1179_);
v_sz_1219_ = lean_array_size(v_vs_1216_);
v___x_1220_ = ((size_t)0ULL);
v___x_1221_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__14(v_vs_1216_, v_sz_1219_, v___x_1220_, v___x_1218_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_);
if (lean_obj_tag(v___x_1221_) == 0)
{
lean_object* v_a_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1236_; 
v_a_1222_ = lean_ctor_get(v___x_1221_, 0);
v_isSharedCheck_1236_ = !lean_is_exclusive(v___x_1221_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1224_ = v___x_1221_;
v_isShared_1225_ = v_isSharedCheck_1236_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_a_1222_);
lean_dec(v___x_1221_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1236_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v_fst_1226_; 
v_fst_1226_ = lean_ctor_get(v_a_1222_, 0);
if (lean_obj_tag(v_fst_1226_) == 0)
{
lean_object* v_snd_1227_; lean_object* v___x_1228_; lean_object* v___x_1230_; 
v_snd_1227_ = lean_ctor_get(v_a_1222_, 1);
lean_inc(v_snd_1227_);
lean_dec(v_a_1222_);
v___x_1228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1228_, 0, v_snd_1227_);
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 0, v___x_1228_);
v___x_1230_ = v___x_1224_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v___x_1228_);
v___x_1230_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
return v___x_1230_;
}
}
else
{
lean_object* v_val_1232_; lean_object* v___x_1234_; 
lean_inc_ref(v_fst_1226_);
lean_dec(v_a_1222_);
v_val_1232_ = lean_ctor_get(v_fst_1226_, 0);
lean_inc(v_val_1232_);
lean_dec_ref_known(v_fst_1226_, 1);
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 0, v_val_1232_);
v___x_1234_ = v___x_1224_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_val_1232_);
v___x_1234_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
return v___x_1234_;
}
}
}
}
else
{
lean_object* v_a_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1244_; 
v_a_1237_ = lean_ctor_get(v___x_1221_, 0);
v_isSharedCheck_1244_ = !lean_is_exclusive(v___x_1221_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1239_ = v___x_1221_;
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_a_1237_);
lean_dec(v___x_1221_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v___x_1242_; 
if (v_isShared_1240_ == 0)
{
v___x_1242_ = v___x_1239_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v_a_1237_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13(lean_object* v_init_1245_, lean_object* v_as_1246_, size_t v_sz_1247_, size_t v_i_1248_, lean_object* v_b_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
uint8_t v___x_1257_; 
v___x_1257_ = lean_usize_dec_lt(v_i_1248_, v_sz_1247_);
if (v___x_1257_ == 0)
{
lean_object* v___x_1258_; 
v___x_1258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1258_, 0, v_b_1249_);
return v___x_1258_;
}
else
{
lean_object* v_snd_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1293_; 
v_snd_1259_ = lean_ctor_get(v_b_1249_, 1);
v_isSharedCheck_1293_ = !lean_is_exclusive(v_b_1249_);
if (v_isSharedCheck_1293_ == 0)
{
lean_object* v_unused_1294_; 
v_unused_1294_ = lean_ctor_get(v_b_1249_, 0);
lean_dec(v_unused_1294_);
v___x_1261_ = v_b_1249_;
v_isShared_1262_ = v_isSharedCheck_1293_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_snd_1259_);
lean_dec(v_b_1249_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1293_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v___x_1263_; lean_object* v_a_1264_; lean_object* v___x_1265_; 
v___x_1263_ = lean_box(0);
v_a_1264_ = lean_array_uget_borrowed(v_as_1246_, v_i_1248_);
lean_inc(v_snd_1259_);
v___x_1265_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(v_init_1245_, v_a_1264_, v_snd_1259_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_);
if (lean_obj_tag(v___x_1265_) == 0)
{
lean_object* v_a_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1284_; 
v_a_1266_ = lean_ctor_get(v___x_1265_, 0);
v_isSharedCheck_1284_ = !lean_is_exclusive(v___x_1265_);
if (v_isSharedCheck_1284_ == 0)
{
v___x_1268_ = v___x_1265_;
v_isShared_1269_ = v_isSharedCheck_1284_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_a_1266_);
lean_dec(v___x_1265_);
v___x_1268_ = lean_box(0);
v_isShared_1269_ = v_isSharedCheck_1284_;
goto v_resetjp_1267_;
}
v_resetjp_1267_:
{
if (lean_obj_tag(v_a_1266_) == 0)
{
lean_object* v___x_1270_; lean_object* v___x_1272_; 
v___x_1270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1270_, 0, v_a_1266_);
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 0, v___x_1270_);
v___x_1272_ = v___x_1261_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v___x_1270_);
lean_ctor_set(v_reuseFailAlloc_1276_, 1, v_snd_1259_);
v___x_1272_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
lean_object* v___x_1274_; 
if (v_isShared_1269_ == 0)
{
lean_ctor_set(v___x_1268_, 0, v___x_1272_);
v___x_1274_ = v___x_1268_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v___x_1272_);
v___x_1274_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
return v___x_1274_;
}
}
}
else
{
lean_object* v_a_1277_; lean_object* v___x_1279_; 
lean_del_object(v___x_1268_);
lean_dec(v_snd_1259_);
v_a_1277_ = lean_ctor_get(v_a_1266_, 0);
lean_inc(v_a_1277_);
lean_dec_ref_known(v_a_1266_, 1);
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 1, v_a_1277_);
lean_ctor_set(v___x_1261_, 0, v___x_1263_);
v___x_1279_ = v___x_1261_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v___x_1263_);
lean_ctor_set(v_reuseFailAlloc_1283_, 1, v_a_1277_);
v___x_1279_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
size_t v___x_1280_; size_t v___x_1281_; 
v___x_1280_ = ((size_t)1ULL);
v___x_1281_ = lean_usize_add(v_i_1248_, v___x_1280_);
v_i_1248_ = v___x_1281_;
v_b_1249_ = v___x_1279_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1285_; lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1292_; 
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
v_a_1285_ = lean_ctor_get(v___x_1265_, 0);
v_isSharedCheck_1292_ = !lean_is_exclusive(v___x_1265_);
if (v_isSharedCheck_1292_ == 0)
{
v___x_1287_ = v___x_1265_;
v_isShared_1288_ = v_isSharedCheck_1292_;
goto v_resetjp_1286_;
}
else
{
lean_inc(v_a_1285_);
lean_dec(v___x_1265_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1292_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
lean_object* v___x_1290_; 
if (v_isShared_1288_ == 0)
{
v___x_1290_ = v___x_1287_;
goto v_reusejp_1289_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v_a_1285_);
v___x_1290_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1289_;
}
v_reusejp_1289_:
{
return v___x_1290_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13___boxed(lean_object* v_init_1295_, lean_object* v_as_1296_, lean_object* v_sz_1297_, lean_object* v_i_1298_, lean_object* v_b_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
size_t v_sz_boxed_1307_; size_t v_i_boxed_1308_; lean_object* v_res_1309_; 
v_sz_boxed_1307_ = lean_unbox_usize(v_sz_1297_);
lean_dec(v_sz_1297_);
v_i_boxed_1308_ = lean_unbox_usize(v_i_1298_);
lean_dec(v_i_1298_);
v_res_1309_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10_spec__13(v_init_1295_, v_as_1296_, v_sz_boxed_1307_, v_i_boxed_1308_, v_b_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec_ref(v_as_1296_);
lean_dec_ref(v_init_1295_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10___boxed(lean_object* v_init_1310_, lean_object* v_n_1311_, lean_object* v_b_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
lean_object* v_res_1320_; 
v_res_1320_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(v_init_1310_, v_n_1311_, v_b_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_);
lean_dec(v___y_1318_);
lean_dec_ref(v___y_1317_);
lean_dec(v___y_1316_);
lean_dec_ref(v___y_1315_);
lean_dec(v___y_1314_);
lean_dec_ref(v___y_1313_);
lean_dec_ref(v_n_1311_);
lean_dec_ref(v_init_1310_);
return v_res_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7(lean_object* v_t_1321_, lean_object* v_init_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_){
_start:
{
lean_object* v_root_1330_; lean_object* v_tail_1331_; lean_object* v___x_1332_; 
v_root_1330_ = lean_ctor_get(v_t_1321_, 0);
v_tail_1331_ = lean_ctor_get(v_t_1321_, 1);
lean_inc_ref(v_init_1322_);
v___x_1332_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__10(v_init_1322_, v_root_1330_, v_init_1322_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_);
lean_dec_ref(v_init_1322_);
if (lean_obj_tag(v___x_1332_) == 0)
{
lean_object* v_a_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1369_; 
v_a_1333_ = lean_ctor_get(v___x_1332_, 0);
v_isSharedCheck_1369_ = !lean_is_exclusive(v___x_1332_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1335_ = v___x_1332_;
v_isShared_1336_ = v_isSharedCheck_1369_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_a_1333_);
lean_dec(v___x_1332_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1369_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
if (lean_obj_tag(v_a_1333_) == 0)
{
lean_object* v_a_1337_; lean_object* v___x_1339_; 
v_a_1337_ = lean_ctor_get(v_a_1333_, 0);
lean_inc(v_a_1337_);
lean_dec_ref_known(v_a_1333_, 1);
if (v_isShared_1336_ == 0)
{
lean_ctor_set(v___x_1335_, 0, v_a_1337_);
v___x_1339_ = v___x_1335_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v_a_1337_);
v___x_1339_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
return v___x_1339_;
}
}
else
{
lean_object* v_a_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; size_t v_sz_1344_; size_t v___x_1345_; lean_object* v___x_1346_; 
lean_del_object(v___x_1335_);
v_a_1341_ = lean_ctor_get(v_a_1333_, 0);
lean_inc(v_a_1341_);
lean_dec_ref_known(v_a_1333_, 1);
v___x_1342_ = lean_box(0);
v___x_1343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1343_, 0, v___x_1342_);
lean_ctor_set(v___x_1343_, 1, v_a_1341_);
v_sz_1344_ = lean_array_size(v_tail_1331_);
v___x_1345_ = ((size_t)0ULL);
v___x_1346_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11(v_tail_1331_, v_sz_1344_, v___x_1345_, v___x_1343_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_);
if (lean_obj_tag(v___x_1346_) == 0)
{
lean_object* v_a_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1360_; 
v_a_1347_ = lean_ctor_get(v___x_1346_, 0);
v_isSharedCheck_1360_ = !lean_is_exclusive(v___x_1346_);
if (v_isSharedCheck_1360_ == 0)
{
v___x_1349_ = v___x_1346_;
v_isShared_1350_ = v_isSharedCheck_1360_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_a_1347_);
lean_dec(v___x_1346_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1360_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v_fst_1351_; 
v_fst_1351_ = lean_ctor_get(v_a_1347_, 0);
if (lean_obj_tag(v_fst_1351_) == 0)
{
lean_object* v_snd_1352_; lean_object* v___x_1354_; 
v_snd_1352_ = lean_ctor_get(v_a_1347_, 1);
lean_inc(v_snd_1352_);
lean_dec(v_a_1347_);
if (v_isShared_1350_ == 0)
{
lean_ctor_set(v___x_1349_, 0, v_snd_1352_);
v___x_1354_ = v___x_1349_;
goto v_reusejp_1353_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v_snd_1352_);
v___x_1354_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1353_;
}
v_reusejp_1353_:
{
return v___x_1354_;
}
}
else
{
lean_object* v_val_1356_; lean_object* v___x_1358_; 
lean_inc_ref(v_fst_1351_);
lean_dec(v_a_1347_);
v_val_1356_ = lean_ctor_get(v_fst_1351_, 0);
lean_inc(v_val_1356_);
lean_dec_ref_known(v_fst_1351_, 1);
if (v_isShared_1350_ == 0)
{
lean_ctor_set(v___x_1349_, 0, v_val_1356_);
v___x_1358_ = v___x_1349_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v_val_1356_);
v___x_1358_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
return v___x_1358_;
}
}
}
}
else
{
lean_object* v_a_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1368_; 
v_a_1361_ = lean_ctor_get(v___x_1346_, 0);
v_isSharedCheck_1368_ = !lean_is_exclusive(v___x_1346_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1363_ = v___x_1346_;
v_isShared_1364_ = v_isSharedCheck_1368_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_a_1361_);
lean_dec(v___x_1346_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1368_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v___x_1366_; 
if (v_isShared_1364_ == 0)
{
v___x_1366_ = v___x_1363_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v_a_1361_);
v___x_1366_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
return v___x_1366_;
}
}
}
}
}
}
else
{
lean_object* v_a_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1377_; 
v_a_1370_ = lean_ctor_get(v___x_1332_, 0);
v_isSharedCheck_1377_ = !lean_is_exclusive(v___x_1332_);
if (v_isSharedCheck_1377_ == 0)
{
v___x_1372_ = v___x_1332_;
v_isShared_1373_ = v_isSharedCheck_1377_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_a_1370_);
lean_dec(v___x_1332_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1377_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1375_; 
if (v_isShared_1373_ == 0)
{
v___x_1375_ = v___x_1372_;
goto v_reusejp_1374_;
}
else
{
lean_object* v_reuseFailAlloc_1376_; 
v_reuseFailAlloc_1376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1376_, 0, v_a_1370_);
v___x_1375_ = v_reuseFailAlloc_1376_;
goto v_reusejp_1374_;
}
v_reusejp_1374_:
{
return v___x_1375_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7___boxed(lean_object* v_t_1378_, lean_object* v_init_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_){
_start:
{
lean_object* v_res_1387_; 
v_res_1387_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7(v_t_1378_, v_init_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_);
lean_dec(v___y_1385_);
lean_dec_ref(v___y_1384_);
lean_dec(v___y_1383_);
lean_dec_ref(v___y_1382_);
lean_dec(v___y_1381_);
lean_dec_ref(v___y_1380_);
lean_dec_ref(v_t_1378_);
return v_res_1387_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0(lean_object* v_todo_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_){
_start:
{
lean_object* v_lctx_1396_; lean_object* v_decls_1397_; lean_object* v___x_1398_; 
v_lctx_1396_ = lean_ctor_get(v___y_1391_, 2);
v_decls_1397_ = lean_ctor_get(v_lctx_1396_, 1);
v___x_1398_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7(v_decls_1397_, v_todo_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_);
if (lean_obj_tag(v___x_1398_) == 0)
{
lean_object* v___x_1400_; uint8_t v_isShared_1401_; uint8_t v_isSharedCheck_1406_; 
v_isSharedCheck_1406_ = !lean_is_exclusive(v___x_1398_);
if (v_isSharedCheck_1406_ == 0)
{
lean_object* v_unused_1407_; 
v_unused_1407_ = lean_ctor_get(v___x_1398_, 0);
lean_dec(v_unused_1407_);
v___x_1400_ = v___x_1398_;
v_isShared_1401_ = v_isSharedCheck_1406_;
goto v_resetjp_1399_;
}
else
{
lean_dec(v___x_1398_);
v___x_1400_ = lean_box(0);
v_isShared_1401_ = v_isSharedCheck_1406_;
goto v_resetjp_1399_;
}
v_resetjp_1399_:
{
lean_object* v___x_1402_; lean_object* v___x_1404_; 
v___x_1402_ = lean_box(0);
if (v_isShared_1401_ == 0)
{
lean_ctor_set(v___x_1400_, 0, v___x_1402_);
v___x_1404_ = v___x_1400_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v___x_1402_);
v___x_1404_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
return v___x_1404_;
}
}
}
else
{
lean_object* v_a_1408_; lean_object* v___x_1410_; uint8_t v_isShared_1411_; uint8_t v_isSharedCheck_1415_; 
v_a_1408_ = lean_ctor_get(v___x_1398_, 0);
v_isSharedCheck_1415_ = !lean_is_exclusive(v___x_1398_);
if (v_isSharedCheck_1415_ == 0)
{
v___x_1410_ = v___x_1398_;
v_isShared_1411_ = v_isSharedCheck_1415_;
goto v_resetjp_1409_;
}
else
{
lean_inc(v_a_1408_);
lean_dec(v___x_1398_);
v___x_1410_ = lean_box(0);
v_isShared_1411_ = v_isSharedCheck_1415_;
goto v_resetjp_1409_;
}
v_resetjp_1409_:
{
lean_object* v___x_1413_; 
if (v_isShared_1411_ == 0)
{
v___x_1413_ = v___x_1410_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v_a_1408_);
v___x_1413_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
return v___x_1413_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0___boxed(lean_object* v_todo_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_){
_start:
{
lean_object* v_res_1424_; 
v_res_1424_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0(v_todo_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_);
lean_dec(v___y_1422_);
lean_dec_ref(v___y_1421_);
lean_dec(v___y_1420_);
lean_dec_ref(v___y_1419_);
lean_dec(v___y_1418_);
lean_dec_ref(v___y_1417_);
return v_res_1424_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0(void){
_start:
{
lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1425_ = lean_box(0);
v___x_1426_ = lean_unsigned_to_nat(16u);
v___x_1427_ = lean_mk_array(v___x_1426_, v___x_1425_);
return v___x_1427_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1(void){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v_todo_1430_; 
v___x_1428_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__0);
v___x_1429_ = lean_unsigned_to_nat(0u);
v_todo_1430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_todo_1430_, 0, v___x_1429_);
lean_ctor_set(v_todo_1430_, 1, v___x_1428_);
return v_todo_1430_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2(void){
_start:
{
lean_object* v_todo_1431_; lean_object* v___f_1432_; 
v_todo_1431_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__1);
v___f_1432_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1432_, 0, v_todo_1431_);
return v___f_1432_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty(lean_object* v_g_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_){
_start:
{
lean_object* v___f_1441_; lean_object* v___x_1442_; 
v___f_1441_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___closed__2);
v___x_1442_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_g_1433_, v___f_1441_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty___boxed(lean_object* v_g_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_){
_start:
{
lean_object* v_res_1451_; 
v_res_1451_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty(v_g_1443_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_, v_a_1449_);
lean_dec(v_a_1449_);
lean_dec_ref(v_a_1448_);
lean_dec(v_a_1447_);
lean_dec_ref(v_a_1446_);
lean_dec(v_a_1445_);
lean_dec_ref(v_a_1444_);
return v_res_1451_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0(lean_object* v_00_u03b2_1452_, lean_object* v_m_1453_, lean_object* v_a_1454_){
_start:
{
uint8_t v___x_1455_; 
v___x_1455_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___redArg(v_m_1453_, v_a_1454_);
return v___x_1455_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0___boxed(lean_object* v_00_u03b2_1456_, lean_object* v_m_1457_, lean_object* v_a_1458_){
_start:
{
uint8_t v_res_1459_; lean_object* v_r_1460_; 
v_res_1459_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0(v_00_u03b2_1456_, v_m_1457_, v_a_1458_);
lean_dec(v_a_1458_);
lean_dec_ref(v_m_1457_);
v_r_1460_ = lean_box(v_res_1459_);
return v_r_1460_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5(lean_object* v_00_u03b2_1461_, lean_object* v_m_1462_, lean_object* v_a_1463_){
_start:
{
lean_object* v___x_1464_; 
v___x_1464_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___redArg(v_m_1462_, v_a_1463_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5___boxed(lean_object* v_00_u03b2_1465_, lean_object* v_m_1466_, lean_object* v_a_1467_){
_start:
{
lean_object* v_res_1468_; 
v_res_1468_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5(v_00_u03b2_1465_, v_m_1466_, v_a_1467_);
lean_dec(v_a_1467_);
return v_res_1468_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6(lean_object* v_00_u03b2_1469_, lean_object* v_m_1470_, lean_object* v_a_1471_, lean_object* v_b_1472_){
_start:
{
lean_object* v___x_1473_; 
v___x_1473_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6___redArg(v_m_1470_, v_a_1471_, v_b_1472_);
return v___x_1473_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0(lean_object* v_00_u03b2_1474_, lean_object* v_a_1475_, lean_object* v_x_1476_){
_start:
{
uint8_t v___x_1477_; 
v___x_1477_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___redArg(v_a_1475_, v_x_1476_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1478_, lean_object* v_a_1479_, lean_object* v_x_1480_){
_start:
{
uint8_t v_res_1481_; lean_object* v_r_1482_; 
v_res_1481_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__0_spec__0(v_00_u03b2_1478_, v_a_1479_, v_x_1480_);
lean_dec(v_x_1480_);
lean_dec(v_a_1479_);
v_r_1482_ = lean_box(v_res_1481_);
return v_r_1482_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6(lean_object* v_00_u03b2_1483_, lean_object* v_a_1484_, lean_object* v_x_1485_){
_start:
{
lean_object* v___x_1486_; 
v___x_1486_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___redArg(v_a_1484_, v_x_1485_);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6___boxed(lean_object* v_00_u03b2_1487_, lean_object* v_a_1488_, lean_object* v_x_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__5_spec__6(v_00_u03b2_1487_, v_a_1488_, v_x_1489_);
lean_dec(v_a_1488_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8(lean_object* v_00_u03b2_1491_, lean_object* v_data_1492_){
_start:
{
lean_object* v___x_1493_; 
v___x_1493_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8___redArg(v_data_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10(lean_object* v_00_u03b2_1494_, lean_object* v_i_1495_, lean_object* v_source_1496_, lean_object* v_target_1497_){
_start:
{
lean_object* v___x_1498_; 
v___x_1498_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10___redArg(v_i_1495_, v_source_1496_, v_target_1497_);
return v___x_1498_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12(lean_object* v_00_u03b2_1499_, lean_object* v_x_1500_, lean_object* v_x_1501_){
_start:
{
lean_object* v___x_1502_; 
v___x_1502_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__6_spec__8_spec__10_spec__12___redArg(v_x_1500_, v_x_1501_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0(lean_object* v_x_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_){
_start:
{
lean_object* v___x_1516_; lean_object* v___x_1517_; 
v___x_1516_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___closed__0));
v___x_1517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1516_);
return v___x_1517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0___boxed(lean_object* v_x_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_){
_start:
{
lean_object* v_res_1529_; 
v_res_1529_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___lam__0(v_x_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_);
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
lean_dec(v___y_1525_);
lean_dec_ref(v___y_1524_);
lean_dec(v___y_1523_);
lean_dec_ref(v___y_1522_);
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
lean_dec_ref(v_x_1518_);
return v_res_1529_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0(size_t v_sz_1530_, size_t v_i_1531_, lean_object* v_bs_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_){
_start:
{
uint8_t v___x_1543_; 
v___x_1543_ = lean_usize_dec_lt(v_i_1531_, v_sz_1530_);
if (v___x_1543_ == 0)
{
lean_object* v___x_1544_; 
v___x_1544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1544_, 0, v_bs_1532_);
return v___x_1544_;
}
else
{
lean_object* v_v_1545_; lean_object* v_type_1546_; lean_object* v___x_1547_; lean_object* v_bs_x27_1548_; lean_object* v___x_1549_; 
v_v_1545_ = lean_array_uget(v_bs_1532_, v_i_1531_);
v_type_1546_ = lean_ctor_get(v_v_1545_, 1);
v___x_1547_ = lean_unsigned_to_nat(0u);
v_bs_x27_1548_ = lean_array_uset(v_bs_1532_, v_i_1531_, v___x_1547_);
lean_inc(v___y_1541_);
lean_inc_ref(v___y_1540_);
lean_inc(v___y_1539_);
lean_inc_ref(v___y_1538_);
lean_inc(v___y_1537_);
lean_inc_ref(v___y_1536_);
lean_inc(v___y_1535_);
lean_inc_ref(v___y_1534_);
lean_inc(v___y_1533_);
lean_inc_ref(v_type_1546_);
v___x_1549_ = lean_sym_simp(v_type_1546_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
if (lean_obj_tag(v___x_1549_) == 0)
{
lean_object* v_a_1550_; lean_object* v___x_1551_; 
v_a_1550_ = lean_ctor_get(v___x_1549_, 0);
lean_inc(v_a_1550_);
lean_dec_ref_known(v___x_1549_, 1);
v___x_1551_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_v_1545_, v_a_1550_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
if (lean_obj_tag(v___x_1551_) == 0)
{
lean_object* v_a_1552_; size_t v___x_1553_; size_t v___x_1554_; lean_object* v___x_1555_; 
v_a_1552_ = lean_ctor_get(v___x_1551_, 0);
lean_inc(v_a_1552_);
lean_dec_ref_known(v___x_1551_, 1);
v___x_1553_ = ((size_t)1ULL);
v___x_1554_ = lean_usize_add(v_i_1531_, v___x_1553_);
v___x_1555_ = lean_array_uset(v_bs_x27_1548_, v_i_1531_, v_a_1552_);
v_i_1531_ = v___x_1554_;
v_bs_1532_ = v___x_1555_;
goto _start;
}
else
{
lean_object* v_a_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1564_; 
lean_dec_ref(v_bs_x27_1548_);
v_a_1557_ = lean_ctor_get(v___x_1551_, 0);
v_isSharedCheck_1564_ = !lean_is_exclusive(v___x_1551_);
if (v_isSharedCheck_1564_ == 0)
{
v___x_1559_ = v___x_1551_;
v_isShared_1560_ = v_isSharedCheck_1564_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_a_1557_);
lean_dec(v___x_1551_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1564_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v___x_1562_; 
if (v_isShared_1560_ == 0)
{
v___x_1562_ = v___x_1559_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v_a_1557_);
v___x_1562_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1561_;
}
v_reusejp_1561_:
{
return v___x_1562_;
}
}
}
}
else
{
lean_object* v_a_1565_; lean_object* v___x_1567_; uint8_t v_isShared_1568_; uint8_t v_isSharedCheck_1572_; 
lean_dec_ref(v_bs_x27_1548_);
lean_dec(v_v_1545_);
v_a_1565_ = lean_ctor_get(v___x_1549_, 0);
v_isSharedCheck_1572_ = !lean_is_exclusive(v___x_1549_);
if (v_isSharedCheck_1572_ == 0)
{
v___x_1567_ = v___x_1549_;
v_isShared_1568_ = v_isSharedCheck_1572_;
goto v_resetjp_1566_;
}
else
{
lean_inc(v_a_1565_);
lean_dec(v___x_1549_);
v___x_1567_ = lean_box(0);
v_isShared_1568_ = v_isSharedCheck_1572_;
goto v_resetjp_1566_;
}
v_resetjp_1566_:
{
lean_object* v___x_1570_; 
if (v_isShared_1568_ == 0)
{
v___x_1570_ = v___x_1567_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1571_; 
v_reuseFailAlloc_1571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1571_, 0, v_a_1565_);
v___x_1570_ = v_reuseFailAlloc_1571_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
return v___x_1570_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0___boxed(lean_object* v_sz_1573_, lean_object* v_i_1574_, lean_object* v_bs_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_){
_start:
{
size_t v_sz_boxed_1586_; size_t v_i_boxed_1587_; lean_object* v_res_1588_; 
v_sz_boxed_1586_ = lean_unbox_usize(v_sz_1573_);
lean_dec(v_sz_1573_);
v_i_boxed_1587_ = lean_unbox_usize(v_i_1574_);
lean_dec(v_i_1574_);
v_res_1588_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0(v_sz_boxed_1586_, v_i_boxed_1587_, v_bs_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
lean_dec(v___y_1584_);
lean_dec_ref(v___y_1583_);
lean_dec(v___y_1582_);
lean_dec_ref(v___y_1581_);
lean_dec(v___y_1580_);
lean_dec_ref(v___y_1579_);
lean_dec(v___y_1578_);
lean_dec_ref(v___y_1577_);
lean_dec(v___y_1576_);
return v_res_1588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf(lean_object* v_hyps_1596_, lean_object* v_cfg_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_){
_start:
{
lean_object* v_config_1605_; lean_object* v_maxSteps_1606_; size_t v_sz_1607_; lean_object* v_methods_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; 
v_config_1605_ = lean_ctor_get(v_cfg_1597_, 5);
v_maxSteps_1606_ = lean_ctor_get(v_config_1605_, 1);
v_sz_1607_ = lean_array_size(v_hyps_1596_);
v_methods_1608_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___closed__2));
v___x_1609_ = lean_box_usize(v_sz_1607_);
v___x_1610_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed__const__1));
v___x_1611_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf_spec__0___boxed), 13, 3);
lean_closure_set(v___x_1611_, 0, v___x_1609_);
lean_closure_set(v___x_1611_, 1, v___x_1610_);
lean_closure_set(v___x_1611_, 2, v_hyps_1596_);
v___x_1612_ = lean_unsigned_to_nat(2u);
lean_inc(v_maxSteps_1606_);
v___x_1613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1613_, 0, v_maxSteps_1606_);
lean_ctor_set(v___x_1613_, 1, v___x_1612_);
v___x_1614_ = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_1611_, v_methods_1608_, v___x_1613_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_, v_a_1602_, v_a_1603_);
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf___boxed(lean_object* v_hyps_1615_, lean_object* v_cfg_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_){
_start:
{
lean_object* v_res_1624_; 
v_res_1624_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf(v_hyps_1615_, v_cfg_1616_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_);
lean_dec(v_a_1622_);
lean_dec_ref(v_a_1621_);
lean_dec(v_a_1620_);
lean_dec_ref(v_a_1619_);
lean_dec(v_a_1618_);
lean_dec_ref(v_a_1617_);
lean_dec_ref(v_cfg_1616_);
return v_res_1624_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4(void){
_start:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; 
v___x_1632_ = lean_box(0);
v___x_1633_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__3));
v___x_1634_ = l_Lean_mkConst(v___x_1633_, v___x_1632_);
return v___x_1634_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7(void){
_start:
{
lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1639_ = lean_box(0);
v___x_1640_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__6));
v___x_1641_ = l_Lean_mkConst(v___x_1640_, v___x_1639_);
return v___x_1641_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne(lean_object* v_worklist_1642_, lean_object* v_acc_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_){
_start:
{
if (lean_obj_tag(v_worklist_1642_) == 0)
{
lean_object* v___x_1651_; 
v___x_1651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1651_, 0, v_acc_1643_);
return v___x_1651_;
}
else
{
lean_object* v_head_1652_; lean_object* v_tail_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1711_; 
v_head_1652_ = lean_ctor_get(v_worklist_1642_, 0);
v_tail_1653_ = lean_ctor_get(v_worklist_1642_, 1);
v_isSharedCheck_1711_ = !lean_is_exclusive(v_worklist_1642_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1655_ = v_worklist_1642_;
v_isShared_1656_ = v_isSharedCheck_1711_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_tail_1653_);
lean_inc(v_head_1652_);
lean_dec(v_worklist_1642_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1711_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___y_1658_; lean_object* v___y_1659_; lean_object* v___y_1660_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v___y_1663_; lean_object* v_name_1666_; lean_object* v_type_1667_; lean_object* v_value_1668_; lean_object* v_source_1669_; lean_object* v___x_1670_; 
v_name_1666_ = lean_ctor_get(v_head_1652_, 0);
v_type_1667_ = lean_ctor_get(v_head_1652_, 1);
v_value_1668_ = lean_ctor_get(v_head_1652_, 2);
v_source_1669_ = lean_ctor_get(v_head_1652_, 3);
lean_inc_ref(v_type_1667_);
v___x_1670_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_type_1667_, v_a_1647_);
if (lean_obj_tag(v___x_1670_) == 0)
{
lean_object* v_a_1671_; lean_object* v___x_1672_; uint8_t v___x_1673_; 
v_a_1671_ = lean_ctor_get(v___x_1670_, 0);
lean_inc(v_a_1671_);
lean_dec_ref_known(v___x_1670_, 1);
v___x_1672_ = l_Lean_Expr_cleanupAnnotations(v_a_1671_);
lean_dec(v_a_1671_);
v___x_1673_ = l_Lean_Expr_isApp(v___x_1672_);
if (v___x_1673_ == 0)
{
lean_dec_ref(v___x_1672_);
lean_del_object(v___x_1655_);
v___y_1658_ = v_a_1644_;
v___y_1659_ = v_a_1645_;
v___y_1660_ = v_a_1646_;
v___y_1661_ = v_a_1647_;
v___y_1662_ = v_a_1648_;
v___y_1663_ = v_a_1649_;
goto v___jp_1657_;
}
else
{
lean_object* v___x_1674_; uint8_t v___x_1675_; 
v___x_1674_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1672_);
v___x_1675_ = l_Lean_Expr_isApp(v___x_1674_);
if (v___x_1675_ == 0)
{
lean_dec_ref(v___x_1674_);
lean_dec_ref(v___x_1672_);
lean_del_object(v___x_1655_);
v___y_1658_ = v_a_1644_;
v___y_1659_ = v_a_1645_;
v___y_1660_ = v_a_1646_;
v___y_1661_ = v_a_1647_;
v___y_1662_ = v_a_1648_;
v___y_1663_ = v_a_1649_;
goto v___jp_1657_;
}
else
{
lean_object* v___x_1676_; lean_object* v___x_1677_; uint8_t v___x_1678_; 
v___x_1676_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1674_);
v___x_1677_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1));
v___x_1678_ = l_Lean_Expr_isConstOf(v___x_1676_, v___x_1677_);
lean_dec_ref(v___x_1676_);
if (v___x_1678_ == 0)
{
lean_dec_ref(v___x_1674_);
lean_dec_ref(v___x_1672_);
lean_del_object(v___x_1655_);
v___y_1658_ = v_a_1644_;
v___y_1659_ = v_a_1645_;
v___y_1660_ = v_a_1646_;
v___y_1661_ = v_a_1647_;
v___y_1662_ = v_a_1648_;
v___y_1663_ = v_a_1649_;
goto v___jp_1657_;
}
else
{
lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1698_; 
lean_inc(v_source_1669_);
lean_inc_ref(v_value_1668_);
lean_inc(v_name_1666_);
v_isSharedCheck_1698_ = !lean_is_exclusive(v_head_1652_);
if (v_isSharedCheck_1698_ == 0)
{
lean_object* v_unused_1699_; lean_object* v_unused_1700_; lean_object* v_unused_1701_; lean_object* v_unused_1702_; 
v_unused_1699_ = lean_ctor_get(v_head_1652_, 3);
lean_dec(v_unused_1699_);
v_unused_1700_ = lean_ctor_get(v_head_1652_, 2);
lean_dec(v_unused_1700_);
v_unused_1701_ = lean_ctor_get(v_head_1652_, 1);
lean_dec(v_unused_1701_);
v_unused_1702_ = lean_ctor_get(v_head_1652_, 0);
lean_dec(v_unused_1702_);
v___x_1680_ = v_head_1652_;
v_isShared_1681_ = v_isSharedCheck_1698_;
goto v_resetjp_1679_;
}
else
{
lean_dec(v_head_1652_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1698_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v_arg_1682_; lean_object* v_arg_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1688_; 
v_arg_1682_ = lean_ctor_get(v___x_1672_, 1);
lean_inc_ref_n(v_arg_1682_, 2);
lean_dec_ref(v___x_1672_);
v_arg_1683_ = lean_ctor_get(v___x_1674_, 1);
lean_inc_ref_n(v_arg_1683_, 3);
lean_dec_ref(v___x_1674_);
v___x_1684_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__4);
lean_inc_ref(v_value_1668_);
v___x_1685_ = l_Lean_mkApp3(v___x_1684_, v_arg_1683_, v_arg_1682_, v_value_1668_);
v___x_1686_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1686_, 0, v_source_1669_);
lean_inc_ref(v___x_1686_);
lean_inc(v_name_1666_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 3, v___x_1686_);
lean_ctor_set(v___x_1680_, 2, v___x_1685_);
lean_ctor_set(v___x_1680_, 1, v_arg_1683_);
v___x_1688_ = v___x_1680_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v_name_1666_);
lean_ctor_set(v_reuseFailAlloc_1697_, 1, v_arg_1683_);
lean_ctor_set(v_reuseFailAlloc_1697_, 2, v___x_1685_);
lean_ctor_set(v_reuseFailAlloc_1697_, 3, v___x_1686_);
v___x_1688_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1693_; 
v___x_1689_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__7);
lean_inc_ref(v_arg_1682_);
v___x_1690_ = l_Lean_mkApp3(v___x_1689_, v_arg_1683_, v_arg_1682_, v_value_1668_);
v___x_1691_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1691_, 0, v_name_1666_);
lean_ctor_set(v___x_1691_, 1, v_arg_1682_);
lean_ctor_set(v___x_1691_, 2, v___x_1690_);
lean_ctor_set(v___x_1691_, 3, v___x_1686_);
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 0, v___x_1691_);
v___x_1693_ = v___x_1655_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v___x_1691_);
lean_ctor_set(v_reuseFailAlloc_1696_, 1, v_tail_1653_);
v___x_1693_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
lean_object* v___x_1694_; 
v___x_1694_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1694_, 0, v___x_1688_);
lean_ctor_set(v___x_1694_, 1, v___x_1693_);
v_worklist_1642_ = v___x_1694_;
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
lean_object* v_a_1703_; lean_object* v___x_1705_; uint8_t v_isShared_1706_; uint8_t v_isSharedCheck_1710_; 
lean_del_object(v___x_1655_);
lean_dec(v_tail_1653_);
lean_dec(v_head_1652_);
lean_dec_ref(v_acc_1643_);
v_a_1703_ = lean_ctor_get(v___x_1670_, 0);
v_isSharedCheck_1710_ = !lean_is_exclusive(v___x_1670_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1705_ = v___x_1670_;
v_isShared_1706_ = v_isSharedCheck_1710_;
goto v_resetjp_1704_;
}
else
{
lean_inc(v_a_1703_);
lean_dec(v___x_1670_);
v___x_1705_ = lean_box(0);
v_isShared_1706_ = v_isSharedCheck_1710_;
goto v_resetjp_1704_;
}
v_resetjp_1704_:
{
lean_object* v___x_1708_; 
if (v_isShared_1706_ == 0)
{
v___x_1708_ = v___x_1705_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v_a_1703_);
v___x_1708_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
return v___x_1708_;
}
}
}
v___jp_1657_:
{
lean_object* v___x_1664_; 
v___x_1664_ = lean_array_push(v_acc_1643_, v_head_1652_);
v_worklist_1642_ = v_tail_1653_;
v_acc_1643_ = v___x_1664_;
v_a_1644_ = v___y_1658_;
v_a_1645_ = v___y_1659_;
v_a_1646_ = v___y_1660_;
v_a_1647_ = v___y_1661_;
v_a_1648_ = v___y_1662_;
v_a_1649_ = v___y_1663_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___boxed(lean_object* v_worklist_1712_, lean_object* v_acc_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_){
_start:
{
lean_object* v_res_1721_; 
v_res_1721_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne(v_worklist_1712_, v_acc_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_);
lean_dec(v_a_1719_);
lean_dec_ref(v_a_1718_);
lean_dec(v_a_1717_);
lean_dec_ref(v_a_1716_);
lean_dec(v_a_1715_);
lean_dec_ref(v_a_1714_);
return v_res_1721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0(lean_object* v_as_1724_, size_t v_i_1725_, size_t v_stop_1726_, lean_object* v_b_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_){
_start:
{
uint8_t v___x_1735_; 
v___x_1735_ = lean_usize_dec_eq(v_i_1725_, v_stop_1726_);
if (v___x_1735_ == 0)
{
lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1736_ = lean_array_uget_borrowed(v_as_1724_, v_i_1725_);
v___x_1737_ = lean_box(0);
lean_inc(v___x_1736_);
v___x_1738_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1738_, 0, v___x_1736_);
lean_ctor_set(v___x_1738_, 1, v___x_1737_);
v___x_1739_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___closed__0));
v___x_1740_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne(v___x_1738_, v___x_1739_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_);
if (lean_obj_tag(v___x_1740_) == 0)
{
lean_object* v_a_1741_; lean_object* v___x_1742_; size_t v___x_1743_; size_t v___x_1744_; 
v_a_1741_ = lean_ctor_get(v___x_1740_, 0);
lean_inc(v_a_1741_);
lean_dec_ref_known(v___x_1740_, 1);
v___x_1742_ = l_Array_append___redArg(v_b_1727_, v_a_1741_);
lean_dec(v_a_1741_);
v___x_1743_ = ((size_t)1ULL);
v___x_1744_ = lean_usize_add(v_i_1725_, v___x_1743_);
v_i_1725_ = v___x_1744_;
v_b_1727_ = v___x_1742_;
goto _start;
}
else
{
lean_dec_ref(v_b_1727_);
return v___x_1740_;
}
}
else
{
lean_object* v___x_1746_; 
v___x_1746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1746_, 0, v_b_1727_);
return v___x_1746_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0___boxed(lean_object* v_as_1747_, lean_object* v_i_1748_, lean_object* v_stop_1749_, lean_object* v_b_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_){
_start:
{
size_t v_i_boxed_1758_; size_t v_stop_boxed_1759_; lean_object* v_res_1760_; 
v_i_boxed_1758_ = lean_unbox_usize(v_i_1748_);
lean_dec(v_i_1748_);
v_stop_boxed_1759_ = lean_unbox_usize(v_stop_1749_);
lean_dec(v_stop_1749_);
v_res_1760_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0(v_as_1747_, v_i_boxed_1758_, v_stop_boxed_1759_, v_b_1750_, v___y_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_);
lean_dec(v___y_1756_);
lean_dec_ref(v___y_1755_);
lean_dec(v___y_1754_);
lean_dec_ref(v___y_1753_);
lean_dec(v___y_1752_);
lean_dec_ref(v___y_1751_);
lean_dec_ref(v_as_1747_);
return v_res_1760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten(lean_object* v_hyps_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_){
_start:
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; uint8_t v___x_1774_; 
v___x_1771_ = lean_unsigned_to_nat(0u);
v___x_1772_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___closed__0));
v___x_1773_ = lean_array_get_size(v_hyps_1763_);
v___x_1774_ = lean_nat_dec_lt(v___x_1771_, v___x_1773_);
if (v___x_1774_ == 0)
{
lean_object* v___x_1775_; 
v___x_1775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1772_);
return v___x_1775_;
}
else
{
size_t v___x_1776_; size_t v___x_1777_; lean_object* v___x_1778_; 
v___x_1776_ = ((size_t)0ULL);
v___x_1777_ = lean_usize_of_nat(v___x_1773_);
v___x_1778_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_spec__0(v_hyps_1763_, v___x_1776_, v___x_1777_, v___x_1772_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_, v_a_1769_);
return v___x_1778_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten___boxed(lean_object* v_hyps_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_){
_start:
{
lean_object* v_res_1787_; 
v_res_1787_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten(v_hyps_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_1784_, v_a_1785_);
lean_dec(v_a_1785_);
lean_dec_ref(v_a_1784_);
lean_dec(v_a_1783_);
lean_dec_ref(v_a_1782_);
lean_dec(v_a_1781_);
lean_dec_ref(v_a_1780_);
lean_dec_ref(v_hyps_1779_);
return v_res_1787_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall(lean_object* v_hyp_1792_, lean_object* v_cfg_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_){
_start:
{
lean_object* v_config_1801_; lean_object* v_maxSteps_1802_; lean_object* v_type_1803_; lean_object* v___x_1804_; lean_object* v_cfg_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; 
v_config_1801_ = lean_ctor_get(v_cfg_1793_, 5);
v_maxSteps_1802_ = lean_ctor_get(v_config_1801_, 1);
v_type_1803_ = lean_ctor_get(v_hyp_1792_, 1);
v___x_1804_ = lean_unsigned_to_nat(2u);
lean_inc(v_maxSteps_1802_);
v_cfg_1805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cfg_1805_, 0, v_maxSteps_1802_);
lean_ctor_set(v_cfg_1805_, 1, v___x_1804_);
v___x_1806_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___closed__1));
lean_inc_ref(v_type_1803_);
v___x_1807_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_1807_, 0, v_type_1803_);
v___x_1808_ = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_1807_, v___x_1806_, v_cfg_1805_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_);
if (lean_obj_tag(v___x_1808_) == 0)
{
lean_object* v_a_1809_; lean_object* v___x_1810_; 
v_a_1809_ = lean_ctor_get(v___x_1808_, 0);
lean_inc(v_a_1809_);
lean_dec_ref_known(v___x_1808_, 1);
v___x_1810_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_1792_, v_a_1809_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_);
return v___x_1810_;
}
else
{
lean_object* v_a_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1818_; 
lean_dec_ref(v_hyp_1792_);
v_a_1811_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1818_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1813_ = v___x_1808_;
v_isShared_1814_ = v_isSharedCheck_1818_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_a_1811_);
lean_dec(v___x_1808_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1818_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v___x_1816_; 
if (v_isShared_1814_ == 0)
{
v___x_1816_ = v___x_1813_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v_a_1811_);
v___x_1816_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
return v___x_1816_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall___boxed(lean_object* v_hyp_1819_, lean_object* v_cfg_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_){
_start:
{
lean_object* v_res_1828_; 
v_res_1828_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall(v_hyp_1819_, v_cfg_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_, v_a_1825_, v_a_1826_);
lean_dec(v_a_1826_);
lean_dec_ref(v_a_1825_);
lean_dec(v_a_1824_);
lean_dec_ref(v_a_1823_);
lean_dec(v_a_1822_);
lean_dec_ref(v_a_1821_);
lean_dec_ref(v_cfg_1820_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip(lean_object* v_sk_1829_){
_start:
{
lean_object* v_skFnDecls_1830_; lean_object* v_skFnValues_1831_; lean_object* v_skHypDecls_1832_; lean_object* v_skHypProofs_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; 
v_skFnDecls_1830_ = lean_ctor_get(v_sk_1829_, 0);
v_skFnValues_1831_ = lean_ctor_get(v_sk_1829_, 1);
v_skHypDecls_1832_ = lean_ctor_get(v_sk_1829_, 2);
v_skHypProofs_1833_ = lean_ctor_get(v_sk_1829_, 3);
v___x_1834_ = l_Array_zip___redArg(v_skHypDecls_1832_, v_skHypProofs_1833_);
v___x_1835_ = l_Array_zip___redArg(v_skFnValues_1831_, v___x_1834_);
lean_dec_ref(v___x_1834_);
v___x_1836_ = l_Array_zip___redArg(v_skFnDecls_1830_, v___x_1835_);
lean_dec_ref(v___x_1835_);
return v___x_1836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip___boxed(lean_object* v_sk_1837_){
_start:
{
lean_object* v_res_1838_; 
v_res_1838_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip(v_sk_1837_);
lean_dec_ref(v_sk_1837_);
return v_res_1838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg(lean_object* v_f_1840_, lean_object* v_a_1841_){
_start:
{
lean_object* v_universalFVars_1843_; lean_object* v___f_1844_; uint8_t v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; 
v_universalFVars_1843_ = lean_ctor_get(v_a_1841_, 0);
v___f_1844_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0));
lean_inc(v_universalFVars_1843_);
v___x_1845_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___f_1844_, v_f_1840_, v_universalFVars_1843_);
v___x_1846_ = lean_box(v___x_1845_);
v___x_1847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1846_);
return v___x_1847_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___boxed(lean_object* v_f_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_){
_start:
{
lean_object* v_res_1851_; 
v_res_1851_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg(v_f_1848_, v_a_1849_);
lean_dec_ref(v_a_1849_);
return v_res_1851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder(lean_object* v_f_1852_, lean_object* v_a_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_){
_start:
{
lean_object* v_universalFVars_1862_; lean_object* v___f_1863_; uint8_t v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; 
v_universalFVars_1862_ = lean_ctor_get(v_a_1853_, 0);
v___f_1863_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___redArg___closed__0));
lean_inc(v_universalFVars_1862_);
v___x_1864_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___f_1863_, v_f_1852_, v_universalFVars_1862_);
v___x_1865_ = lean_box(v___x_1864_);
v___x_1866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1865_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder___boxed(lean_object* v_f_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_){
_start:
{
lean_object* v_res_1877_; 
v_res_1877_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_isUniversalBinder(v_f_1867_, v_a_1868_, v_a_1869_, v_a_1870_, v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_);
lean_dec(v_a_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_a_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_a_1871_);
lean_dec_ref(v_a_1870_);
lean_dec(v_a_1869_);
lean_dec_ref(v_a_1868_);
return v_res_1877_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0(lean_object* v___f_1878_, lean_object* v_a_1879_, lean_object* v_x_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_){
_start:
{
lean_object* v_fst_1891_; lean_object* v_snd_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1904_; 
v_fst_1891_ = lean_ctor_get(v___y_1881_, 0);
v_snd_1892_ = lean_ctor_get(v___y_1881_, 1);
v_isSharedCheck_1904_ = !lean_is_exclusive(v___y_1881_);
if (v_isSharedCheck_1904_ == 0)
{
v___x_1894_ = v___y_1881_;
v_isShared_1895_ = v_isSharedCheck_1904_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_snd_1892_);
lean_inc(v_fst_1891_);
lean_dec(v___y_1881_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1904_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1900_; 
lean_inc(v_snd_1892_);
v___x_1896_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_1878_, v_a_1879_, v_snd_1892_, v_fst_1891_);
v___x_1897_ = lean_unsigned_to_nat(1u);
v___x_1898_ = lean_nat_add(v_snd_1892_, v___x_1897_);
lean_dec(v_snd_1892_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 1, v___x_1898_);
lean_ctor_set(v___x_1894_, 0, v___x_1896_);
v___x_1900_ = v___x_1894_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1903_; 
v_reuseFailAlloc_1903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1903_, 0, v___x_1896_);
lean_ctor_set(v_reuseFailAlloc_1903_, 1, v___x_1898_);
v___x_1900_ = v_reuseFailAlloc_1903_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
lean_object* v___x_1901_; lean_object* v___x_1902_; 
v___x_1901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1900_);
v___x_1902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1901_);
return v___x_1902_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0___boxed(lean_object* v___f_1905_, lean_object* v_a_1906_, lean_object* v_x_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_){
_start:
{
lean_object* v_res_1918_; 
v_res_1918_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___lam__0(v___f_1905_, v_a_1906_, v_x_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_);
lean_dec(v___y_1916_);
lean_dec_ref(v___y_1915_);
lean_dec(v___y_1914_);
lean_dec_ref(v___y_1913_);
lean_dec(v___y_1912_);
lean_dec_ref(v___y_1911_);
lean_dec(v___y_1910_);
lean_dec_ref(v___y_1909_);
return v_res_1918_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0(void){
_start:
{
lean_object* v___x_1919_; 
v___x_1919_ = l_instMonadEIO___redArg();
return v___x_1919_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1(void){
_start:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; 
v___x_1920_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__0);
v___x_1921_ = l_StateRefT_x27_instMonad___redArg(v___x_1920_);
return v___x_1921_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg(lean_object* v_es_1948_, lean_object* v_x_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_){
_start:
{
lean_object* v___x_1959_; lean_object* v_toApplicative_1960_; lean_object* v_toFunctor_1961_; lean_object* v_toSeq_1962_; lean_object* v_toSeqLeft_1963_; lean_object* v_toSeqRight_1964_; lean_object* v___f_1965_; lean_object* v___f_1966_; lean_object* v___f_1967_; lean_object* v___f_1968_; lean_object* v___x_1969_; lean_object* v___f_1970_; lean_object* v___f_1971_; lean_object* v___f_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v_toApplicative_1976_; lean_object* v___x_1978_; uint8_t v_isShared_1979_; uint8_t v_isSharedCheck_2038_; 
v___x_1959_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1);
v_toApplicative_1960_ = lean_ctor_get(v___x_1959_, 0);
v_toFunctor_1961_ = lean_ctor_get(v_toApplicative_1960_, 0);
v_toSeq_1962_ = lean_ctor_get(v_toApplicative_1960_, 2);
v_toSeqLeft_1963_ = lean_ctor_get(v_toApplicative_1960_, 3);
v_toSeqRight_1964_ = lean_ctor_get(v_toApplicative_1960_, 4);
v___f_1965_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__2));
v___f_1966_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1961_, 2);
v___f_1967_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1967_, 0, v_toFunctor_1961_);
v___f_1968_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1968_, 0, v_toFunctor_1961_);
v___x_1969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1969_, 0, v___f_1967_);
lean_ctor_set(v___x_1969_, 1, v___f_1968_);
lean_inc(v_toSeqRight_1964_);
v___f_1970_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1970_, 0, v_toSeqRight_1964_);
lean_inc(v_toSeqLeft_1963_);
v___f_1971_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1971_, 0, v_toSeqLeft_1963_);
lean_inc(v_toSeq_1962_);
v___f_1972_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1972_, 0, v_toSeq_1962_);
v___x_1973_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1973_, 0, v___x_1969_);
lean_ctor_set(v___x_1973_, 1, v___f_1965_);
lean_ctor_set(v___x_1973_, 2, v___f_1972_);
lean_ctor_set(v___x_1973_, 3, v___f_1971_);
lean_ctor_set(v___x_1973_, 4, v___f_1970_);
v___x_1974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1974_, 0, v___x_1973_);
lean_ctor_set(v___x_1974_, 1, v___f_1966_);
v___x_1975_ = l_StateRefT_x27_instMonad___redArg(v___x_1974_);
v_toApplicative_1976_ = lean_ctor_get(v___x_1975_, 0);
v_isSharedCheck_2038_ = !lean_is_exclusive(v___x_1975_);
if (v_isSharedCheck_2038_ == 0)
{
lean_object* v_unused_2039_; 
v_unused_2039_ = lean_ctor_get(v___x_1975_, 1);
lean_dec(v_unused_2039_);
v___x_1978_ = v___x_1975_;
v_isShared_1979_ = v_isSharedCheck_2038_;
goto v_resetjp_1977_;
}
else
{
lean_inc(v_toApplicative_1976_);
lean_dec(v___x_1975_);
v___x_1978_ = lean_box(0);
v_isShared_1979_ = v_isSharedCheck_2038_;
goto v_resetjp_1977_;
}
v_resetjp_1977_:
{
lean_object* v_toFunctor_1980_; lean_object* v_toSeq_1981_; lean_object* v_toSeqLeft_1982_; lean_object* v_toSeqRight_1983_; lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_2036_; 
v_toFunctor_1980_ = lean_ctor_get(v_toApplicative_1976_, 0);
v_toSeq_1981_ = lean_ctor_get(v_toApplicative_1976_, 2);
v_toSeqLeft_1982_ = lean_ctor_get(v_toApplicative_1976_, 3);
v_toSeqRight_1983_ = lean_ctor_get(v_toApplicative_1976_, 4);
v_isSharedCheck_2036_ = !lean_is_exclusive(v_toApplicative_1976_);
if (v_isSharedCheck_2036_ == 0)
{
lean_object* v_unused_2037_; 
v_unused_2037_ = lean_ctor_get(v_toApplicative_1976_, 1);
lean_dec(v_unused_2037_);
v___x_1985_ = v_toApplicative_1976_;
v_isShared_1986_ = v_isSharedCheck_2036_;
goto v_resetjp_1984_;
}
else
{
lean_inc(v_toSeqRight_1983_);
lean_inc(v_toSeqLeft_1982_);
lean_inc(v_toSeq_1981_);
lean_inc(v_toFunctor_1980_);
lean_dec(v_toApplicative_1976_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_2036_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
lean_object* v___f_1987_; lean_object* v___f_1988_; lean_object* v___f_1989_; lean_object* v___f_1990_; lean_object* v___x_1991_; lean_object* v___f_1992_; lean_object* v___f_1993_; lean_object* v___f_1994_; lean_object* v___x_1996_; 
v___f_1987_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__4));
v___f_1988_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__5));
lean_inc_ref(v_toFunctor_1980_);
v___f_1989_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1989_, 0, v_toFunctor_1980_);
v___f_1990_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1990_, 0, v_toFunctor_1980_);
v___x_1991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1991_, 0, v___f_1989_);
lean_ctor_set(v___x_1991_, 1, v___f_1990_);
v___f_1992_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1992_, 0, v_toSeqRight_1983_);
v___f_1993_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1993_, 0, v_toSeqLeft_1982_);
v___f_1994_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1994_, 0, v_toSeq_1981_);
if (v_isShared_1986_ == 0)
{
lean_ctor_set(v___x_1985_, 4, v___f_1992_);
lean_ctor_set(v___x_1985_, 3, v___f_1993_);
lean_ctor_set(v___x_1985_, 2, v___f_1994_);
lean_ctor_set(v___x_1985_, 1, v___f_1987_);
lean_ctor_set(v___x_1985_, 0, v___x_1991_);
v___x_1996_ = v___x_1985_;
goto v_reusejp_1995_;
}
else
{
lean_object* v_reuseFailAlloc_2035_; 
v_reuseFailAlloc_2035_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2035_, 0, v___x_1991_);
lean_ctor_set(v_reuseFailAlloc_2035_, 1, v___f_1987_);
lean_ctor_set(v_reuseFailAlloc_2035_, 2, v___f_1994_);
lean_ctor_set(v_reuseFailAlloc_2035_, 3, v___f_1993_);
lean_ctor_set(v_reuseFailAlloc_2035_, 4, v___f_1992_);
v___x_1996_ = v_reuseFailAlloc_2035_;
goto v_reusejp_1995_;
}
v_reusejp_1995_:
{
lean_object* v___x_1998_; 
if (v_isShared_1979_ == 0)
{
lean_ctor_set(v___x_1978_, 1, v___f_1988_);
lean_ctor_set(v___x_1978_, 0, v___x_1996_);
v___x_1998_ = v___x_1978_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_2034_; 
v_reuseFailAlloc_2034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2034_, 0, v___x_1996_);
lean_ctor_set(v_reuseFailAlloc_2034_, 1, v___f_1988_);
v___x_1998_ = v_reuseFailAlloc_2034_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v_universalFVars_2004_; lean_object* v_depth_2005_; size_t v_sz_2006_; lean_object* v___f_2007_; lean_object* v___f_2008_; size_t v___x_2009_; lean_object* v_fvars_2010_; lean_object* v___x_2011_; size_t v_sz_2012_; lean_object* v___x_3266__overap_2013_; lean_object* v___x_2014_; 
v___x_1999_ = l_StateRefT_x27_instMonad___redArg(v___x_1998_);
v___x_2000_ = l_ReaderT_instMonad___redArg(v___x_1999_);
v___x_2001_ = l_StateRefT_x27_instMonad___redArg(v___x_2000_);
v___x_2002_ = l_ReaderT_instMonad___redArg(v___x_2001_);
v___x_2003_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__15));
v_universalFVars_2004_ = lean_ctor_get(v_a_1950_, 0);
v_depth_2005_ = lean_ctor_get(v_a_1950_, 1);
v_sz_2006_ = lean_array_size(v_es_1948_);
v___f_2007_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__16));
v___f_2008_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__17));
v___x_2009_ = ((size_t)0ULL);
v_fvars_2010_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2003_, v___f_2007_, v_sz_2006_, v___x_2009_, v_es_1948_);
lean_inc(v_depth_2005_);
lean_inc(v_universalFVars_2004_);
v___x_2011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2011_, 0, v_universalFVars_2004_);
lean_ctor_set(v___x_2011_, 1, v_depth_2005_);
v_sz_2012_ = lean_array_size(v_fvars_2010_);
v___x_3266__overap_2013_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2002_, v_fvars_2010_, v___f_2008_, v_sz_2012_, v___x_2009_, v___x_2011_);
lean_inc(v_a_1957_);
lean_inc_ref(v_a_1956_);
lean_inc(v_a_1955_);
lean_inc_ref(v_a_1954_);
lean_inc(v_a_1953_);
lean_inc_ref(v_a_1952_);
lean_inc(v_a_1951_);
lean_inc_ref(v_a_1950_);
v___x_2014_ = lean_apply_9(v___x_3266__overap_2013_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_, lean_box(0));
if (lean_obj_tag(v___x_2014_) == 0)
{
lean_object* v_a_2015_; lean_object* v_fst_2016_; lean_object* v_snd_2017_; lean_object* v___x_2019_; uint8_t v_isShared_2020_; uint8_t v_isSharedCheck_2025_; 
v_a_2015_ = lean_ctor_get(v___x_2014_, 0);
lean_inc(v_a_2015_);
lean_dec_ref_known(v___x_2014_, 1);
v_fst_2016_ = lean_ctor_get(v_a_2015_, 0);
v_snd_2017_ = lean_ctor_get(v_a_2015_, 1);
v_isSharedCheck_2025_ = !lean_is_exclusive(v_a_2015_);
if (v_isSharedCheck_2025_ == 0)
{
v___x_2019_ = v_a_2015_;
v_isShared_2020_ = v_isSharedCheck_2025_;
goto v_resetjp_2018_;
}
else
{
lean_inc(v_snd_2017_);
lean_inc(v_fst_2016_);
lean_dec(v_a_2015_);
v___x_2019_ = lean_box(0);
v_isShared_2020_ = v_isSharedCheck_2025_;
goto v_resetjp_2018_;
}
v_resetjp_2018_:
{
lean_object* v___x_2022_; 
if (v_isShared_2020_ == 0)
{
v___x_2022_ = v___x_2019_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2024_; 
v_reuseFailAlloc_2024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2024_, 0, v_fst_2016_);
lean_ctor_set(v_reuseFailAlloc_2024_, 1, v_snd_2017_);
v___x_2022_ = v_reuseFailAlloc_2024_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
lean_object* v___x_2023_; 
lean_inc(v_a_1957_);
lean_inc_ref(v_a_1956_);
lean_inc(v_a_1955_);
lean_inc_ref(v_a_1954_);
lean_inc(v_a_1953_);
lean_inc_ref(v_a_1952_);
lean_inc(v_a_1951_);
v___x_2023_ = lean_apply_9(v_x_1949_, v___x_2022_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_, lean_box(0));
return v___x_2023_;
}
}
}
else
{
lean_object* v_a_2026_; lean_object* v___x_2028_; uint8_t v_isShared_2029_; uint8_t v_isSharedCheck_2033_; 
lean_dec_ref(v_x_1949_);
v_a_2026_ = lean_ctor_get(v___x_2014_, 0);
v_isSharedCheck_2033_ = !lean_is_exclusive(v___x_2014_);
if (v_isSharedCheck_2033_ == 0)
{
v___x_2028_ = v___x_2014_;
v_isShared_2029_ = v_isSharedCheck_2033_;
goto v_resetjp_2027_;
}
else
{
lean_inc(v_a_2026_);
lean_dec(v___x_2014_);
v___x_2028_ = lean_box(0);
v_isShared_2029_ = v_isSharedCheck_2033_;
goto v_resetjp_2027_;
}
v_resetjp_2027_:
{
lean_object* v___x_2031_; 
if (v_isShared_2029_ == 0)
{
v___x_2031_ = v___x_2028_;
goto v_reusejp_2030_;
}
else
{
lean_object* v_reuseFailAlloc_2032_; 
v_reuseFailAlloc_2032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2032_, 0, v_a_2026_);
v___x_2031_ = v_reuseFailAlloc_2032_;
goto v_reusejp_2030_;
}
v_reusejp_2030_:
{
return v___x_2031_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___boxed(lean_object* v_es_2040_, lean_object* v_x_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_){
_start:
{
lean_object* v_res_2051_; 
v_res_2051_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg(v_es_2040_, v_x_2041_, v_a_2042_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_, v_a_2047_, v_a_2048_, v_a_2049_);
lean_dec(v_a_2049_);
lean_dec_ref(v_a_2048_);
lean_dec(v_a_2047_);
lean_dec_ref(v_a_2046_);
lean_dec(v_a_2045_);
lean_dec_ref(v_a_2044_);
lean_dec(v_a_2043_);
lean_dec_ref(v_a_2042_);
return v_res_2051_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders(lean_object* v_00_u03b1_2052_, lean_object* v_es_2053_, lean_object* v_x_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_){
_start:
{
lean_object* v___x_2064_; lean_object* v_toApplicative_2065_; lean_object* v_toFunctor_2066_; lean_object* v_toSeq_2067_; lean_object* v_toSeqLeft_2068_; lean_object* v_toSeqRight_2069_; lean_object* v___f_2070_; lean_object* v___f_2071_; lean_object* v___f_2072_; lean_object* v___f_2073_; lean_object* v___x_2074_; lean_object* v___f_2075_; lean_object* v___f_2076_; lean_object* v___f_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v_toApplicative_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2143_; 
v___x_2064_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__1);
v_toApplicative_2065_ = lean_ctor_get(v___x_2064_, 0);
v_toFunctor_2066_ = lean_ctor_get(v_toApplicative_2065_, 0);
v_toSeq_2067_ = lean_ctor_get(v_toApplicative_2065_, 2);
v_toSeqLeft_2068_ = lean_ctor_get(v_toApplicative_2065_, 3);
v_toSeqRight_2069_ = lean_ctor_get(v_toApplicative_2065_, 4);
v___f_2070_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__2));
v___f_2071_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2066_, 2);
v___f_2072_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2072_, 0, v_toFunctor_2066_);
v___f_2073_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2073_, 0, v_toFunctor_2066_);
v___x_2074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2074_, 0, v___f_2072_);
lean_ctor_set(v___x_2074_, 1, v___f_2073_);
lean_inc(v_toSeqRight_2069_);
v___f_2075_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2075_, 0, v_toSeqRight_2069_);
lean_inc(v_toSeqLeft_2068_);
v___f_2076_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2076_, 0, v_toSeqLeft_2068_);
lean_inc(v_toSeq_2067_);
v___f_2077_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2077_, 0, v_toSeq_2067_);
v___x_2078_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2074_);
lean_ctor_set(v___x_2078_, 1, v___f_2070_);
lean_ctor_set(v___x_2078_, 2, v___f_2077_);
lean_ctor_set(v___x_2078_, 3, v___f_2076_);
lean_ctor_set(v___x_2078_, 4, v___f_2075_);
v___x_2079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2079_, 0, v___x_2078_);
lean_ctor_set(v___x_2079_, 1, v___f_2071_);
v___x_2080_ = l_StateRefT_x27_instMonad___redArg(v___x_2079_);
v_toApplicative_2081_ = lean_ctor_get(v___x_2080_, 0);
v_isSharedCheck_2143_ = !lean_is_exclusive(v___x_2080_);
if (v_isSharedCheck_2143_ == 0)
{
lean_object* v_unused_2144_; 
v_unused_2144_ = lean_ctor_get(v___x_2080_, 1);
lean_dec(v_unused_2144_);
v___x_2083_ = v___x_2080_;
v_isShared_2084_ = v_isSharedCheck_2143_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_toApplicative_2081_);
lean_dec(v___x_2080_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2143_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
lean_object* v_toFunctor_2085_; lean_object* v_toSeq_2086_; lean_object* v_toSeqLeft_2087_; lean_object* v_toSeqRight_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2141_; 
v_toFunctor_2085_ = lean_ctor_get(v_toApplicative_2081_, 0);
v_toSeq_2086_ = lean_ctor_get(v_toApplicative_2081_, 2);
v_toSeqLeft_2087_ = lean_ctor_get(v_toApplicative_2081_, 3);
v_toSeqRight_2088_ = lean_ctor_get(v_toApplicative_2081_, 4);
v_isSharedCheck_2141_ = !lean_is_exclusive(v_toApplicative_2081_);
if (v_isSharedCheck_2141_ == 0)
{
lean_object* v_unused_2142_; 
v_unused_2142_ = lean_ctor_get(v_toApplicative_2081_, 1);
lean_dec(v_unused_2142_);
v___x_2090_ = v_toApplicative_2081_;
v_isShared_2091_ = v_isSharedCheck_2141_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_toSeqRight_2088_);
lean_inc(v_toSeqLeft_2087_);
lean_inc(v_toSeq_2086_);
lean_inc(v_toFunctor_2085_);
lean_dec(v_toApplicative_2081_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2141_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___f_2092_; lean_object* v___f_2093_; lean_object* v___f_2094_; lean_object* v___f_2095_; lean_object* v___x_2096_; lean_object* v___f_2097_; lean_object* v___f_2098_; lean_object* v___f_2099_; lean_object* v___x_2101_; 
v___f_2092_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__4));
v___f_2093_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__5));
lean_inc_ref(v_toFunctor_2085_);
v___f_2094_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2094_, 0, v_toFunctor_2085_);
v___f_2095_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2095_, 0, v_toFunctor_2085_);
v___x_2096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2096_, 0, v___f_2094_);
lean_ctor_set(v___x_2096_, 1, v___f_2095_);
v___f_2097_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2097_, 0, v_toSeqRight_2088_);
v___f_2098_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2098_, 0, v_toSeqLeft_2087_);
v___f_2099_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2099_, 0, v_toSeq_2086_);
if (v_isShared_2091_ == 0)
{
lean_ctor_set(v___x_2090_, 4, v___f_2097_);
lean_ctor_set(v___x_2090_, 3, v___f_2098_);
lean_ctor_set(v___x_2090_, 2, v___f_2099_);
lean_ctor_set(v___x_2090_, 1, v___f_2092_);
lean_ctor_set(v___x_2090_, 0, v___x_2096_);
v___x_2101_ = v___x_2090_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v___x_2096_);
lean_ctor_set(v_reuseFailAlloc_2140_, 1, v___f_2092_);
lean_ctor_set(v_reuseFailAlloc_2140_, 2, v___f_2099_);
lean_ctor_set(v_reuseFailAlloc_2140_, 3, v___f_2098_);
lean_ctor_set(v_reuseFailAlloc_2140_, 4, v___f_2097_);
v___x_2101_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
lean_object* v___x_2103_; 
if (v_isShared_2084_ == 0)
{
lean_ctor_set(v___x_2083_, 1, v___f_2093_);
lean_ctor_set(v___x_2083_, 0, v___x_2101_);
v___x_2103_ = v___x_2083_;
goto v_reusejp_2102_;
}
else
{
lean_object* v_reuseFailAlloc_2139_; 
v_reuseFailAlloc_2139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2139_, 0, v___x_2101_);
lean_ctor_set(v_reuseFailAlloc_2139_, 1, v___f_2093_);
v___x_2103_ = v_reuseFailAlloc_2139_;
goto v_reusejp_2102_;
}
v_reusejp_2102_:
{
lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v_universalFVars_2109_; lean_object* v_depth_2110_; size_t v_sz_2111_; lean_object* v___f_2112_; lean_object* v___f_2113_; size_t v___x_2114_; lean_object* v_fvars_2115_; lean_object* v___x_2116_; size_t v_sz_2117_; lean_object* v___x_3666__overap_2118_; lean_object* v___x_2119_; 
v___x_2104_ = l_StateRefT_x27_instMonad___redArg(v___x_2103_);
v___x_2105_ = l_ReaderT_instMonad___redArg(v___x_2104_);
v___x_2106_ = l_StateRefT_x27_instMonad___redArg(v___x_2105_);
v___x_2107_ = l_ReaderT_instMonad___redArg(v___x_2106_);
v___x_2108_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__15));
v_universalFVars_2109_ = lean_ctor_get(v_a_2055_, 0);
v_depth_2110_ = lean_ctor_get(v_a_2055_, 1);
v_sz_2111_ = lean_array_size(v_es_2053_);
v___f_2112_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__16));
v___f_2113_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___redArg___closed__17));
v___x_2114_ = ((size_t)0ULL);
v_fvars_2115_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2108_, v___f_2112_, v_sz_2111_, v___x_2114_, v_es_2053_);
lean_inc(v_depth_2110_);
lean_inc(v_universalFVars_2109_);
v___x_2116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2116_, 0, v_universalFVars_2109_);
lean_ctor_set(v___x_2116_, 1, v_depth_2110_);
v_sz_2117_ = lean_array_size(v_fvars_2115_);
v___x_3666__overap_2118_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2107_, v_fvars_2115_, v___f_2113_, v_sz_2117_, v___x_2114_, v___x_2116_);
lean_inc(v_a_2062_);
lean_inc_ref(v_a_2061_);
lean_inc(v_a_2060_);
lean_inc_ref(v_a_2059_);
lean_inc(v_a_2058_);
lean_inc_ref(v_a_2057_);
lean_inc(v_a_2056_);
lean_inc_ref(v_a_2055_);
v___x_2119_ = lean_apply_9(v___x_3666__overap_2118_, v_a_2055_, v_a_2056_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_, lean_box(0));
if (lean_obj_tag(v___x_2119_) == 0)
{
lean_object* v_a_2120_; lean_object* v_fst_2121_; lean_object* v_snd_2122_; lean_object* v___x_2124_; uint8_t v_isShared_2125_; uint8_t v_isSharedCheck_2130_; 
v_a_2120_ = lean_ctor_get(v___x_2119_, 0);
lean_inc(v_a_2120_);
lean_dec_ref_known(v___x_2119_, 1);
v_fst_2121_ = lean_ctor_get(v_a_2120_, 0);
v_snd_2122_ = lean_ctor_get(v_a_2120_, 1);
v_isSharedCheck_2130_ = !lean_is_exclusive(v_a_2120_);
if (v_isSharedCheck_2130_ == 0)
{
v___x_2124_ = v_a_2120_;
v_isShared_2125_ = v_isSharedCheck_2130_;
goto v_resetjp_2123_;
}
else
{
lean_inc(v_snd_2122_);
lean_inc(v_fst_2121_);
lean_dec(v_a_2120_);
v___x_2124_ = lean_box(0);
v_isShared_2125_ = v_isSharedCheck_2130_;
goto v_resetjp_2123_;
}
v_resetjp_2123_:
{
lean_object* v___x_2127_; 
if (v_isShared_2125_ == 0)
{
v___x_2127_ = v___x_2124_;
goto v_reusejp_2126_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v_fst_2121_);
lean_ctor_set(v_reuseFailAlloc_2129_, 1, v_snd_2122_);
v___x_2127_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2126_;
}
v_reusejp_2126_:
{
lean_object* v___x_2128_; 
lean_inc(v_a_2062_);
lean_inc_ref(v_a_2061_);
lean_inc(v_a_2060_);
lean_inc_ref(v_a_2059_);
lean_inc(v_a_2058_);
lean_inc_ref(v_a_2057_);
lean_inc(v_a_2056_);
v___x_2128_ = lean_apply_9(v_x_2054_, v___x_2127_, v_a_2056_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_, lean_box(0));
return v___x_2128_;
}
}
}
else
{
lean_object* v_a_2131_; lean_object* v___x_2133_; uint8_t v_isShared_2134_; uint8_t v_isSharedCheck_2138_; 
lean_dec_ref(v_x_2054_);
v_a_2131_ = lean_ctor_get(v___x_2119_, 0);
v_isSharedCheck_2138_ = !lean_is_exclusive(v___x_2119_);
if (v_isSharedCheck_2138_ == 0)
{
v___x_2133_ = v___x_2119_;
v_isShared_2134_ = v_isSharedCheck_2138_;
goto v_resetjp_2132_;
}
else
{
lean_inc(v_a_2131_);
lean_dec(v___x_2119_);
v___x_2133_ = lean_box(0);
v_isShared_2134_ = v_isSharedCheck_2138_;
goto v_resetjp_2132_;
}
v_resetjp_2132_:
{
lean_object* v___x_2136_; 
if (v_isShared_2134_ == 0)
{
v___x_2136_ = v___x_2133_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v_a_2131_);
v___x_2136_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
return v___x_2136_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders___boxed(lean_object* v_00_u03b1_2145_, lean_object* v_es_2146_, lean_object* v_x_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_, lean_object* v_a_2155_, lean_object* v_a_2156_){
_start:
{
lean_object* v_res_2157_; 
v_res_2157_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_withUniversalBinders(v_00_u03b1_2145_, v_es_2146_, v_x_2147_, v_a_2148_, v_a_2149_, v_a_2150_, v_a_2151_, v_a_2152_, v_a_2153_, v_a_2154_, v_a_2155_);
lean_dec(v_a_2155_);
lean_dec_ref(v_a_2154_);
lean_dec(v_a_2153_);
lean_dec_ref(v_a_2152_);
lean_dec(v_a_2151_);
lean_dec_ref(v_a_2150_);
lean_dec(v_a_2149_);
lean_dec_ref(v_a_2148_);
return v_res_2157_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1(size_t v_sz_2158_, size_t v_i_2159_, lean_object* v_bs_2160_){
_start:
{
uint8_t v___x_2161_; 
v___x_2161_ = lean_usize_dec_lt(v_i_2159_, v_sz_2158_);
if (v___x_2161_ == 0)
{
return v_bs_2160_;
}
else
{
lean_object* v_v_2162_; lean_object* v___x_2163_; lean_object* v_bs_x27_2164_; lean_object* v___x_2165_; size_t v___x_2166_; size_t v___x_2167_; lean_object* v___x_2168_; 
v_v_2162_ = lean_array_uget(v_bs_2160_, v_i_2159_);
v___x_2163_ = lean_unsigned_to_nat(0u);
v_bs_x27_2164_ = lean_array_uset(v_bs_2160_, v_i_2159_, v___x_2163_);
v___x_2165_ = l_Lean_mkFVar(v_v_2162_);
v___x_2166_ = ((size_t)1ULL);
v___x_2167_ = lean_usize_add(v_i_2159_, v___x_2166_);
v___x_2168_ = lean_array_uset(v_bs_x27_2164_, v_i_2159_, v___x_2165_);
v_i_2159_ = v___x_2167_;
v_bs_2160_ = v___x_2168_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1___boxed(lean_object* v_sz_2170_, lean_object* v_i_2171_, lean_object* v_bs_2172_){
_start:
{
size_t v_sz_boxed_2173_; size_t v_i_boxed_2174_; lean_object* v_res_2175_; 
v_sz_boxed_2173_ = lean_unbox_usize(v_sz_2170_);
lean_dec(v_sz_2170_);
v_i_boxed_2174_ = lean_unbox_usize(v_i_2171_);
lean_dec(v_i_2171_);
v_res_2175_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1(v_sz_boxed_2173_, v_i_boxed_2174_, v_bs_2172_);
return v_res_2175_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(lean_object* v_k_2176_, lean_object* v_t_2177_){
_start:
{
if (lean_obj_tag(v_t_2177_) == 0)
{
lean_object* v_k_2178_; lean_object* v_l_2179_; lean_object* v_r_2180_; uint8_t v___x_2181_; 
v_k_2178_ = lean_ctor_get(v_t_2177_, 1);
v_l_2179_ = lean_ctor_get(v_t_2177_, 3);
v_r_2180_ = lean_ctor_get(v_t_2177_, 4);
v___x_2181_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2176_, v_k_2178_);
switch(v___x_2181_)
{
case 0:
{
v_t_2177_ = v_l_2179_;
goto _start;
}
case 1:
{
uint8_t v___x_2183_; 
v___x_2183_ = 1;
return v___x_2183_;
}
default: 
{
v_t_2177_ = v_r_2180_;
goto _start;
}
}
}
else
{
uint8_t v___x_2185_; 
v___x_2185_ = 0;
return v___x_2185_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg___boxed(lean_object* v_k_2186_, lean_object* v_t_2187_){
_start:
{
uint8_t v_res_2188_; lean_object* v_r_2189_; 
v_res_2188_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(v_k_2186_, v_t_2187_);
lean_dec(v_t_2187_);
lean_dec(v_k_2186_);
v_r_2189_ = lean_box(v_res_2188_);
return v_r_2189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(lean_object* v_as_2190_, size_t v_i_2191_, size_t v_stop_2192_, lean_object* v_b_2193_, lean_object* v___y_2194_){
_start:
{
lean_object* v_a_2197_; uint8_t v___x_2201_; 
v___x_2201_ = lean_usize_dec_eq(v_i_2191_, v_stop_2192_);
if (v___x_2201_ == 0)
{
lean_object* v_universalFVars_2202_; lean_object* v___x_2203_; uint8_t v___x_2204_; 
v_universalFVars_2202_ = lean_ctor_get(v___y_2194_, 0);
v___x_2203_ = lean_array_uget_borrowed(v_as_2190_, v_i_2191_);
v___x_2204_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(v___x_2203_, v_universalFVars_2202_);
if (v___x_2204_ == 0)
{
v_a_2197_ = v_b_2193_;
goto v___jp_2196_;
}
else
{
lean_object* v___x_2205_; 
lean_inc(v___x_2203_);
v___x_2205_ = lean_array_push(v_b_2193_, v___x_2203_);
v_a_2197_ = v___x_2205_;
goto v___jp_2196_;
}
}
else
{
lean_object* v___x_2206_; 
v___x_2206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2206_, 0, v_b_2193_);
return v___x_2206_;
}
v___jp_2196_:
{
size_t v___x_2198_; size_t v___x_2199_; 
v___x_2198_ = ((size_t)1ULL);
v___x_2199_ = lean_usize_add(v_i_2191_, v___x_2198_);
v_i_2191_ = v___x_2199_;
v_b_2193_ = v_a_2197_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg___boxed(lean_object* v_as_2207_, lean_object* v_i_2208_, lean_object* v_stop_2209_, lean_object* v_b_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
size_t v_i_boxed_2213_; size_t v_stop_boxed_2214_; lean_object* v_res_2215_; 
v_i_boxed_2213_ = lean_unbox_usize(v_i_2208_);
lean_dec(v_i_2208_);
v_stop_boxed_2214_ = lean_unbox_usize(v_stop_2209_);
lean_dec(v_stop_2209_);
v_res_2215_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(v_as_2207_, v_i_boxed_2213_, v_stop_boxed_2214_, v_b_2210_, v___y_2211_);
lean_dec_ref(v___y_2211_);
lean_dec_ref(v_as_2207_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3_spec__4(lean_object* v_msg_2216_){
_start:
{
lean_object* v___x_2217_; lean_object* v___x_2218_; 
v___x_2217_ = lean_unsigned_to_nat(0u);
v___x_2218_ = lean_panic_fn_borrowed(v___x_2217_, v_msg_2216_);
return v___x_2218_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3(void){
_start:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; 
v___x_2222_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__2));
v___x_2223_ = lean_unsigned_to_nat(13u);
v___x_2224_ = lean_unsigned_to_nat(227u);
v___x_2225_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__1));
v___x_2226_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__0));
v___x_2227_ = l_mkPanicMessageWithDecl(v___x_2226_, v___x_2225_, v___x_2224_, v___x_2223_, v___x_2222_);
return v___x_2227_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(lean_object* v_t_2228_, lean_object* v_k_2229_){
_start:
{
if (lean_obj_tag(v_t_2228_) == 0)
{
lean_object* v_k_2230_; lean_object* v_v_2231_; lean_object* v_l_2232_; lean_object* v_r_2233_; uint8_t v___x_2234_; 
v_k_2230_ = lean_ctor_get(v_t_2228_, 1);
v_v_2231_ = lean_ctor_get(v_t_2228_, 2);
v_l_2232_ = lean_ctor_get(v_t_2228_, 3);
v_r_2233_ = lean_ctor_get(v_t_2228_, 4);
v___x_2234_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2229_, v_k_2230_);
switch(v___x_2234_)
{
case 0:
{
v_t_2228_ = v_l_2232_;
goto _start;
}
case 1:
{
lean_inc(v_v_2231_);
return v_v_2231_;
}
default: 
{
v_t_2228_ = v_r_2233_;
goto _start;
}
}
}
else
{
lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2237_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___closed__3);
v___x_2238_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3_spec__4(v___x_2237_);
return v___x_2238_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3___boxed(lean_object* v_t_2239_, lean_object* v_k_2240_){
_start:
{
lean_object* v_res_2241_; 
v_res_2241_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v_t_2239_, v_k_2240_);
lean_dec(v_k_2240_);
lean_dec(v_t_2239_);
return v_res_2241_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6___redArg(lean_object* v___x_2242_, lean_object* v_hi_2243_, lean_object* v_pivot_2244_, lean_object* v_as_2245_, lean_object* v_i_2246_, lean_object* v_k_2247_){
_start:
{
uint8_t v___x_2248_; 
v___x_2248_ = lean_nat_dec_lt(v_k_2247_, v_hi_2243_);
if (v___x_2248_ == 0)
{
lean_object* v___x_2249_; lean_object* v___x_2250_; 
lean_dec(v_k_2247_);
v___x_2249_ = lean_array_fswap(v_as_2245_, v_i_2246_, v_hi_2243_);
v___x_2250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2250_, 0, v_i_2246_);
lean_ctor_set(v___x_2250_, 1, v___x_2249_);
return v___x_2250_;
}
else
{
lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; uint8_t v___x_2254_; 
v___x_2251_ = lean_array_fget_borrowed(v_as_2245_, v_k_2247_);
v___x_2252_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v___x_2242_, v___x_2251_);
v___x_2253_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v___x_2242_, v_pivot_2244_);
v___x_2254_ = lean_nat_dec_lt(v___x_2252_, v___x_2253_);
lean_dec(v___x_2253_);
lean_dec(v___x_2252_);
if (v___x_2254_ == 0)
{
lean_object* v___x_2255_; lean_object* v___x_2256_; 
v___x_2255_ = lean_unsigned_to_nat(1u);
v___x_2256_ = lean_nat_add(v_k_2247_, v___x_2255_);
lean_dec(v_k_2247_);
v_k_2247_ = v___x_2256_;
goto _start;
}
else
{
lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; 
v___x_2258_ = lean_array_fswap(v_as_2245_, v_i_2246_, v_k_2247_);
v___x_2259_ = lean_unsigned_to_nat(1u);
v___x_2260_ = lean_nat_add(v_i_2246_, v___x_2259_);
lean_dec(v_i_2246_);
v___x_2261_ = lean_nat_add(v_k_2247_, v___x_2259_);
lean_dec(v_k_2247_);
v_as_2245_ = v___x_2258_;
v_i_2246_ = v___x_2260_;
v_k_2247_ = v___x_2261_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6___redArg___boxed(lean_object* v___x_2263_, lean_object* v_hi_2264_, lean_object* v_pivot_2265_, lean_object* v_as_2266_, lean_object* v_i_2267_, lean_object* v_k_2268_){
_start:
{
lean_object* v_res_2269_; 
v_res_2269_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6___redArg(v___x_2263_, v_hi_2264_, v_pivot_2265_, v_as_2266_, v_i_2267_, v_k_2268_);
lean_dec(v_pivot_2265_);
lean_dec(v_hi_2264_);
lean_dec(v___x_2263_);
return v_res_2269_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(lean_object* v___x_2270_, lean_object* v_l_2271_, lean_object* v_r_2272_){
_start:
{
lean_object* v___x_2273_; lean_object* v___x_2274_; uint8_t v___x_2275_; 
v___x_2273_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v___x_2270_, v_l_2271_);
v___x_2274_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__3(v___x_2270_, v_r_2272_);
v___x_2275_ = lean_nat_dec_lt(v___x_2273_, v___x_2274_);
lean_dec(v___x_2274_);
lean_dec(v___x_2273_);
return v___x_2275_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0___boxed(lean_object* v___x_2276_, lean_object* v_l_2277_, lean_object* v_r_2278_){
_start:
{
uint8_t v_res_2279_; lean_object* v_r_2280_; 
v_res_2279_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_2276_, v_l_2277_, v_r_2278_);
lean_dec(v_r_2278_);
lean_dec(v_l_2277_);
lean_dec(v___x_2276_);
v_r_2280_ = lean_box(v_res_2279_);
return v_r_2280_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(lean_object* v___x_2281_, lean_object* v_n_2282_, lean_object* v_as_2283_, lean_object* v_lo_2284_, lean_object* v_hi_2285_){
_start:
{
lean_object* v___y_2287_; uint8_t v___x_2297_; 
v___x_2297_ = lean_nat_dec_lt(v_lo_2284_, v_hi_2285_);
if (v___x_2297_ == 0)
{
lean_dec(v_lo_2284_);
return v_as_2283_;
}
else
{
lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v_mid_2300_; lean_object* v___y_2302_; lean_object* v___y_2308_; lean_object* v___x_2313_; lean_object* v___x_2314_; uint8_t v___x_2315_; 
v___x_2298_ = lean_nat_add(v_lo_2284_, v_hi_2285_);
v___x_2299_ = lean_unsigned_to_nat(1u);
v_mid_2300_ = lean_nat_shiftr(v___x_2298_, v___x_2299_);
lean_dec(v___x_2298_);
v___x_2313_ = lean_array_fget_borrowed(v_as_2283_, v_mid_2300_);
v___x_2314_ = lean_array_fget_borrowed(v_as_2283_, v_lo_2284_);
v___x_2315_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_2281_, v___x_2313_, v___x_2314_);
if (v___x_2315_ == 0)
{
v___y_2308_ = v_as_2283_;
goto v___jp_2307_;
}
else
{
lean_object* v___x_2316_; 
v___x_2316_ = lean_array_fswap(v_as_2283_, v_lo_2284_, v_mid_2300_);
v___y_2308_ = v___x_2316_;
goto v___jp_2307_;
}
v___jp_2301_:
{
lean_object* v___x_2303_; lean_object* v___x_2304_; uint8_t v___x_2305_; 
v___x_2303_ = lean_array_fget_borrowed(v___y_2302_, v_mid_2300_);
v___x_2304_ = lean_array_fget_borrowed(v___y_2302_, v_hi_2285_);
v___x_2305_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_2281_, v___x_2303_, v___x_2304_);
if (v___x_2305_ == 0)
{
lean_dec(v_mid_2300_);
v___y_2287_ = v___y_2302_;
goto v___jp_2286_;
}
else
{
lean_object* v___x_2306_; 
v___x_2306_ = lean_array_fswap(v___y_2302_, v_mid_2300_, v_hi_2285_);
lean_dec(v_mid_2300_);
v___y_2287_ = v___x_2306_;
goto v___jp_2286_;
}
}
v___jp_2307_:
{
lean_object* v___x_2309_; lean_object* v___x_2310_; uint8_t v___x_2311_; 
v___x_2309_ = lean_array_fget_borrowed(v___y_2308_, v_hi_2285_);
v___x_2310_ = lean_array_fget_borrowed(v___y_2308_, v_lo_2284_);
v___x_2311_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___lam__0(v___x_2281_, v___x_2309_, v___x_2310_);
if (v___x_2311_ == 0)
{
v___y_2302_ = v___y_2308_;
goto v___jp_2301_;
}
else
{
lean_object* v___x_2312_; 
v___x_2312_ = lean_array_fswap(v___y_2308_, v_lo_2284_, v_hi_2285_);
v___y_2302_ = v___x_2312_;
goto v___jp_2301_;
}
}
}
v___jp_2286_:
{
lean_object* v_pivot_2288_; lean_object* v___x_2289_; lean_object* v_fst_2290_; lean_object* v_snd_2291_; uint8_t v___x_2292_; 
v_pivot_2288_ = lean_array_fget(v___y_2287_, v_hi_2285_);
lean_inc_n(v_lo_2284_, 2);
v___x_2289_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6___redArg(v___x_2281_, v_hi_2285_, v_pivot_2288_, v___y_2287_, v_lo_2284_, v_lo_2284_);
lean_dec(v_pivot_2288_);
v_fst_2290_ = lean_ctor_get(v___x_2289_, 0);
lean_inc(v_fst_2290_);
v_snd_2291_ = lean_ctor_get(v___x_2289_, 1);
lean_inc(v_snd_2291_);
lean_dec_ref(v___x_2289_);
v___x_2292_ = lean_nat_dec_le(v_hi_2285_, v_fst_2290_);
if (v___x_2292_ == 0)
{
lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; 
v___x_2293_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___x_2281_, v_n_2282_, v_snd_2291_, v_lo_2284_, v_fst_2290_);
v___x_2294_ = lean_unsigned_to_nat(1u);
v___x_2295_ = lean_nat_add(v_fst_2290_, v___x_2294_);
lean_dec(v_fst_2290_);
v_as_2283_ = v___x_2293_;
v_lo_2284_ = v___x_2295_;
goto _start;
}
else
{
lean_dec(v_fst_2290_);
lean_dec(v_lo_2284_);
return v_snd_2291_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg___boxed(lean_object* v___x_2317_, lean_object* v_n_2318_, lean_object* v_as_2319_, lean_object* v_lo_2320_, lean_object* v_hi_2321_){
_start:
{
lean_object* v_res_2322_; 
v_res_2322_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___x_2317_, v_n_2318_, v_as_2319_, v_lo_2320_, v_hi_2321_);
lean_dec(v_hi_2321_);
lean_dec(v_n_2318_);
lean_dec(v___x_2317_);
return v_res_2322_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(lean_object* v___y_2323_){
_start:
{
lean_object* v___x_2325_; lean_object* v_ngen_2326_; lean_object* v_namePrefix_2327_; lean_object* v_idx_2328_; lean_object* v___x_2330_; uint8_t v_isShared_2331_; uint8_t v_isSharedCheck_2358_; 
v___x_2325_ = lean_st_ref_get(v___y_2323_);
v_ngen_2326_ = lean_ctor_get(v___x_2325_, 2);
lean_inc_ref(v_ngen_2326_);
lean_dec(v___x_2325_);
v_namePrefix_2327_ = lean_ctor_get(v_ngen_2326_, 0);
v_idx_2328_ = lean_ctor_get(v_ngen_2326_, 1);
v_isSharedCheck_2358_ = !lean_is_exclusive(v_ngen_2326_);
if (v_isSharedCheck_2358_ == 0)
{
v___x_2330_ = v_ngen_2326_;
v_isShared_2331_ = v_isSharedCheck_2358_;
goto v_resetjp_2329_;
}
else
{
lean_inc(v_idx_2328_);
lean_inc(v_namePrefix_2327_);
lean_dec(v_ngen_2326_);
v___x_2330_ = lean_box(0);
v_isShared_2331_ = v_isSharedCheck_2358_;
goto v_resetjp_2329_;
}
v_resetjp_2329_:
{
lean_object* v_r_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2336_; 
lean_inc(v_idx_2328_);
lean_inc(v_namePrefix_2327_);
v_r_2332_ = l_Lean_Name_num___override(v_namePrefix_2327_, v_idx_2328_);
v___x_2333_ = lean_unsigned_to_nat(1u);
v___x_2334_ = lean_nat_add(v_idx_2328_, v___x_2333_);
lean_dec(v_idx_2328_);
if (v_isShared_2331_ == 0)
{
lean_ctor_set(v___x_2330_, 1, v___x_2334_);
v___x_2336_ = v___x_2330_;
goto v_reusejp_2335_;
}
else
{
lean_object* v_reuseFailAlloc_2357_; 
v_reuseFailAlloc_2357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2357_, 0, v_namePrefix_2327_);
lean_ctor_set(v_reuseFailAlloc_2357_, 1, v___x_2334_);
v___x_2336_ = v_reuseFailAlloc_2357_;
goto v_reusejp_2335_;
}
v_reusejp_2335_:
{
lean_object* v___x_2337_; lean_object* v_env_2338_; lean_object* v_nextMacroScope_2339_; lean_object* v_auxDeclNGen_2340_; lean_object* v_traceState_2341_; lean_object* v_cache_2342_; lean_object* v_recordedDeps_2343_; lean_object* v_messages_2344_; lean_object* v_infoState_2345_; lean_object* v_snapshotTasks_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2355_; 
v___x_2337_ = lean_st_ref_take(v___y_2323_);
v_env_2338_ = lean_ctor_get(v___x_2337_, 0);
v_nextMacroScope_2339_ = lean_ctor_get(v___x_2337_, 1);
v_auxDeclNGen_2340_ = lean_ctor_get(v___x_2337_, 3);
v_traceState_2341_ = lean_ctor_get(v___x_2337_, 4);
v_cache_2342_ = lean_ctor_get(v___x_2337_, 5);
v_recordedDeps_2343_ = lean_ctor_get(v___x_2337_, 6);
v_messages_2344_ = lean_ctor_get(v___x_2337_, 7);
v_infoState_2345_ = lean_ctor_get(v___x_2337_, 8);
v_snapshotTasks_2346_ = lean_ctor_get(v___x_2337_, 9);
v_isSharedCheck_2355_ = !lean_is_exclusive(v___x_2337_);
if (v_isSharedCheck_2355_ == 0)
{
lean_object* v_unused_2356_; 
v_unused_2356_ = lean_ctor_get(v___x_2337_, 2);
lean_dec(v_unused_2356_);
v___x_2348_ = v___x_2337_;
v_isShared_2349_ = v_isSharedCheck_2355_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_snapshotTasks_2346_);
lean_inc(v_infoState_2345_);
lean_inc(v_messages_2344_);
lean_inc(v_recordedDeps_2343_);
lean_inc(v_cache_2342_);
lean_inc(v_traceState_2341_);
lean_inc(v_auxDeclNGen_2340_);
lean_inc(v_nextMacroScope_2339_);
lean_inc(v_env_2338_);
lean_dec(v___x_2337_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2355_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___x_2351_; 
if (v_isShared_2349_ == 0)
{
lean_ctor_set(v___x_2348_, 2, v___x_2336_);
v___x_2351_ = v___x_2348_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2354_; 
v_reuseFailAlloc_2354_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2354_, 0, v_env_2338_);
lean_ctor_set(v_reuseFailAlloc_2354_, 1, v_nextMacroScope_2339_);
lean_ctor_set(v_reuseFailAlloc_2354_, 2, v___x_2336_);
lean_ctor_set(v_reuseFailAlloc_2354_, 3, v_auxDeclNGen_2340_);
lean_ctor_set(v_reuseFailAlloc_2354_, 4, v_traceState_2341_);
lean_ctor_set(v_reuseFailAlloc_2354_, 5, v_cache_2342_);
lean_ctor_set(v_reuseFailAlloc_2354_, 6, v_recordedDeps_2343_);
lean_ctor_set(v_reuseFailAlloc_2354_, 7, v_messages_2344_);
lean_ctor_set(v_reuseFailAlloc_2354_, 8, v_infoState_2345_);
lean_ctor_set(v_reuseFailAlloc_2354_, 9, v_snapshotTasks_2346_);
v___x_2351_ = v_reuseFailAlloc_2354_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
lean_object* v___x_2352_; lean_object* v___x_2353_; 
v___x_2352_ = lean_st_ref_put(v___y_2323_, v___x_2351_);
v___x_2353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2353_, 0, v_r_2332_);
return v___x_2353_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg___boxed(lean_object* v___y_2359_, lean_object* v___y_2360_){
_start:
{
lean_object* v_res_2361_; 
v_res_2361_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(v___y_2359_);
lean_dec(v___y_2359_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_){
_start:
{
lean_object* v___x_2371_; lean_object* v_a_2372_; lean_object* v___x_2374_; uint8_t v_isShared_2375_; uint8_t v_isSharedCheck_2379_; 
v___x_2371_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(v___y_2369_);
v_a_2372_ = lean_ctor_get(v___x_2371_, 0);
v_isSharedCheck_2379_ = !lean_is_exclusive(v___x_2371_);
if (v_isSharedCheck_2379_ == 0)
{
v___x_2374_ = v___x_2371_;
v_isShared_2375_ = v_isSharedCheck_2379_;
goto v_resetjp_2373_;
}
else
{
lean_inc(v_a_2372_);
lean_dec(v___x_2371_);
v___x_2374_ = lean_box(0);
v_isShared_2375_ = v_isSharedCheck_2379_;
goto v_resetjp_2373_;
}
v_resetjp_2373_:
{
lean_object* v___x_2377_; 
if (v_isShared_2375_ == 0)
{
v___x_2377_ = v___x_2374_;
goto v_reusejp_2376_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v_a_2372_);
v___x_2377_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2376_;
}
v_reusejp_2376_:
{
return v___x_2377_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2___boxed(lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_){
_start:
{
lean_object* v_res_2389_; 
v_res_2389_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(v___y_2380_, v___y_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_, v___y_2387_);
lean_dec(v___y_2387_);
lean_dec_ref(v___y_2386_);
lean_dec(v___y_2385_);
lean_dec_ref(v___y_2384_);
lean_dec(v___y_2383_);
lean_dec_ref(v___y_2382_);
lean_dec(v___y_2381_);
lean_dec_ref(v___y_2380_);
return v_res_2389_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7(void){
_start:
{
lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
v___x_2402_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__6));
v___x_2403_ = lean_box(1);
v___x_2404_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_2403_, v___x_2402_);
return v___x_2404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn(lean_object* v_lvl_2405_, lean_object* v_exType_2406_, lean_object* v_binderName_x3f_2407_, lean_object* v_eps_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_){
_start:
{
lean_object* v___x_2418_; lean_object* v___y_2420_; lean_object* v___y_2421_; uint8_t v___y_2422_; lean_object* v___y_2423_; lean_object* v___y_2424_; uint8_t v___y_2425_; lean_object* v___y_2426_; uint8_t v___y_2427_; lean_object* v___y_2428_; lean_object* v___y_2502_; lean_object* v___y_2503_; lean_object* v___y_2544_; lean_object* v___y_2545_; lean_object* v___y_2546_; lean_object* v___y_2547_; lean_object* v___y_2548_; lean_object* v___y_2549_; lean_object* v___y_2552_; lean_object* v___y_2553_; lean_object* v___y_2554_; lean_object* v___y_2555_; lean_object* v___y_2556_; lean_object* v___y_2557_; lean_object* v_a_2560_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; 
v___x_2418_ = lean_unsigned_to_nat(0u);
v___x_2567_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__6));
v___x_2568_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__7);
v___x_2569_ = lean_st_mk_ref(v___x_2568_);
lean_inc_ref(v_eps_2408_);
v___x_2570_ = l_Lean_Expr_collectFVars(v_eps_2408_, v___x_2569_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_);
if (lean_obj_tag(v___x_2570_) == 0)
{
lean_object* v___x_2571_; lean_object* v_fvarIds_2572_; lean_object* v___x_2573_; uint8_t v___x_2574_; 
lean_dec_ref_known(v___x_2570_, 1);
v___x_2571_ = lean_st_ref_get(v___x_2569_);
lean_dec(v___x_2569_);
v_fvarIds_2572_ = lean_ctor_get(v___x_2571_, 2);
lean_inc_ref(v_fvarIds_2572_);
lean_dec(v___x_2571_);
v___x_2573_ = lean_array_get_size(v_fvarIds_2572_);
v___x_2574_ = lean_nat_dec_lt(v___x_2418_, v___x_2573_);
if (v___x_2574_ == 0)
{
lean_dec_ref(v_fvarIds_2572_);
v_a_2560_ = v___x_2567_;
goto v___jp_2559_;
}
else
{
size_t v___x_2575_; size_t v___x_2576_; lean_object* v___x_2577_; 
v___x_2575_ = ((size_t)0ULL);
v___x_2576_ = lean_usize_of_nat(v___x_2573_);
v___x_2577_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(v_fvarIds_2572_, v___x_2575_, v___x_2576_, v___x_2567_, v_a_2409_);
lean_dec_ref(v_fvarIds_2572_);
if (lean_obj_tag(v___x_2577_) == 0)
{
lean_object* v_a_2578_; 
v_a_2578_ = lean_ctor_get(v___x_2577_, 0);
lean_inc(v_a_2578_);
lean_dec_ref_known(v___x_2577_, 1);
v_a_2560_ = v_a_2578_;
goto v___jp_2559_;
}
else
{
lean_object* v_a_2579_; lean_object* v___x_2581_; uint8_t v_isShared_2582_; uint8_t v_isSharedCheck_2586_; 
lean_dec_ref(v_eps_2408_);
lean_dec(v_binderName_x3f_2407_);
lean_dec_ref(v_exType_2406_);
lean_dec(v_lvl_2405_);
v_a_2579_ = lean_ctor_get(v___x_2577_, 0);
v_isSharedCheck_2586_ = !lean_is_exclusive(v___x_2577_);
if (v_isSharedCheck_2586_ == 0)
{
v___x_2581_ = v___x_2577_;
v_isShared_2582_ = v_isSharedCheck_2586_;
goto v_resetjp_2580_;
}
else
{
lean_inc(v_a_2579_);
lean_dec(v___x_2577_);
v___x_2581_ = lean_box(0);
v_isShared_2582_ = v_isSharedCheck_2586_;
goto v_resetjp_2580_;
}
v_resetjp_2580_:
{
lean_object* v___x_2584_; 
if (v_isShared_2582_ == 0)
{
v___x_2584_ = v___x_2581_;
goto v_reusejp_2583_;
}
else
{
lean_object* v_reuseFailAlloc_2585_; 
v_reuseFailAlloc_2585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2585_, 0, v_a_2579_);
v___x_2584_ = v_reuseFailAlloc_2585_;
goto v_reusejp_2583_;
}
v_reusejp_2583_:
{
return v___x_2584_;
}
}
}
}
}
else
{
lean_object* v_a_2587_; lean_object* v___x_2589_; uint8_t v_isShared_2590_; uint8_t v_isSharedCheck_2594_; 
lean_dec(v___x_2569_);
lean_dec_ref(v_eps_2408_);
lean_dec(v_binderName_x3f_2407_);
lean_dec_ref(v_exType_2406_);
lean_dec(v_lvl_2405_);
v_a_2587_ = lean_ctor_get(v___x_2570_, 0);
v_isSharedCheck_2594_ = !lean_is_exclusive(v___x_2570_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2589_ = v___x_2570_;
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
else
{
lean_inc(v_a_2587_);
lean_dec(v___x_2570_);
v___x_2589_ = lean_box(0);
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
v_resetjp_2588_:
{
lean_object* v___x_2592_; 
if (v_isShared_2590_ == 0)
{
v___x_2592_ = v___x_2589_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_a_2587_);
v___x_2592_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
return v___x_2592_;
}
}
}
v___jp_2419_:
{
uint8_t v___x_2429_; uint8_t v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; 
v___x_2429_ = 0;
v___x_2430_ = 0;
lean_inc(v___y_2421_);
v___x_2431_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2431_, 0, v___x_2418_);
lean_ctor_set(v___x_2431_, 1, v___y_2421_);
lean_ctor_set(v___x_2431_, 2, v___y_2428_);
lean_ctor_set(v___x_2431_, 3, v___y_2426_);
lean_ctor_set_uint8(v___x_2431_, sizeof(void*)*4, v___x_2429_);
lean_ctor_set_uint8(v___x_2431_, sizeof(void*)*4 + 1, v___x_2430_);
v___x_2432_ = l_Lean_mkFVar(v___y_2421_);
v___x_2433_ = l_Lean_mkAppN(v___x_2432_, v___y_2420_);
v___x_2434_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(v_a_2409_, v_a_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_);
if (lean_obj_tag(v___x_2434_) == 0)
{
lean_object* v_a_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; 
v_a_2435_ = lean_ctor_get(v___x_2434_, 0);
lean_inc(v_a_2435_);
lean_dec_ref_known(v___x_2434_, 1);
v___x_2436_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__1));
v___x_2437_ = lean_box(0);
v___x_2438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2438_, 0, v_lvl_2405_);
lean_ctor_set(v___x_2438_, 1, v___x_2437_);
lean_inc_ref(v___x_2438_);
v___x_2439_ = l_Lean_mkConst(v___x_2436_, v___x_2438_);
lean_inc_ref(v___x_2433_);
lean_inc_ref(v_eps_2408_);
lean_inc_ref(v_exType_2406_);
v___x_2440_ = l_Lean_mkApp3(v___x_2439_, v_exType_2406_, v_eps_2408_, v___x_2433_);
v___x_2441_ = l_Lean_Meta_mkForallFVars(v___y_2420_, v___x_2440_, v___y_2425_, v___y_2427_, v___y_2427_, v___y_2422_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_);
if (lean_obj_tag(v___x_2441_) == 0)
{
lean_object* v_a_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; 
v_a_2442_ = lean_ctor_get(v___x_2441_, 0);
lean_inc(v_a_2442_);
lean_dec_ref_known(v___x_2441_, 1);
v___x_2443_ = lean_box(0);
lean_inc(v_a_2435_);
v___x_2444_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2444_, 0, v___y_2424_);
lean_ctor_set(v___x_2444_, 1, v_a_2435_);
lean_ctor_set(v___x_2444_, 2, v___x_2443_);
lean_ctor_set(v___x_2444_, 3, v_a_2442_);
lean_ctor_set_uint8(v___x_2444_, sizeof(void*)*4, v___x_2429_);
lean_ctor_set_uint8(v___x_2444_, sizeof(void*)*4 + 1, v___x_2430_);
v___x_2445_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__3));
v___x_2446_ = l_Lean_mkConst(v___x_2445_, v___x_2438_);
v___x_2447_ = l_Lean_mkAppB(v___x_2446_, v_exType_2406_, v_eps_2408_);
v___x_2448_ = l_Lean_Meta_mkLambdaFVars(v___y_2420_, v___x_2447_, v___y_2425_, v___y_2427_, v___y_2425_, v___y_2427_, v___y_2422_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_);
if (lean_obj_tag(v___x_2448_) == 0)
{
lean_object* v_a_2449_; lean_object* v___x_2451_; uint8_t v_isShared_2452_; uint8_t v_isSharedCheck_2476_; 
v_a_2449_ = lean_ctor_get(v___x_2448_, 0);
v_isSharedCheck_2476_ = !lean_is_exclusive(v___x_2448_);
if (v_isSharedCheck_2476_ == 0)
{
v___x_2451_ = v___x_2448_;
v_isShared_2452_ = v_isSharedCheck_2476_;
goto v_resetjp_2450_;
}
else
{
lean_inc(v_a_2449_);
lean_dec(v___x_2448_);
v___x_2451_ = lean_box(0);
v_isShared_2452_ = v_isSharedCheck_2476_;
goto v_resetjp_2450_;
}
v_resetjp_2450_:
{
lean_object* v___x_2453_; lean_object* v_skFnDecls_2454_; lean_object* v_skFnValues_2455_; lean_object* v_skHypDecls_2456_; lean_object* v_skHypProofs_2457_; lean_object* v___x_2459_; uint8_t v_isShared_2460_; uint8_t v_isSharedCheck_2475_; 
v___x_2453_ = lean_st_ref_take(v_a_2410_);
v_skFnDecls_2454_ = lean_ctor_get(v___x_2453_, 0);
v_skFnValues_2455_ = lean_ctor_get(v___x_2453_, 1);
v_skHypDecls_2456_ = lean_ctor_get(v___x_2453_, 2);
v_skHypProofs_2457_ = lean_ctor_get(v___x_2453_, 3);
v_isSharedCheck_2475_ = !lean_is_exclusive(v___x_2453_);
if (v_isSharedCheck_2475_ == 0)
{
v___x_2459_ = v___x_2453_;
v_isShared_2460_ = v_isSharedCheck_2475_;
goto v_resetjp_2458_;
}
else
{
lean_inc(v_skHypProofs_2457_);
lean_inc(v_skHypDecls_2456_);
lean_inc(v_skFnValues_2455_);
lean_inc(v_skFnDecls_2454_);
lean_dec(v___x_2453_);
v___x_2459_ = lean_box(0);
v_isShared_2460_ = v_isSharedCheck_2475_;
goto v_resetjp_2458_;
}
v_resetjp_2458_:
{
lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2466_; 
v___x_2461_ = lean_array_push(v_skFnDecls_2454_, v___x_2431_);
v___x_2462_ = lean_array_push(v_skFnValues_2455_, v___y_2423_);
v___x_2463_ = lean_array_push(v_skHypDecls_2456_, v___x_2444_);
v___x_2464_ = lean_array_push(v_skHypProofs_2457_, v_a_2449_);
if (v_isShared_2460_ == 0)
{
lean_ctor_set(v___x_2459_, 3, v___x_2464_);
lean_ctor_set(v___x_2459_, 2, v___x_2463_);
lean_ctor_set(v___x_2459_, 1, v___x_2462_);
lean_ctor_set(v___x_2459_, 0, v___x_2461_);
v___x_2466_ = v___x_2459_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v___x_2461_);
lean_ctor_set(v_reuseFailAlloc_2474_, 1, v___x_2462_);
lean_ctor_set(v_reuseFailAlloc_2474_, 2, v___x_2463_);
lean_ctor_set(v_reuseFailAlloc_2474_, 3, v___x_2464_);
v___x_2466_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2472_; 
v___x_2467_ = lean_st_ref_put(v_a_2410_, v___x_2466_);
v___x_2468_ = l_Lean_mkFVar(v_a_2435_);
v___x_2469_ = l_Lean_mkAppN(v___x_2468_, v___y_2420_);
lean_dec_ref(v___y_2420_);
v___x_2470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2470_, 0, v___x_2433_);
lean_ctor_set(v___x_2470_, 1, v___x_2469_);
if (v_isShared_2452_ == 0)
{
lean_ctor_set(v___x_2451_, 0, v___x_2470_);
v___x_2472_ = v___x_2451_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2473_; 
v_reuseFailAlloc_2473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2473_, 0, v___x_2470_);
v___x_2472_ = v_reuseFailAlloc_2473_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
return v___x_2472_;
}
}
}
}
}
else
{
lean_object* v_a_2477_; lean_object* v___x_2479_; uint8_t v_isShared_2480_; uint8_t v_isSharedCheck_2484_; 
lean_dec_ref_known(v___x_2444_, 4);
lean_dec(v_a_2435_);
lean_dec_ref(v___x_2433_);
lean_dec_ref_known(v___x_2431_, 4);
lean_dec_ref(v___y_2423_);
lean_dec_ref(v___y_2420_);
v_a_2477_ = lean_ctor_get(v___x_2448_, 0);
v_isSharedCheck_2484_ = !lean_is_exclusive(v___x_2448_);
if (v_isSharedCheck_2484_ == 0)
{
v___x_2479_ = v___x_2448_;
v_isShared_2480_ = v_isSharedCheck_2484_;
goto v_resetjp_2478_;
}
else
{
lean_inc(v_a_2477_);
lean_dec(v___x_2448_);
v___x_2479_ = lean_box(0);
v_isShared_2480_ = v_isSharedCheck_2484_;
goto v_resetjp_2478_;
}
v_resetjp_2478_:
{
lean_object* v___x_2482_; 
if (v_isShared_2480_ == 0)
{
v___x_2482_ = v___x_2479_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v_a_2477_);
v___x_2482_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
return v___x_2482_;
}
}
}
}
else
{
lean_object* v_a_2485_; lean_object* v___x_2487_; uint8_t v_isShared_2488_; uint8_t v_isSharedCheck_2492_; 
lean_dec_ref_known(v___x_2438_, 2);
lean_dec(v_a_2435_);
lean_dec_ref(v___x_2433_);
lean_dec_ref_known(v___x_2431_, 4);
lean_dec(v___y_2424_);
lean_dec_ref(v___y_2423_);
lean_dec_ref(v___y_2420_);
lean_dec_ref(v_eps_2408_);
lean_dec_ref(v_exType_2406_);
v_a_2485_ = lean_ctor_get(v___x_2441_, 0);
v_isSharedCheck_2492_ = !lean_is_exclusive(v___x_2441_);
if (v_isSharedCheck_2492_ == 0)
{
v___x_2487_ = v___x_2441_;
v_isShared_2488_ = v_isSharedCheck_2492_;
goto v_resetjp_2486_;
}
else
{
lean_inc(v_a_2485_);
lean_dec(v___x_2441_);
v___x_2487_ = lean_box(0);
v_isShared_2488_ = v_isSharedCheck_2492_;
goto v_resetjp_2486_;
}
v_resetjp_2486_:
{
lean_object* v___x_2490_; 
if (v_isShared_2488_ == 0)
{
v___x_2490_ = v___x_2487_;
goto v_reusejp_2489_;
}
else
{
lean_object* v_reuseFailAlloc_2491_; 
v_reuseFailAlloc_2491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2491_, 0, v_a_2485_);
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
else
{
lean_object* v_a_2493_; lean_object* v___x_2495_; uint8_t v_isShared_2496_; uint8_t v_isSharedCheck_2500_; 
lean_dec_ref(v___x_2433_);
lean_dec_ref_known(v___x_2431_, 4);
lean_dec(v___y_2424_);
lean_dec_ref(v___y_2423_);
lean_dec_ref(v___y_2420_);
lean_dec_ref(v_eps_2408_);
lean_dec_ref(v_exType_2406_);
lean_dec(v_lvl_2405_);
v_a_2493_ = lean_ctor_get(v___x_2434_, 0);
v_isSharedCheck_2500_ = !lean_is_exclusive(v___x_2434_);
if (v_isSharedCheck_2500_ == 0)
{
v___x_2495_ = v___x_2434_;
v_isShared_2496_ = v_isSharedCheck_2500_;
goto v_resetjp_2494_;
}
else
{
lean_inc(v_a_2493_);
lean_dec(v___x_2434_);
v___x_2495_ = lean_box(0);
v_isShared_2496_ = v_isSharedCheck_2500_;
goto v_resetjp_2494_;
}
v_resetjp_2494_:
{
lean_object* v___x_2498_; 
if (v_isShared_2496_ == 0)
{
v___x_2498_ = v___x_2495_;
goto v_reusejp_2497_;
}
else
{
lean_object* v_reuseFailAlloc_2499_; 
v_reuseFailAlloc_2499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2499_, 0, v_a_2493_);
v___x_2498_ = v_reuseFailAlloc_2499_;
goto v_reusejp_2497_;
}
v_reusejp_2497_:
{
return v___x_2498_;
}
}
}
}
v___jp_2501_:
{
size_t v_sz_2504_; size_t v___x_2505_; lean_object* v___x_2506_; uint8_t v___x_2507_; uint8_t v___x_2508_; uint8_t v___x_2509_; lean_object* v___x_2510_; 
v_sz_2504_ = lean_array_size(v___y_2503_);
v___x_2505_ = ((size_t)0ULL);
v___x_2506_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__1(v_sz_2504_, v___x_2505_, v___y_2503_);
v___x_2507_ = 0;
v___x_2508_ = 1;
v___x_2509_ = 1;
lean_inc_ref(v_eps_2408_);
v___x_2510_ = l_Lean_Meta_mkLambdaFVars(v___x_2506_, v_eps_2408_, v___x_2507_, v___x_2508_, v___x_2507_, v___x_2508_, v___x_2509_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_);
if (lean_obj_tag(v___x_2510_) == 0)
{
lean_object* v_a_2511_; lean_object* v___x_2512_; 
v_a_2511_ = lean_ctor_get(v___x_2510_, 0);
lean_inc(v_a_2511_);
lean_dec_ref_known(v___x_2510_, 1);
lean_inc_ref(v_exType_2406_);
v___x_2512_ = l_Lean_Meta_mkForallFVars(v___x_2506_, v_exType_2406_, v___x_2507_, v___x_2508_, v___x_2508_, v___x_2509_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_);
if (lean_obj_tag(v___x_2512_) == 0)
{
lean_object* v_a_2513_; lean_object* v___x_2514_; 
v_a_2513_ = lean_ctor_get(v___x_2512_, 0);
lean_inc(v_a_2513_);
lean_dec_ref_known(v___x_2512_, 1);
v___x_2514_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2(v_a_2409_, v_a_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_);
if (lean_obj_tag(v___x_2514_) == 0)
{
if (lean_obj_tag(v_binderName_x3f_2407_) == 0)
{
lean_object* v_a_2515_; lean_object* v___x_2516_; 
v_a_2515_ = lean_ctor_get(v___x_2514_, 0);
lean_inc(v_a_2515_);
lean_dec_ref_known(v___x_2514_, 1);
v___x_2516_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___closed__5));
v___y_2420_ = v___x_2506_;
v___y_2421_ = v_a_2515_;
v___y_2422_ = v___x_2509_;
v___y_2423_ = v_a_2511_;
v___y_2424_ = v___y_2502_;
v___y_2425_ = v___x_2507_;
v___y_2426_ = v_a_2513_;
v___y_2427_ = v___x_2508_;
v___y_2428_ = v___x_2516_;
goto v___jp_2419_;
}
else
{
lean_object* v_a_2517_; lean_object* v_val_2518_; 
v_a_2517_ = lean_ctor_get(v___x_2514_, 0);
lean_inc(v_a_2517_);
lean_dec_ref_known(v___x_2514_, 1);
v_val_2518_ = lean_ctor_get(v_binderName_x3f_2407_, 0);
lean_inc(v_val_2518_);
lean_dec_ref_known(v_binderName_x3f_2407_, 1);
v___y_2420_ = v___x_2506_;
v___y_2421_ = v_a_2517_;
v___y_2422_ = v___x_2509_;
v___y_2423_ = v_a_2511_;
v___y_2424_ = v___y_2502_;
v___y_2425_ = v___x_2507_;
v___y_2426_ = v_a_2513_;
v___y_2427_ = v___x_2508_;
v___y_2428_ = v_val_2518_;
goto v___jp_2419_;
}
}
else
{
lean_object* v_a_2519_; lean_object* v___x_2521_; uint8_t v_isShared_2522_; uint8_t v_isSharedCheck_2526_; 
lean_dec(v_a_2513_);
lean_dec(v_a_2511_);
lean_dec_ref(v___x_2506_);
lean_dec(v___y_2502_);
lean_dec_ref(v_eps_2408_);
lean_dec(v_binderName_x3f_2407_);
lean_dec_ref(v_exType_2406_);
lean_dec(v_lvl_2405_);
v_a_2519_ = lean_ctor_get(v___x_2514_, 0);
v_isSharedCheck_2526_ = !lean_is_exclusive(v___x_2514_);
if (v_isSharedCheck_2526_ == 0)
{
v___x_2521_ = v___x_2514_;
v_isShared_2522_ = v_isSharedCheck_2526_;
goto v_resetjp_2520_;
}
else
{
lean_inc(v_a_2519_);
lean_dec(v___x_2514_);
v___x_2521_ = lean_box(0);
v_isShared_2522_ = v_isSharedCheck_2526_;
goto v_resetjp_2520_;
}
v_resetjp_2520_:
{
lean_object* v___x_2524_; 
if (v_isShared_2522_ == 0)
{
v___x_2524_ = v___x_2521_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2525_; 
v_reuseFailAlloc_2525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2525_, 0, v_a_2519_);
v___x_2524_ = v_reuseFailAlloc_2525_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
return v___x_2524_;
}
}
}
}
else
{
lean_object* v_a_2527_; lean_object* v___x_2529_; uint8_t v_isShared_2530_; uint8_t v_isSharedCheck_2534_; 
lean_dec(v_a_2511_);
lean_dec_ref(v___x_2506_);
lean_dec(v___y_2502_);
lean_dec_ref(v_eps_2408_);
lean_dec(v_binderName_x3f_2407_);
lean_dec_ref(v_exType_2406_);
lean_dec(v_lvl_2405_);
v_a_2527_ = lean_ctor_get(v___x_2512_, 0);
v_isSharedCheck_2534_ = !lean_is_exclusive(v___x_2512_);
if (v_isSharedCheck_2534_ == 0)
{
v___x_2529_ = v___x_2512_;
v_isShared_2530_ = v_isSharedCheck_2534_;
goto v_resetjp_2528_;
}
else
{
lean_inc(v_a_2527_);
lean_dec(v___x_2512_);
v___x_2529_ = lean_box(0);
v_isShared_2530_ = v_isSharedCheck_2534_;
goto v_resetjp_2528_;
}
v_resetjp_2528_:
{
lean_object* v___x_2532_; 
if (v_isShared_2530_ == 0)
{
v___x_2532_ = v___x_2529_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2533_; 
v_reuseFailAlloc_2533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2533_, 0, v_a_2527_);
v___x_2532_ = v_reuseFailAlloc_2533_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
return v___x_2532_;
}
}
}
}
else
{
lean_object* v_a_2535_; lean_object* v___x_2537_; uint8_t v_isShared_2538_; uint8_t v_isSharedCheck_2542_; 
lean_dec_ref(v___x_2506_);
lean_dec(v___y_2502_);
lean_dec_ref(v_eps_2408_);
lean_dec(v_binderName_x3f_2407_);
lean_dec_ref(v_exType_2406_);
lean_dec(v_lvl_2405_);
v_a_2535_ = lean_ctor_get(v___x_2510_, 0);
v_isSharedCheck_2542_ = !lean_is_exclusive(v___x_2510_);
if (v_isSharedCheck_2542_ == 0)
{
v___x_2537_ = v___x_2510_;
v_isShared_2538_ = v_isSharedCheck_2542_;
goto v_resetjp_2536_;
}
else
{
lean_inc(v_a_2535_);
lean_dec(v___x_2510_);
v___x_2537_ = lean_box(0);
v_isShared_2538_ = v_isSharedCheck_2542_;
goto v_resetjp_2536_;
}
v_resetjp_2536_:
{
lean_object* v___x_2540_; 
if (v_isShared_2538_ == 0)
{
v___x_2540_ = v___x_2537_;
goto v_reusejp_2539_;
}
else
{
lean_object* v_reuseFailAlloc_2541_; 
v_reuseFailAlloc_2541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2541_, 0, v_a_2535_);
v___x_2540_ = v_reuseFailAlloc_2541_;
goto v_reusejp_2539_;
}
v_reusejp_2539_:
{
return v___x_2540_;
}
}
}
}
v___jp_2543_:
{
lean_object* v___x_2550_; 
v___x_2550_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___y_2544_, v___y_2547_, v___y_2546_, v___y_2545_, v___y_2549_);
lean_dec(v___y_2549_);
lean_dec(v___y_2547_);
v___y_2502_ = v___y_2548_;
v___y_2503_ = v___x_2550_;
goto v___jp_2501_;
}
v___jp_2551_:
{
uint8_t v___x_2558_; 
v___x_2558_ = lean_nat_dec_le(v___y_2557_, v___y_2555_);
if (v___x_2558_ == 0)
{
lean_dec(v___y_2555_);
lean_inc(v___y_2557_);
v___y_2544_ = v___y_2552_;
v___y_2545_ = v___y_2557_;
v___y_2546_ = v___y_2553_;
v___y_2547_ = v___y_2554_;
v___y_2548_ = v___y_2556_;
v___y_2549_ = v___y_2557_;
goto v___jp_2543_;
}
else
{
v___y_2544_ = v___y_2552_;
v___y_2545_ = v___y_2557_;
v___y_2546_ = v___y_2553_;
v___y_2547_ = v___y_2554_;
v___y_2548_ = v___y_2556_;
v___y_2549_ = v___y_2555_;
goto v___jp_2543_;
}
}
v___jp_2559_:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; uint8_t v___x_2563_; 
v___x_2561_ = lean_unsigned_to_nat(1u);
v___x_2562_ = lean_array_get_size(v_a_2560_);
v___x_2563_ = lean_nat_dec_eq(v___x_2562_, v___x_2418_);
if (v___x_2563_ == 0)
{
lean_object* v_universalFVars_2564_; lean_object* v___x_2565_; uint8_t v___x_2566_; 
v_universalFVars_2564_ = lean_ctor_get(v_a_2409_, 0);
v___x_2565_ = lean_nat_sub(v___x_2562_, v___x_2561_);
v___x_2566_ = lean_nat_dec_le(v___x_2418_, v___x_2565_);
if (v___x_2566_ == 0)
{
lean_inc(v___x_2565_);
v___y_2552_ = v_universalFVars_2564_;
v___y_2553_ = v_a_2560_;
v___y_2554_ = v___x_2562_;
v___y_2555_ = v___x_2565_;
v___y_2556_ = v___x_2561_;
v___y_2557_ = v___x_2565_;
goto v___jp_2551_;
}
else
{
v___y_2552_ = v_universalFVars_2564_;
v___y_2553_ = v_a_2560_;
v___y_2554_ = v___x_2562_;
v___y_2555_ = v___x_2565_;
v___y_2556_ = v___x_2561_;
v___y_2557_ = v___x_2418_;
goto v___jp_2551_;
}
}
else
{
v___y_2502_ = v___x_2561_;
v___y_2503_ = v_a_2560_;
goto v___jp_2501_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn___boxed(lean_object* v_lvl_2595_, lean_object* v_exType_2596_, lean_object* v_binderName_x3f_2597_, lean_object* v_eps_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_, lean_object* v_a_2601_, lean_object* v_a_2602_, lean_object* v_a_2603_, lean_object* v_a_2604_, lean_object* v_a_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_){
_start:
{
lean_object* v_res_2608_; 
v_res_2608_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn(v_lvl_2595_, v_exType_2596_, v_binderName_x3f_2597_, v_eps_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_, v_a_2603_, v_a_2604_, v_a_2605_, v_a_2606_);
lean_dec(v_a_2606_);
lean_dec_ref(v_a_2605_);
lean_dec(v_a_2604_);
lean_dec_ref(v_a_2603_);
lean_dec(v_a_2602_);
lean_dec_ref(v_a_2601_);
lean_dec(v_a_2600_);
lean_dec_ref(v_a_2599_);
return v_res_2608_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0(lean_object* v_00_u03b2_2609_, lean_object* v_k_2610_, lean_object* v_t_2611_){
_start:
{
uint8_t v___x_2612_; 
v___x_2612_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___redArg(v_k_2610_, v_t_2611_);
return v___x_2612_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0___boxed(lean_object* v_00_u03b2_2613_, lean_object* v_k_2614_, lean_object* v_t_2615_){
_start:
{
uint8_t v_res_2616_; lean_object* v_r_2617_; 
v_res_2616_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__0(v_00_u03b2_2613_, v_k_2614_, v_t_2615_);
lean_dec(v_t_2615_);
lean_dec(v_k_2614_);
v_r_2617_ = lean_box(v_res_2616_);
return v_r_2617_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2(lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_){
_start:
{
lean_object* v___x_2627_; 
v___x_2627_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___redArg(v___y_2625_);
return v___x_2627_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2___boxed(lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_){
_start:
{
lean_object* v_res_2637_; 
v_res_2637_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__2_spec__2(v___y_2628_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
lean_dec(v___y_2635_);
lean_dec_ref(v___y_2634_);
lean_dec(v___y_2633_);
lean_dec_ref(v___y_2632_);
lean_dec(v___y_2631_);
lean_dec_ref(v___y_2630_);
lean_dec(v___y_2629_);
lean_dec_ref(v___y_2628_);
return v_res_2637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4(lean_object* v___x_2638_, lean_object* v_n_2639_, lean_object* v_as_2640_, lean_object* v_lo_2641_, lean_object* v_hi_2642_, lean_object* v_w_2643_, lean_object* v_hlo_2644_, lean_object* v_hhi_2645_){
_start:
{
lean_object* v___x_2646_; 
v___x_2646_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___redArg(v___x_2638_, v_n_2639_, v_as_2640_, v_lo_2641_, v_hi_2642_);
return v___x_2646_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4___boxed(lean_object* v___x_2647_, lean_object* v_n_2648_, lean_object* v_as_2649_, lean_object* v_lo_2650_, lean_object* v_hi_2651_, lean_object* v_w_2652_, lean_object* v_hlo_2653_, lean_object* v_hhi_2654_){
_start:
{
lean_object* v_res_2655_; 
v_res_2655_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4(v___x_2647_, v_n_2648_, v_as_2649_, v_lo_2650_, v_hi_2651_, v_w_2652_, v_hlo_2653_, v_hhi_2654_);
lean_dec(v_hi_2651_);
lean_dec(v_n_2648_);
lean_dec(v___x_2647_);
return v_res_2655_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5(lean_object* v_as_2656_, size_t v_i_2657_, size_t v_stop_2658_, lean_object* v_b_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_){
_start:
{
lean_object* v___x_2669_; 
v___x_2669_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___redArg(v_as_2656_, v_i_2657_, v_stop_2658_, v_b_2659_, v___y_2660_);
return v___x_2669_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5___boxed(lean_object* v_as_2670_, lean_object* v_i_2671_, lean_object* v_stop_2672_, lean_object* v_b_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_){
_start:
{
size_t v_i_boxed_2683_; size_t v_stop_boxed_2684_; lean_object* v_res_2685_; 
v_i_boxed_2683_ = lean_unbox_usize(v_i_2671_);
lean_dec(v_i_2671_);
v_stop_boxed_2684_ = lean_unbox_usize(v_stop_2672_);
lean_dec(v_stop_2672_);
v_res_2685_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__5(v_as_2670_, v_i_boxed_2683_, v_stop_boxed_2684_, v_b_2673_, v___y_2674_, v___y_2675_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_, v___y_2680_, v___y_2681_);
lean_dec(v___y_2681_);
lean_dec_ref(v___y_2680_);
lean_dec(v___y_2679_);
lean_dec_ref(v___y_2678_);
lean_dec(v___y_2677_);
lean_dec_ref(v___y_2676_);
lean_dec(v___y_2675_);
lean_dec_ref(v___y_2674_);
lean_dec_ref(v_as_2670_);
return v_res_2685_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6(lean_object* v___x_2686_, lean_object* v_n_2687_, lean_object* v_lo_2688_, lean_object* v_hi_2689_, lean_object* v_hhi_2690_, lean_object* v_pivot_2691_, lean_object* v_as_2692_, lean_object* v_i_2693_, lean_object* v_k_2694_, lean_object* v_ilo_2695_, lean_object* v_ik_2696_, lean_object* v_w_2697_){
_start:
{
lean_object* v___x_2698_; 
v___x_2698_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6___redArg(v___x_2686_, v_hi_2689_, v_pivot_2691_, v_as_2692_, v_i_2693_, v_k_2694_);
return v___x_2698_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6___boxed(lean_object* v___x_2699_, lean_object* v_n_2700_, lean_object* v_lo_2701_, lean_object* v_hi_2702_, lean_object* v_hhi_2703_, lean_object* v_pivot_2704_, lean_object* v_as_2705_, lean_object* v_i_2706_, lean_object* v_k_2707_, lean_object* v_ilo_2708_, lean_object* v_ik_2709_, lean_object* v_w_2710_){
_start:
{
lean_object* v_res_2711_; 
v_res_2711_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn_spec__4_spec__6(v___x_2699_, v_n_2700_, v_lo_2701_, v_hi_2702_, v_hhi_2703_, v_pivot_2704_, v_as_2705_, v_i_2706_, v_k_2707_, v_ilo_2708_, v_ik_2709_, v_w_2710_);
lean_dec(v_pivot_2704_);
lean_dec(v_hi_2702_);
lean_dec(v_lo_2701_);
lean_dec(v_n_2700_);
lean_dec(v___x_2699_);
return v_res_2711_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2(void){
_start:
{
lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2715_ = lean_unsigned_to_nat(1u);
v___x_2716_ = l_Lean_Level_ofNat(v___x_2715_);
return v___x_2716_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; 
v___x_2717_ = lean_box(0);
v___x_2718_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2);
v___x_2719_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2719_, 0, v___x_2718_);
lean_ctor_set(v___x_2719_, 1, v___x_2717_);
return v___x_2719_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4(void){
_start:
{
lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; 
v___x_2720_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3);
v___x_2721_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__2);
v___x_2722_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2722_, 0, v___x_2721_);
lean_ctor_set(v___x_2722_, 1, v___x_2720_);
return v___x_2722_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5(void){
_start:
{
lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; 
v___x_2723_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4);
v___x_2724_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__1));
v___x_2725_ = l_Lean_mkConst(v___x_2724_, v___x_2723_);
return v___x_2725_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0(lean_object* v_prop_2726_, lean_object* v_propToProp_2727_, lean_object* v_lhs_2728_, lean_object* v_lhs_x27_2729_, lean_object* v_op_2730_, lean_object* v_lhsEq_2731_){
_start:
{
lean_object* v___x_2732_; lean_object* v___x_2733_; 
v___x_2732_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5);
v___x_2733_ = l_Lean_mkApp6(v___x_2732_, v_prop_2726_, v_propToProp_2727_, v_lhs_2728_, v_lhs_x27_2729_, v_op_2730_, v_lhsEq_2731_);
return v___x_2733_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0(void){
_start:
{
lean_object* v___x_2734_; lean_object* v___x_2735_; 
v___x_2734_ = lean_unsigned_to_nat(0u);
v___x_2735_ = l_Lean_Level_ofNat(v___x_2734_);
return v___x_2735_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1(void){
_start:
{
lean_object* v___x_2736_; lean_object* v_prop_2737_; 
v___x_2736_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0);
v_prop_2737_ = l_Lean_mkSort(v___x_2736_);
return v_prop_2737_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4(void){
_start:
{
lean_object* v_prop_2741_; uint8_t v___x_2742_; lean_object* v___x_2743_; lean_object* v_propToProp_2744_; 
v_prop_2741_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1);
v___x_2742_ = 0;
v___x_2743_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__3));
v_propToProp_2744_ = l_Lean_mkForall(v___x_2743_, v___x_2742_, v_prop_2741_, v_prop_2741_);
return v_propToProp_2744_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7(void){
_start:
{
lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; 
v___x_2748_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4);
v___x_2749_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__6));
v___x_2750_ = l_Lean_mkConst(v___x_2749_, v___x_2748_);
return v___x_2750_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10(void){
_start:
{
lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; 
v___x_2754_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__4);
v___x_2755_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__9));
v___x_2756_ = l_Lean_mkConst(v___x_2755_, v___x_2754_);
return v___x_2756_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082(lean_object* v_op_2757_, lean_object* v_lhs_2758_, lean_object* v_lhs_x27_2759_, lean_object* v_rhs_2760_, lean_object* v_rhs_x27_2761_, lean_object* v_lhsEq_x3f_2762_, lean_object* v_rhsEq_x3f_2763_){
_start:
{
lean_object* v_prop_2764_; lean_object* v_propToProp_2765_; 
v_prop_2764_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1);
v_propToProp_2765_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__4);
if (lean_obj_tag(v_lhsEq_x3f_2762_) == 0)
{
lean_dec_ref(v_lhs_x27_2759_);
if (lean_obj_tag(v_rhsEq_x3f_2763_) == 0)
{
lean_dec_ref(v_rhs_x27_2761_);
lean_dec_ref(v_rhs_2760_);
lean_dec_ref(v_lhs_2758_);
lean_dec_ref(v_op_2757_);
return v_rhsEq_x3f_2763_;
}
else
{
lean_object* v_val_2766_; lean_object* v___x_2768_; uint8_t v_isShared_2769_; uint8_t v_isSharedCheck_2776_; 
v_val_2766_ = lean_ctor_get(v_rhsEq_x3f_2763_, 0);
v_isSharedCheck_2776_ = !lean_is_exclusive(v_rhsEq_x3f_2763_);
if (v_isSharedCheck_2776_ == 0)
{
v___x_2768_ = v_rhsEq_x3f_2763_;
v_isShared_2769_ = v_isSharedCheck_2776_;
goto v_resetjp_2767_;
}
else
{
lean_inc(v_val_2766_);
lean_dec(v_rhsEq_x3f_2763_);
v___x_2768_ = lean_box(0);
v_isShared_2769_ = v_isSharedCheck_2776_;
goto v_resetjp_2767_;
}
v_resetjp_2767_:
{
lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2774_; 
v___x_2770_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__5);
v___x_2771_ = l_Lean_Expr_app___override(v_op_2757_, v_lhs_2758_);
v___x_2772_ = l_Lean_mkApp6(v___x_2770_, v_prop_2764_, v_prop_2764_, v_rhs_2760_, v_rhs_x27_2761_, v___x_2771_, v_val_2766_);
if (v_isShared_2769_ == 0)
{
lean_ctor_set(v___x_2768_, 0, v___x_2772_);
v___x_2774_ = v___x_2768_;
goto v_reusejp_2773_;
}
else
{
lean_object* v_reuseFailAlloc_2775_; 
v_reuseFailAlloc_2775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2775_, 0, v___x_2772_);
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
else
{
if (lean_obj_tag(v_rhsEq_x3f_2763_) == 0)
{
lean_object* v_val_2777_; lean_object* v___x_2779_; uint8_t v_isShared_2780_; uint8_t v_isSharedCheck_2789_; 
lean_dec_ref(v_rhs_x27_2761_);
v_val_2777_ = lean_ctor_get(v_lhsEq_x3f_2762_, 0);
v_isSharedCheck_2789_ = !lean_is_exclusive(v_lhsEq_x3f_2762_);
if (v_isSharedCheck_2789_ == 0)
{
v___x_2779_ = v_lhsEq_x3f_2762_;
v_isShared_2780_ = v_isSharedCheck_2789_;
goto v_resetjp_2778_;
}
else
{
lean_inc(v_val_2777_);
lean_dec(v_lhsEq_x3f_2762_);
v___x_2779_ = lean_box(0);
v_isShared_2780_ = v_isSharedCheck_2789_;
goto v_resetjp_2778_;
}
v_resetjp_2778_:
{
lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2787_; 
v___x_2781_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__7);
lean_inc_ref(v_lhs_2758_);
lean_inc_ref_n(v_op_2757_, 2);
v___x_2782_ = l_Lean_Expr_app___override(v_op_2757_, v_lhs_2758_);
lean_inc_ref(v_lhs_x27_2759_);
v___x_2783_ = l_Lean_Expr_app___override(v_op_2757_, v_lhs_x27_2759_);
v___x_2784_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0(v_prop_2764_, v_propToProp_2765_, v_lhs_2758_, v_lhs_x27_2759_, v_op_2757_, v_val_2777_);
v___x_2785_ = l_Lean_mkApp6(v___x_2781_, v_prop_2764_, v_prop_2764_, v___x_2782_, v___x_2783_, v___x_2784_, v_rhs_2760_);
if (v_isShared_2780_ == 0)
{
lean_ctor_set(v___x_2779_, 0, v___x_2785_);
v___x_2787_ = v___x_2779_;
goto v_reusejp_2786_;
}
else
{
lean_object* v_reuseFailAlloc_2788_; 
v_reuseFailAlloc_2788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2788_, 0, v___x_2785_);
v___x_2787_ = v_reuseFailAlloc_2788_;
goto v_reusejp_2786_;
}
v_reusejp_2786_:
{
return v___x_2787_;
}
}
}
else
{
lean_object* v_val_2790_; lean_object* v_val_2791_; lean_object* v___x_2793_; uint8_t v_isShared_2794_; uint8_t v_isSharedCheck_2803_; 
v_val_2790_ = lean_ctor_get(v_lhsEq_x3f_2762_, 0);
lean_inc(v_val_2790_);
lean_dec_ref_known(v_lhsEq_x3f_2762_, 1);
v_val_2791_ = lean_ctor_get(v_rhsEq_x3f_2763_, 0);
v_isSharedCheck_2803_ = !lean_is_exclusive(v_rhsEq_x3f_2763_);
if (v_isSharedCheck_2803_ == 0)
{
v___x_2793_ = v_rhsEq_x3f_2763_;
v_isShared_2794_ = v_isSharedCheck_2803_;
goto v_resetjp_2792_;
}
else
{
lean_inc(v_val_2791_);
lean_dec(v_rhsEq_x3f_2763_);
v___x_2793_ = lean_box(0);
v_isShared_2794_ = v_isSharedCheck_2803_;
goto v_resetjp_2792_;
}
v_resetjp_2792_:
{
lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2801_; 
v___x_2795_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__10);
lean_inc_ref(v_lhs_2758_);
lean_inc_ref_n(v_op_2757_, 2);
v___x_2796_ = l_Lean_Expr_app___override(v_op_2757_, v_lhs_2758_);
lean_inc_ref(v_lhs_x27_2759_);
v___x_2797_ = l_Lean_Expr_app___override(v_op_2757_, v_lhs_x27_2759_);
v___x_2798_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0(v_prop_2764_, v_propToProp_2765_, v_lhs_2758_, v_lhs_x27_2759_, v_op_2757_, v_val_2790_);
v___x_2799_ = l_Lean_mkApp8(v___x_2795_, v_prop_2764_, v_prop_2764_, v___x_2796_, v___x_2797_, v_rhs_2760_, v_rhs_x27_2761_, v___x_2798_, v_val_2791_);
if (v_isShared_2794_ == 0)
{
lean_ctor_set(v___x_2793_, 0, v___x_2799_);
v___x_2801_ = v___x_2793_;
goto v_reusejp_2800_;
}
else
{
lean_object* v_reuseFailAlloc_2802_; 
v_reuseFailAlloc_2802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2802_, 0, v___x_2799_);
v___x_2801_ = v_reuseFailAlloc_2802_;
goto v_reusejp_2800_;
}
v_reusejp_2800_:
{
return v___x_2801_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(lean_object* v_declName_2804_, lean_object* v_us_2805_, lean_object* v___y_2806_){
_start:
{
lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2808_ = l_Lean_Expr_const___override(v_declName_2804_, v_us_2805_);
v___x_2809_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2808_, v___y_2806_);
return v___x_2809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg___boxed(lean_object* v_declName_2810_, lean_object* v_us_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_){
_start:
{
lean_object* v_res_2814_; 
v_res_2814_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(v_declName_2810_, v_us_2811_, v___y_2812_);
lean_dec(v___y_2812_);
return v_res_2814_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7(lean_object* v_msgData_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_){
_start:
{
lean_object* v___x_2821_; lean_object* v_env_2822_; uint8_t v___x_2823_; lean_object* v_env_2824_; lean_object* v___x_2825_; lean_object* v_toCold_2826_; lean_object* v_mctx_2827_; lean_object* v_lctx_2828_; lean_object* v_options_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; 
v___x_2821_ = lean_st_ref_get(v___y_2819_);
v_env_2822_ = lean_ctor_get(v___x_2821_, 0);
lean_inc_ref(v_env_2822_);
lean_dec(v___x_2821_);
v___x_2823_ = 0;
v_env_2824_ = l_Lean_Environment_setRecordingDeps(v_env_2822_, v___x_2823_);
v___x_2825_ = lean_st_ref_get(v___y_2817_);
v_toCold_2826_ = lean_ctor_get(v___y_2818_, 0);
v_mctx_2827_ = lean_ctor_get(v___x_2825_, 0);
lean_inc_ref(v_mctx_2827_);
lean_dec(v___x_2825_);
v_lctx_2828_ = lean_ctor_get(v___y_2816_, 2);
v_options_2829_ = lean_ctor_get(v_toCold_2826_, 2);
lean_inc_ref(v_options_2829_);
lean_inc_ref(v_lctx_2828_);
v___x_2830_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2830_, 0, v_env_2824_);
lean_ctor_set(v___x_2830_, 1, v_mctx_2827_);
lean_ctor_set(v___x_2830_, 2, v_lctx_2828_);
lean_ctor_set(v___x_2830_, 3, v_options_2829_);
v___x_2831_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2831_, 0, v___x_2830_);
lean_ctor_set(v___x_2831_, 1, v_msgData_2815_);
v___x_2832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2832_, 0, v___x_2831_);
return v___x_2832_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7___boxed(lean_object* v_msgData_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_){
_start:
{
lean_object* v_res_2839_; 
v_res_2839_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7(v_msgData_2833_, v___y_2834_, v___y_2835_, v___y_2836_, v___y_2837_);
lean_dec(v___y_2837_);
lean_dec_ref(v___y_2836_);
lean_dec(v___y_2835_);
lean_dec_ref(v___y_2834_);
return v_res_2839_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(lean_object* v_msg_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_){
_start:
{
lean_object* v_ref_2846_; lean_object* v___x_2847_; lean_object* v_a_2848_; lean_object* v___x_2850_; uint8_t v_isShared_2851_; uint8_t v_isSharedCheck_2856_; 
v_ref_2846_ = lean_ctor_get(v___y_2843_, 2);
v___x_2847_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7_spec__7(v_msg_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_);
v_a_2848_ = lean_ctor_get(v___x_2847_, 0);
v_isSharedCheck_2856_ = !lean_is_exclusive(v___x_2847_);
if (v_isSharedCheck_2856_ == 0)
{
v___x_2850_ = v___x_2847_;
v_isShared_2851_ = v_isSharedCheck_2856_;
goto v_resetjp_2849_;
}
else
{
lean_inc(v_a_2848_);
lean_dec(v___x_2847_);
v___x_2850_ = lean_box(0);
v_isShared_2851_ = v_isSharedCheck_2856_;
goto v_resetjp_2849_;
}
v_resetjp_2849_:
{
lean_object* v___x_2852_; lean_object* v___x_2854_; 
lean_inc(v_ref_2846_);
v___x_2852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2852_, 0, v_ref_2846_);
lean_ctor_set(v___x_2852_, 1, v_a_2848_);
if (v_isShared_2851_ == 0)
{
lean_ctor_set_tag(v___x_2850_, 1);
lean_ctor_set(v___x_2850_, 0, v___x_2852_);
v___x_2854_ = v___x_2850_;
goto v_reusejp_2853_;
}
else
{
lean_object* v_reuseFailAlloc_2855_; 
v_reuseFailAlloc_2855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2855_, 0, v___x_2852_);
v___x_2854_ = v_reuseFailAlloc_2855_;
goto v_reusejp_2853_;
}
v_reusejp_2853_:
{
return v___x_2854_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg___boxed(lean_object* v_msg_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_){
_start:
{
lean_object* v_res_2863_; 
v_res_2863_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(v_msg_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_);
lean_dec(v___y_2861_);
lean_dec_ref(v___y_2860_);
lean_dec(v___y_2859_);
lean_dec_ref(v___y_2858_);
return v_res_2863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0(lean_object* v_k_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v_b_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_){
_start:
{
lean_object* v___x_2875_; 
lean_inc(v___y_2873_);
lean_inc_ref(v___y_2872_);
lean_inc(v___y_2871_);
lean_inc_ref(v___y_2870_);
lean_inc(v___y_2868_);
lean_inc_ref(v___y_2867_);
lean_inc(v___y_2866_);
lean_inc_ref(v___y_2865_);
v___x_2875_ = lean_apply_10(v_k_2864_, v_b_2869_, v___y_2865_, v___y_2866_, v___y_2867_, v___y_2868_, v___y_2870_, v___y_2871_, v___y_2872_, v___y_2873_, lean_box(0));
return v___x_2875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0___boxed(lean_object* v_k_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v_b_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_){
_start:
{
lean_object* v_res_2887_; 
v_res_2887_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0(v_k_2876_, v___y_2877_, v___y_2878_, v___y_2879_, v___y_2880_, v_b_2881_, v___y_2882_, v___y_2883_, v___y_2884_, v___y_2885_);
lean_dec(v___y_2885_);
lean_dec_ref(v___y_2884_);
lean_dec(v___y_2883_);
lean_dec_ref(v___y_2882_);
lean_dec(v___y_2880_);
lean_dec_ref(v___y_2879_);
lean_dec(v___y_2878_);
lean_dec_ref(v___y_2877_);
return v_res_2887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(lean_object* v_name_2888_, uint8_t v_bi_2889_, lean_object* v_type_2890_, lean_object* v_k_2891_, uint8_t v_kind_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_){
_start:
{
lean_object* v___f_2902_; lean_object* v___x_2903_; 
lean_inc(v___y_2896_);
lean_inc_ref(v___y_2895_);
lean_inc(v___y_2894_);
lean_inc_ref(v___y_2893_);
v___f_2902_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_2902_, 0, v_k_2891_);
lean_closure_set(v___f_2902_, 1, v___y_2893_);
lean_closure_set(v___f_2902_, 2, v___y_2894_);
lean_closure_set(v___f_2902_, 3, v___y_2895_);
lean_closure_set(v___f_2902_, 4, v___y_2896_);
v___x_2903_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_2888_, v_bi_2889_, v_type_2890_, v___f_2902_, v_kind_2892_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_);
if (lean_obj_tag(v___x_2903_) == 0)
{
return v___x_2903_;
}
else
{
lean_object* v_a_2904_; lean_object* v___x_2906_; uint8_t v_isShared_2907_; uint8_t v_isSharedCheck_2911_; 
v_a_2904_ = lean_ctor_get(v___x_2903_, 0);
v_isSharedCheck_2911_ = !lean_is_exclusive(v___x_2903_);
if (v_isSharedCheck_2911_ == 0)
{
v___x_2906_ = v___x_2903_;
v_isShared_2907_ = v_isSharedCheck_2911_;
goto v_resetjp_2905_;
}
else
{
lean_inc(v_a_2904_);
lean_dec(v___x_2903_);
v___x_2906_ = lean_box(0);
v_isShared_2907_ = v_isSharedCheck_2911_;
goto v_resetjp_2905_;
}
v_resetjp_2905_:
{
lean_object* v___x_2909_; 
if (v_isShared_2907_ == 0)
{
v___x_2909_ = v___x_2906_;
goto v_reusejp_2908_;
}
else
{
lean_object* v_reuseFailAlloc_2910_; 
v_reuseFailAlloc_2910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2910_, 0, v_a_2904_);
v___x_2909_ = v_reuseFailAlloc_2910_;
goto v_reusejp_2908_;
}
v_reusejp_2908_:
{
return v___x_2909_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg___boxed(lean_object* v_name_2912_, lean_object* v_bi_2913_, lean_object* v_type_2914_, lean_object* v_k_2915_, lean_object* v_kind_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_){
_start:
{
uint8_t v_bi_boxed_2926_; uint8_t v_kind_boxed_2927_; lean_object* v_res_2928_; 
v_bi_boxed_2926_ = lean_unbox(v_bi_2913_);
v_kind_boxed_2927_ = lean_unbox(v_kind_2916_);
v_res_2928_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(v_name_2912_, v_bi_boxed_2926_, v_type_2914_, v_k_2915_, v_kind_boxed_2927_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_);
lean_dec(v___y_2924_);
lean_dec_ref(v___y_2923_);
lean_dec(v___y_2922_);
lean_dec_ref(v___y_2921_);
lean_dec(v___y_2920_);
lean_dec_ref(v___y_2919_);
lean_dec(v___y_2918_);
lean_dec_ref(v___y_2917_);
return v_res_2928_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(lean_object* v_k_2929_, lean_object* v_v_2930_, lean_object* v_t_2931_){
_start:
{
if (lean_obj_tag(v_t_2931_) == 0)
{
lean_object* v_size_2932_; lean_object* v_k_2933_; lean_object* v_v_2934_; lean_object* v_l_2935_; lean_object* v_r_2936_; lean_object* v___x_2938_; uint8_t v_isShared_2939_; uint8_t v_isSharedCheck_3216_; 
v_size_2932_ = lean_ctor_get(v_t_2931_, 0);
v_k_2933_ = lean_ctor_get(v_t_2931_, 1);
v_v_2934_ = lean_ctor_get(v_t_2931_, 2);
v_l_2935_ = lean_ctor_get(v_t_2931_, 3);
v_r_2936_ = lean_ctor_get(v_t_2931_, 4);
v_isSharedCheck_3216_ = !lean_is_exclusive(v_t_2931_);
if (v_isSharedCheck_3216_ == 0)
{
v___x_2938_ = v_t_2931_;
v_isShared_2939_ = v_isSharedCheck_3216_;
goto v_resetjp_2937_;
}
else
{
lean_inc(v_r_2936_);
lean_inc(v_l_2935_);
lean_inc(v_v_2934_);
lean_inc(v_k_2933_);
lean_inc(v_size_2932_);
lean_dec(v_t_2931_);
v___x_2938_ = lean_box(0);
v_isShared_2939_ = v_isSharedCheck_3216_;
goto v_resetjp_2937_;
}
v_resetjp_2937_:
{
uint8_t v___x_2940_; 
v___x_2940_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2929_, v_k_2933_);
switch(v___x_2940_)
{
case 0:
{
lean_object* v_impl_2941_; lean_object* v___x_2942_; 
lean_dec(v_size_2932_);
v_impl_2941_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_k_2929_, v_v_2930_, v_l_2935_);
v___x_2942_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_2936_) == 0)
{
lean_object* v_size_2943_; lean_object* v_size_2944_; lean_object* v_k_2945_; lean_object* v_v_2946_; lean_object* v_l_2947_; lean_object* v_r_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; uint8_t v___x_2951_; 
v_size_2943_ = lean_ctor_get(v_r_2936_, 0);
v_size_2944_ = lean_ctor_get(v_impl_2941_, 0);
v_k_2945_ = lean_ctor_get(v_impl_2941_, 1);
v_v_2946_ = lean_ctor_get(v_impl_2941_, 2);
v_l_2947_ = lean_ctor_get(v_impl_2941_, 3);
v_r_2948_ = lean_ctor_get(v_impl_2941_, 4);
lean_inc(v_r_2948_);
v___x_2949_ = lean_unsigned_to_nat(3u);
v___x_2950_ = lean_nat_mul(v___x_2949_, v_size_2943_);
v___x_2951_ = lean_nat_dec_lt(v___x_2950_, v_size_2944_);
lean_dec(v___x_2950_);
if (v___x_2951_ == 0)
{
lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2955_; 
lean_dec(v_r_2948_);
v___x_2952_ = lean_nat_add(v___x_2942_, v_size_2944_);
v___x_2953_ = lean_nat_add(v___x_2952_, v_size_2943_);
lean_dec(v___x_2952_);
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 3, v_impl_2941_);
lean_ctor_set(v___x_2938_, 0, v___x_2953_);
v___x_2955_ = v___x_2938_;
goto v_reusejp_2954_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v___x_2953_);
lean_ctor_set(v_reuseFailAlloc_2956_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_2956_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_2956_, 3, v_impl_2941_);
lean_ctor_set(v_reuseFailAlloc_2956_, 4, v_r_2936_);
v___x_2955_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2954_;
}
v_reusejp_2954_:
{
return v___x_2955_;
}
}
else
{
lean_object* v___x_2958_; uint8_t v_isShared_2959_; uint8_t v_isSharedCheck_3022_; 
lean_inc(v_l_2947_);
lean_inc(v_v_2946_);
lean_inc(v_k_2945_);
lean_inc(v_size_2944_);
v_isSharedCheck_3022_ = !lean_is_exclusive(v_impl_2941_);
if (v_isSharedCheck_3022_ == 0)
{
lean_object* v_unused_3023_; lean_object* v_unused_3024_; lean_object* v_unused_3025_; lean_object* v_unused_3026_; lean_object* v_unused_3027_; 
v_unused_3023_ = lean_ctor_get(v_impl_2941_, 4);
lean_dec(v_unused_3023_);
v_unused_3024_ = lean_ctor_get(v_impl_2941_, 3);
lean_dec(v_unused_3024_);
v_unused_3025_ = lean_ctor_get(v_impl_2941_, 2);
lean_dec(v_unused_3025_);
v_unused_3026_ = lean_ctor_get(v_impl_2941_, 1);
lean_dec(v_unused_3026_);
v_unused_3027_ = lean_ctor_get(v_impl_2941_, 0);
lean_dec(v_unused_3027_);
v___x_2958_ = v_impl_2941_;
v_isShared_2959_ = v_isSharedCheck_3022_;
goto v_resetjp_2957_;
}
else
{
lean_dec(v_impl_2941_);
v___x_2958_ = lean_box(0);
v_isShared_2959_ = v_isSharedCheck_3022_;
goto v_resetjp_2957_;
}
v_resetjp_2957_:
{
lean_object* v_size_2960_; lean_object* v_size_2961_; lean_object* v_k_2962_; lean_object* v_v_2963_; lean_object* v_l_2964_; lean_object* v_r_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; uint8_t v___x_2968_; 
v_size_2960_ = lean_ctor_get(v_l_2947_, 0);
v_size_2961_ = lean_ctor_get(v_r_2948_, 0);
v_k_2962_ = lean_ctor_get(v_r_2948_, 1);
v_v_2963_ = lean_ctor_get(v_r_2948_, 2);
v_l_2964_ = lean_ctor_get(v_r_2948_, 3);
v_r_2965_ = lean_ctor_get(v_r_2948_, 4);
v___x_2966_ = lean_unsigned_to_nat(2u);
v___x_2967_ = lean_nat_mul(v___x_2966_, v_size_2960_);
v___x_2968_ = lean_nat_dec_lt(v_size_2961_, v___x_2967_);
lean_dec(v___x_2967_);
if (v___x_2968_ == 0)
{
lean_object* v___x_2970_; uint8_t v_isShared_2971_; uint8_t v_isSharedCheck_2997_; 
lean_inc(v_r_2965_);
lean_inc(v_l_2964_);
lean_inc(v_v_2963_);
lean_inc(v_k_2962_);
v_isSharedCheck_2997_ = !lean_is_exclusive(v_r_2948_);
if (v_isSharedCheck_2997_ == 0)
{
lean_object* v_unused_2998_; lean_object* v_unused_2999_; lean_object* v_unused_3000_; lean_object* v_unused_3001_; lean_object* v_unused_3002_; 
v_unused_2998_ = lean_ctor_get(v_r_2948_, 4);
lean_dec(v_unused_2998_);
v_unused_2999_ = lean_ctor_get(v_r_2948_, 3);
lean_dec(v_unused_2999_);
v_unused_3000_ = lean_ctor_get(v_r_2948_, 2);
lean_dec(v_unused_3000_);
v_unused_3001_ = lean_ctor_get(v_r_2948_, 1);
lean_dec(v_unused_3001_);
v_unused_3002_ = lean_ctor_get(v_r_2948_, 0);
lean_dec(v_unused_3002_);
v___x_2970_ = v_r_2948_;
v_isShared_2971_ = v_isSharedCheck_2997_;
goto v_resetjp_2969_;
}
else
{
lean_dec(v_r_2948_);
v___x_2970_ = lean_box(0);
v_isShared_2971_ = v_isSharedCheck_2997_;
goto v_resetjp_2969_;
}
v_resetjp_2969_:
{
lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___y_2975_; lean_object* v___y_2976_; lean_object* v___y_2977_; lean_object* v___x_2985_; lean_object* v___y_2987_; 
v___x_2972_ = lean_nat_add(v___x_2942_, v_size_2944_);
lean_dec(v_size_2944_);
v___x_2973_ = lean_nat_add(v___x_2972_, v_size_2943_);
lean_dec(v___x_2972_);
v___x_2985_ = lean_nat_add(v___x_2942_, v_size_2960_);
if (lean_obj_tag(v_l_2964_) == 0)
{
lean_object* v_size_2995_; 
v_size_2995_ = lean_ctor_get(v_l_2964_, 0);
lean_inc(v_size_2995_);
v___y_2987_ = v_size_2995_;
goto v___jp_2986_;
}
else
{
lean_object* v___x_2996_; 
v___x_2996_ = lean_unsigned_to_nat(0u);
v___y_2987_ = v___x_2996_;
goto v___jp_2986_;
}
v___jp_2974_:
{
lean_object* v___x_2978_; lean_object* v___x_2980_; 
v___x_2978_ = lean_nat_add(v___y_2976_, v___y_2977_);
lean_dec(v___y_2977_);
lean_dec(v___y_2976_);
if (v_isShared_2971_ == 0)
{
lean_ctor_set(v___x_2970_, 4, v_r_2936_);
lean_ctor_set(v___x_2970_, 3, v_r_2965_);
lean_ctor_set(v___x_2970_, 2, v_v_2934_);
lean_ctor_set(v___x_2970_, 1, v_k_2933_);
lean_ctor_set(v___x_2970_, 0, v___x_2978_);
v___x_2980_ = v___x_2970_;
goto v_reusejp_2979_;
}
else
{
lean_object* v_reuseFailAlloc_2984_; 
v_reuseFailAlloc_2984_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2984_, 0, v___x_2978_);
lean_ctor_set(v_reuseFailAlloc_2984_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_2984_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_2984_, 3, v_r_2965_);
lean_ctor_set(v_reuseFailAlloc_2984_, 4, v_r_2936_);
v___x_2980_ = v_reuseFailAlloc_2984_;
goto v_reusejp_2979_;
}
v_reusejp_2979_:
{
lean_object* v___x_2982_; 
if (v_isShared_2959_ == 0)
{
lean_ctor_set(v___x_2958_, 4, v___x_2980_);
lean_ctor_set(v___x_2958_, 3, v___y_2975_);
lean_ctor_set(v___x_2958_, 2, v_v_2963_);
lean_ctor_set(v___x_2958_, 1, v_k_2962_);
lean_ctor_set(v___x_2958_, 0, v___x_2973_);
v___x_2982_ = v___x_2958_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2983_; 
v_reuseFailAlloc_2983_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2983_, 0, v___x_2973_);
lean_ctor_set(v_reuseFailAlloc_2983_, 1, v_k_2962_);
lean_ctor_set(v_reuseFailAlloc_2983_, 2, v_v_2963_);
lean_ctor_set(v_reuseFailAlloc_2983_, 3, v___y_2975_);
lean_ctor_set(v_reuseFailAlloc_2983_, 4, v___x_2980_);
v___x_2982_ = v_reuseFailAlloc_2983_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
return v___x_2982_;
}
}
}
v___jp_2986_:
{
lean_object* v___x_2988_; lean_object* v___x_2990_; 
v___x_2988_ = lean_nat_add(v___x_2985_, v___y_2987_);
lean_dec(v___y_2987_);
lean_dec(v___x_2985_);
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 4, v_l_2964_);
lean_ctor_set(v___x_2938_, 3, v_l_2947_);
lean_ctor_set(v___x_2938_, 2, v_v_2946_);
lean_ctor_set(v___x_2938_, 1, v_k_2945_);
lean_ctor_set(v___x_2938_, 0, v___x_2988_);
v___x_2990_ = v___x_2938_;
goto v_reusejp_2989_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v___x_2988_);
lean_ctor_set(v_reuseFailAlloc_2994_, 1, v_k_2945_);
lean_ctor_set(v_reuseFailAlloc_2994_, 2, v_v_2946_);
lean_ctor_set(v_reuseFailAlloc_2994_, 3, v_l_2947_);
lean_ctor_set(v_reuseFailAlloc_2994_, 4, v_l_2964_);
v___x_2990_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2989_;
}
v_reusejp_2989_:
{
lean_object* v___x_2991_; 
v___x_2991_ = lean_nat_add(v___x_2942_, v_size_2943_);
if (lean_obj_tag(v_r_2965_) == 0)
{
lean_object* v_size_2992_; 
v_size_2992_ = lean_ctor_get(v_r_2965_, 0);
lean_inc(v_size_2992_);
v___y_2975_ = v___x_2990_;
v___y_2976_ = v___x_2991_;
v___y_2977_ = v_size_2992_;
goto v___jp_2974_;
}
else
{
lean_object* v___x_2993_; 
v___x_2993_ = lean_unsigned_to_nat(0u);
v___y_2975_ = v___x_2990_;
v___y_2976_ = v___x_2991_;
v___y_2977_ = v___x_2993_;
goto v___jp_2974_;
}
}
}
}
}
else
{
lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3008_; 
lean_del_object(v___x_2938_);
v___x_3003_ = lean_nat_add(v___x_2942_, v_size_2944_);
lean_dec(v_size_2944_);
v___x_3004_ = lean_nat_add(v___x_3003_, v_size_2943_);
lean_dec(v___x_3003_);
v___x_3005_ = lean_nat_add(v___x_2942_, v_size_2943_);
v___x_3006_ = lean_nat_add(v___x_3005_, v_size_2961_);
lean_dec(v___x_3005_);
lean_inc_ref(v_r_2936_);
if (v_isShared_2959_ == 0)
{
lean_ctor_set(v___x_2958_, 4, v_r_2936_);
lean_ctor_set(v___x_2958_, 3, v_r_2948_);
lean_ctor_set(v___x_2958_, 2, v_v_2934_);
lean_ctor_set(v___x_2958_, 1, v_k_2933_);
lean_ctor_set(v___x_2958_, 0, v___x_3006_);
v___x_3008_ = v___x_2958_;
goto v_reusejp_3007_;
}
else
{
lean_object* v_reuseFailAlloc_3021_; 
v_reuseFailAlloc_3021_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3021_, 0, v___x_3006_);
lean_ctor_set(v_reuseFailAlloc_3021_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_3021_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_3021_, 3, v_r_2948_);
lean_ctor_set(v_reuseFailAlloc_3021_, 4, v_r_2936_);
v___x_3008_ = v_reuseFailAlloc_3021_;
goto v_reusejp_3007_;
}
v_reusejp_3007_:
{
lean_object* v___x_3010_; uint8_t v_isShared_3011_; uint8_t v_isSharedCheck_3015_; 
v_isSharedCheck_3015_ = !lean_is_exclusive(v_r_2936_);
if (v_isSharedCheck_3015_ == 0)
{
lean_object* v_unused_3016_; lean_object* v_unused_3017_; lean_object* v_unused_3018_; lean_object* v_unused_3019_; lean_object* v_unused_3020_; 
v_unused_3016_ = lean_ctor_get(v_r_2936_, 4);
lean_dec(v_unused_3016_);
v_unused_3017_ = lean_ctor_get(v_r_2936_, 3);
lean_dec(v_unused_3017_);
v_unused_3018_ = lean_ctor_get(v_r_2936_, 2);
lean_dec(v_unused_3018_);
v_unused_3019_ = lean_ctor_get(v_r_2936_, 1);
lean_dec(v_unused_3019_);
v_unused_3020_ = lean_ctor_get(v_r_2936_, 0);
lean_dec(v_unused_3020_);
v___x_3010_ = v_r_2936_;
v_isShared_3011_ = v_isSharedCheck_3015_;
goto v_resetjp_3009_;
}
else
{
lean_dec(v_r_2936_);
v___x_3010_ = lean_box(0);
v_isShared_3011_ = v_isSharedCheck_3015_;
goto v_resetjp_3009_;
}
v_resetjp_3009_:
{
lean_object* v___x_3013_; 
if (v_isShared_3011_ == 0)
{
lean_ctor_set(v___x_3010_, 4, v___x_3008_);
lean_ctor_set(v___x_3010_, 3, v_l_2947_);
lean_ctor_set(v___x_3010_, 2, v_v_2946_);
lean_ctor_set(v___x_3010_, 1, v_k_2945_);
lean_ctor_set(v___x_3010_, 0, v___x_3004_);
v___x_3013_ = v___x_3010_;
goto v_reusejp_3012_;
}
else
{
lean_object* v_reuseFailAlloc_3014_; 
v_reuseFailAlloc_3014_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3014_, 0, v___x_3004_);
lean_ctor_set(v_reuseFailAlloc_3014_, 1, v_k_2945_);
lean_ctor_set(v_reuseFailAlloc_3014_, 2, v_v_2946_);
lean_ctor_set(v_reuseFailAlloc_3014_, 3, v_l_2947_);
lean_ctor_set(v_reuseFailAlloc_3014_, 4, v___x_3008_);
v___x_3013_ = v_reuseFailAlloc_3014_;
goto v_reusejp_3012_;
}
v_reusejp_3012_:
{
return v___x_3013_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3028_; 
v_l_3028_ = lean_ctor_get(v_impl_2941_, 3);
if (lean_obj_tag(v_l_3028_) == 0)
{
lean_object* v_r_3029_; lean_object* v_k_3030_; lean_object* v_v_3031_; lean_object* v___x_3033_; uint8_t v_isShared_3034_; uint8_t v_isSharedCheck_3042_; 
lean_inc_ref(v_l_3028_);
v_r_3029_ = lean_ctor_get(v_impl_2941_, 4);
v_k_3030_ = lean_ctor_get(v_impl_2941_, 1);
v_v_3031_ = lean_ctor_get(v_impl_2941_, 2);
v_isSharedCheck_3042_ = !lean_is_exclusive(v_impl_2941_);
if (v_isSharedCheck_3042_ == 0)
{
lean_object* v_unused_3043_; lean_object* v_unused_3044_; 
v_unused_3043_ = lean_ctor_get(v_impl_2941_, 3);
lean_dec(v_unused_3043_);
v_unused_3044_ = lean_ctor_get(v_impl_2941_, 0);
lean_dec(v_unused_3044_);
v___x_3033_ = v_impl_2941_;
v_isShared_3034_ = v_isSharedCheck_3042_;
goto v_resetjp_3032_;
}
else
{
lean_inc(v_r_3029_);
lean_inc(v_v_3031_);
lean_inc(v_k_3030_);
lean_dec(v_impl_2941_);
v___x_3033_ = lean_box(0);
v_isShared_3034_ = v_isSharedCheck_3042_;
goto v_resetjp_3032_;
}
v_resetjp_3032_:
{
lean_object* v___x_3035_; lean_object* v___x_3037_; 
v___x_3035_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_3029_);
if (v_isShared_3034_ == 0)
{
lean_ctor_set(v___x_3033_, 3, v_r_3029_);
lean_ctor_set(v___x_3033_, 2, v_v_2934_);
lean_ctor_set(v___x_3033_, 1, v_k_2933_);
lean_ctor_set(v___x_3033_, 0, v___x_2942_);
v___x_3037_ = v___x_3033_;
goto v_reusejp_3036_;
}
else
{
lean_object* v_reuseFailAlloc_3041_; 
v_reuseFailAlloc_3041_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3041_, 0, v___x_2942_);
lean_ctor_set(v_reuseFailAlloc_3041_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_3041_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_3041_, 3, v_r_3029_);
lean_ctor_set(v_reuseFailAlloc_3041_, 4, v_r_3029_);
v___x_3037_ = v_reuseFailAlloc_3041_;
goto v_reusejp_3036_;
}
v_reusejp_3036_:
{
lean_object* v___x_3039_; 
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 4, v___x_3037_);
lean_ctor_set(v___x_2938_, 3, v_l_3028_);
lean_ctor_set(v___x_2938_, 2, v_v_3031_);
lean_ctor_set(v___x_2938_, 1, v_k_3030_);
lean_ctor_set(v___x_2938_, 0, v___x_3035_);
v___x_3039_ = v___x_2938_;
goto v_reusejp_3038_;
}
else
{
lean_object* v_reuseFailAlloc_3040_; 
v_reuseFailAlloc_3040_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3040_, 0, v___x_3035_);
lean_ctor_set(v_reuseFailAlloc_3040_, 1, v_k_3030_);
lean_ctor_set(v_reuseFailAlloc_3040_, 2, v_v_3031_);
lean_ctor_set(v_reuseFailAlloc_3040_, 3, v_l_3028_);
lean_ctor_set(v_reuseFailAlloc_3040_, 4, v___x_3037_);
v___x_3039_ = v_reuseFailAlloc_3040_;
goto v_reusejp_3038_;
}
v_reusejp_3038_:
{
return v___x_3039_;
}
}
}
}
else
{
lean_object* v_r_3045_; 
v_r_3045_ = lean_ctor_get(v_impl_2941_, 4);
lean_inc(v_r_3045_);
if (lean_obj_tag(v_r_3045_) == 0)
{
lean_object* v_k_3046_; lean_object* v_v_3047_; lean_object* v___x_3049_; uint8_t v_isShared_3050_; uint8_t v_isSharedCheck_3070_; 
lean_inc(v_l_3028_);
v_k_3046_ = lean_ctor_get(v_impl_2941_, 1);
v_v_3047_ = lean_ctor_get(v_impl_2941_, 2);
v_isSharedCheck_3070_ = !lean_is_exclusive(v_impl_2941_);
if (v_isSharedCheck_3070_ == 0)
{
lean_object* v_unused_3071_; lean_object* v_unused_3072_; lean_object* v_unused_3073_; 
v_unused_3071_ = lean_ctor_get(v_impl_2941_, 4);
lean_dec(v_unused_3071_);
v_unused_3072_ = lean_ctor_get(v_impl_2941_, 3);
lean_dec(v_unused_3072_);
v_unused_3073_ = lean_ctor_get(v_impl_2941_, 0);
lean_dec(v_unused_3073_);
v___x_3049_ = v_impl_2941_;
v_isShared_3050_ = v_isSharedCheck_3070_;
goto v_resetjp_3048_;
}
else
{
lean_inc(v_v_3047_);
lean_inc(v_k_3046_);
lean_dec(v_impl_2941_);
v___x_3049_ = lean_box(0);
v_isShared_3050_ = v_isSharedCheck_3070_;
goto v_resetjp_3048_;
}
v_resetjp_3048_:
{
lean_object* v_k_3051_; lean_object* v_v_3052_; lean_object* v___x_3054_; uint8_t v_isShared_3055_; uint8_t v_isSharedCheck_3066_; 
v_k_3051_ = lean_ctor_get(v_r_3045_, 1);
v_v_3052_ = lean_ctor_get(v_r_3045_, 2);
v_isSharedCheck_3066_ = !lean_is_exclusive(v_r_3045_);
if (v_isSharedCheck_3066_ == 0)
{
lean_object* v_unused_3067_; lean_object* v_unused_3068_; lean_object* v_unused_3069_; 
v_unused_3067_ = lean_ctor_get(v_r_3045_, 4);
lean_dec(v_unused_3067_);
v_unused_3068_ = lean_ctor_get(v_r_3045_, 3);
lean_dec(v_unused_3068_);
v_unused_3069_ = lean_ctor_get(v_r_3045_, 0);
lean_dec(v_unused_3069_);
v___x_3054_ = v_r_3045_;
v_isShared_3055_ = v_isSharedCheck_3066_;
goto v_resetjp_3053_;
}
else
{
lean_inc(v_v_3052_);
lean_inc(v_k_3051_);
lean_dec(v_r_3045_);
v___x_3054_ = lean_box(0);
v_isShared_3055_ = v_isSharedCheck_3066_;
goto v_resetjp_3053_;
}
v_resetjp_3053_:
{
lean_object* v___x_3056_; lean_object* v___x_3058_; 
v___x_3056_ = lean_unsigned_to_nat(3u);
if (v_isShared_3055_ == 0)
{
lean_ctor_set(v___x_3054_, 4, v_l_3028_);
lean_ctor_set(v___x_3054_, 3, v_l_3028_);
lean_ctor_set(v___x_3054_, 2, v_v_3047_);
lean_ctor_set(v___x_3054_, 1, v_k_3046_);
lean_ctor_set(v___x_3054_, 0, v___x_2942_);
v___x_3058_ = v___x_3054_;
goto v_reusejp_3057_;
}
else
{
lean_object* v_reuseFailAlloc_3065_; 
v_reuseFailAlloc_3065_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3065_, 0, v___x_2942_);
lean_ctor_set(v_reuseFailAlloc_3065_, 1, v_k_3046_);
lean_ctor_set(v_reuseFailAlloc_3065_, 2, v_v_3047_);
lean_ctor_set(v_reuseFailAlloc_3065_, 3, v_l_3028_);
lean_ctor_set(v_reuseFailAlloc_3065_, 4, v_l_3028_);
v___x_3058_ = v_reuseFailAlloc_3065_;
goto v_reusejp_3057_;
}
v_reusejp_3057_:
{
lean_object* v___x_3060_; 
if (v_isShared_3050_ == 0)
{
lean_ctor_set(v___x_3049_, 4, v_l_3028_);
lean_ctor_set(v___x_3049_, 2, v_v_2934_);
lean_ctor_set(v___x_3049_, 1, v_k_2933_);
lean_ctor_set(v___x_3049_, 0, v___x_2942_);
v___x_3060_ = v___x_3049_;
goto v_reusejp_3059_;
}
else
{
lean_object* v_reuseFailAlloc_3064_; 
v_reuseFailAlloc_3064_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3064_, 0, v___x_2942_);
lean_ctor_set(v_reuseFailAlloc_3064_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_3064_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_3064_, 3, v_l_3028_);
lean_ctor_set(v_reuseFailAlloc_3064_, 4, v_l_3028_);
v___x_3060_ = v_reuseFailAlloc_3064_;
goto v_reusejp_3059_;
}
v_reusejp_3059_:
{
lean_object* v___x_3062_; 
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 4, v___x_3060_);
lean_ctor_set(v___x_2938_, 3, v___x_3058_);
lean_ctor_set(v___x_2938_, 2, v_v_3052_);
lean_ctor_set(v___x_2938_, 1, v_k_3051_);
lean_ctor_set(v___x_2938_, 0, v___x_3056_);
v___x_3062_ = v___x_2938_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3063_; 
v_reuseFailAlloc_3063_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3063_, 0, v___x_3056_);
lean_ctor_set(v_reuseFailAlloc_3063_, 1, v_k_3051_);
lean_ctor_set(v_reuseFailAlloc_3063_, 2, v_v_3052_);
lean_ctor_set(v_reuseFailAlloc_3063_, 3, v___x_3058_);
lean_ctor_set(v_reuseFailAlloc_3063_, 4, v___x_3060_);
v___x_3062_ = v_reuseFailAlloc_3063_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
return v___x_3062_;
}
}
}
}
}
}
else
{
lean_object* v___x_3074_; lean_object* v___x_3076_; 
v___x_3074_ = lean_unsigned_to_nat(2u);
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 4, v_r_3045_);
lean_ctor_set(v___x_2938_, 3, v_impl_2941_);
lean_ctor_set(v___x_2938_, 0, v___x_3074_);
v___x_3076_ = v___x_2938_;
goto v_reusejp_3075_;
}
else
{
lean_object* v_reuseFailAlloc_3077_; 
v_reuseFailAlloc_3077_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3077_, 0, v___x_3074_);
lean_ctor_set(v_reuseFailAlloc_3077_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_3077_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_3077_, 3, v_impl_2941_);
lean_ctor_set(v_reuseFailAlloc_3077_, 4, v_r_3045_);
v___x_3076_ = v_reuseFailAlloc_3077_;
goto v_reusejp_3075_;
}
v_reusejp_3075_:
{
return v___x_3076_;
}
}
}
}
}
case 1:
{
lean_object* v___x_3079_; 
lean_dec(v_v_2934_);
lean_dec(v_k_2933_);
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 2, v_v_2930_);
lean_ctor_set(v___x_2938_, 1, v_k_2929_);
v___x_3079_ = v___x_2938_;
goto v_reusejp_3078_;
}
else
{
lean_object* v_reuseFailAlloc_3080_; 
v_reuseFailAlloc_3080_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3080_, 0, v_size_2932_);
lean_ctor_set(v_reuseFailAlloc_3080_, 1, v_k_2929_);
lean_ctor_set(v_reuseFailAlloc_3080_, 2, v_v_2930_);
lean_ctor_set(v_reuseFailAlloc_3080_, 3, v_l_2935_);
lean_ctor_set(v_reuseFailAlloc_3080_, 4, v_r_2936_);
v___x_3079_ = v_reuseFailAlloc_3080_;
goto v_reusejp_3078_;
}
v_reusejp_3078_:
{
return v___x_3079_;
}
}
default: 
{
lean_object* v_impl_3081_; lean_object* v___x_3082_; 
lean_dec(v_size_2932_);
v_impl_3081_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_k_2929_, v_v_2930_, v_r_2936_);
v___x_3082_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_2935_) == 0)
{
lean_object* v_size_3083_; lean_object* v_size_3084_; lean_object* v_k_3085_; lean_object* v_v_3086_; lean_object* v_l_3087_; lean_object* v_r_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; uint8_t v___x_3091_; 
v_size_3083_ = lean_ctor_get(v_l_2935_, 0);
v_size_3084_ = lean_ctor_get(v_impl_3081_, 0);
v_k_3085_ = lean_ctor_get(v_impl_3081_, 1);
v_v_3086_ = lean_ctor_get(v_impl_3081_, 2);
v_l_3087_ = lean_ctor_get(v_impl_3081_, 3);
lean_inc(v_l_3087_);
v_r_3088_ = lean_ctor_get(v_impl_3081_, 4);
v___x_3089_ = lean_unsigned_to_nat(3u);
v___x_3090_ = lean_nat_mul(v___x_3089_, v_size_3083_);
v___x_3091_ = lean_nat_dec_lt(v___x_3090_, v_size_3084_);
lean_dec(v___x_3090_);
if (v___x_3091_ == 0)
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3095_; 
lean_dec(v_l_3087_);
v___x_3092_ = lean_nat_add(v___x_3082_, v_size_3083_);
v___x_3093_ = lean_nat_add(v___x_3092_, v_size_3084_);
lean_dec(v___x_3092_);
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 4, v_impl_3081_);
lean_ctor_set(v___x_2938_, 0, v___x_3093_);
v___x_3095_ = v___x_2938_;
goto v_reusejp_3094_;
}
else
{
lean_object* v_reuseFailAlloc_3096_; 
v_reuseFailAlloc_3096_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3096_, 0, v___x_3093_);
lean_ctor_set(v_reuseFailAlloc_3096_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_3096_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_3096_, 3, v_l_2935_);
lean_ctor_set(v_reuseFailAlloc_3096_, 4, v_impl_3081_);
v___x_3095_ = v_reuseFailAlloc_3096_;
goto v_reusejp_3094_;
}
v_reusejp_3094_:
{
return v___x_3095_;
}
}
else
{
lean_object* v___x_3098_; uint8_t v_isShared_3099_; uint8_t v_isSharedCheck_3160_; 
lean_inc(v_r_3088_);
lean_inc(v_v_3086_);
lean_inc(v_k_3085_);
lean_inc(v_size_3084_);
v_isSharedCheck_3160_ = !lean_is_exclusive(v_impl_3081_);
if (v_isSharedCheck_3160_ == 0)
{
lean_object* v_unused_3161_; lean_object* v_unused_3162_; lean_object* v_unused_3163_; lean_object* v_unused_3164_; lean_object* v_unused_3165_; 
v_unused_3161_ = lean_ctor_get(v_impl_3081_, 4);
lean_dec(v_unused_3161_);
v_unused_3162_ = lean_ctor_get(v_impl_3081_, 3);
lean_dec(v_unused_3162_);
v_unused_3163_ = lean_ctor_get(v_impl_3081_, 2);
lean_dec(v_unused_3163_);
v_unused_3164_ = lean_ctor_get(v_impl_3081_, 1);
lean_dec(v_unused_3164_);
v_unused_3165_ = lean_ctor_get(v_impl_3081_, 0);
lean_dec(v_unused_3165_);
v___x_3098_ = v_impl_3081_;
v_isShared_3099_ = v_isSharedCheck_3160_;
goto v_resetjp_3097_;
}
else
{
lean_dec(v_impl_3081_);
v___x_3098_ = lean_box(0);
v_isShared_3099_ = v_isSharedCheck_3160_;
goto v_resetjp_3097_;
}
v_resetjp_3097_:
{
lean_object* v_size_3100_; lean_object* v_k_3101_; lean_object* v_v_3102_; lean_object* v_l_3103_; lean_object* v_r_3104_; lean_object* v_size_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; uint8_t v___x_3108_; 
v_size_3100_ = lean_ctor_get(v_l_3087_, 0);
v_k_3101_ = lean_ctor_get(v_l_3087_, 1);
v_v_3102_ = lean_ctor_get(v_l_3087_, 2);
v_l_3103_ = lean_ctor_get(v_l_3087_, 3);
v_r_3104_ = lean_ctor_get(v_l_3087_, 4);
v_size_3105_ = lean_ctor_get(v_r_3088_, 0);
v___x_3106_ = lean_unsigned_to_nat(2u);
v___x_3107_ = lean_nat_mul(v___x_3106_, v_size_3105_);
v___x_3108_ = lean_nat_dec_lt(v_size_3100_, v___x_3107_);
lean_dec(v___x_3107_);
if (v___x_3108_ == 0)
{
lean_object* v___x_3110_; uint8_t v_isShared_3111_; uint8_t v_isSharedCheck_3136_; 
lean_inc(v_r_3104_);
lean_inc(v_l_3103_);
lean_inc(v_v_3102_);
lean_inc(v_k_3101_);
v_isSharedCheck_3136_ = !lean_is_exclusive(v_l_3087_);
if (v_isSharedCheck_3136_ == 0)
{
lean_object* v_unused_3137_; lean_object* v_unused_3138_; lean_object* v_unused_3139_; lean_object* v_unused_3140_; lean_object* v_unused_3141_; 
v_unused_3137_ = lean_ctor_get(v_l_3087_, 4);
lean_dec(v_unused_3137_);
v_unused_3138_ = lean_ctor_get(v_l_3087_, 3);
lean_dec(v_unused_3138_);
v_unused_3139_ = lean_ctor_get(v_l_3087_, 2);
lean_dec(v_unused_3139_);
v_unused_3140_ = lean_ctor_get(v_l_3087_, 1);
lean_dec(v_unused_3140_);
v_unused_3141_ = lean_ctor_get(v_l_3087_, 0);
lean_dec(v_unused_3141_);
v___x_3110_ = v_l_3087_;
v_isShared_3111_ = v_isSharedCheck_3136_;
goto v_resetjp_3109_;
}
else
{
lean_dec(v_l_3087_);
v___x_3110_ = lean_box(0);
v_isShared_3111_ = v_isSharedCheck_3136_;
goto v_resetjp_3109_;
}
v_resetjp_3109_:
{
lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___y_3115_; lean_object* v___y_3116_; lean_object* v___y_3117_; lean_object* v___y_3126_; 
v___x_3112_ = lean_nat_add(v___x_3082_, v_size_3083_);
v___x_3113_ = lean_nat_add(v___x_3112_, v_size_3084_);
lean_dec(v_size_3084_);
if (lean_obj_tag(v_l_3103_) == 0)
{
lean_object* v_size_3134_; 
v_size_3134_ = lean_ctor_get(v_l_3103_, 0);
lean_inc(v_size_3134_);
v___y_3126_ = v_size_3134_;
goto v___jp_3125_;
}
else
{
lean_object* v___x_3135_; 
v___x_3135_ = lean_unsigned_to_nat(0u);
v___y_3126_ = v___x_3135_;
goto v___jp_3125_;
}
v___jp_3114_:
{
lean_object* v___x_3118_; lean_object* v___x_3120_; 
v___x_3118_ = lean_nat_add(v___y_3116_, v___y_3117_);
lean_dec(v___y_3117_);
lean_dec(v___y_3116_);
if (v_isShared_3111_ == 0)
{
lean_ctor_set(v___x_3110_, 4, v_r_3088_);
lean_ctor_set(v___x_3110_, 3, v_r_3104_);
lean_ctor_set(v___x_3110_, 2, v_v_3086_);
lean_ctor_set(v___x_3110_, 1, v_k_3085_);
lean_ctor_set(v___x_3110_, 0, v___x_3118_);
v___x_3120_ = v___x_3110_;
goto v_reusejp_3119_;
}
else
{
lean_object* v_reuseFailAlloc_3124_; 
v_reuseFailAlloc_3124_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3124_, 0, v___x_3118_);
lean_ctor_set(v_reuseFailAlloc_3124_, 1, v_k_3085_);
lean_ctor_set(v_reuseFailAlloc_3124_, 2, v_v_3086_);
lean_ctor_set(v_reuseFailAlloc_3124_, 3, v_r_3104_);
lean_ctor_set(v_reuseFailAlloc_3124_, 4, v_r_3088_);
v___x_3120_ = v_reuseFailAlloc_3124_;
goto v_reusejp_3119_;
}
v_reusejp_3119_:
{
lean_object* v___x_3122_; 
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 4, v___x_3120_);
lean_ctor_set(v___x_3098_, 3, v___y_3115_);
lean_ctor_set(v___x_3098_, 2, v_v_3102_);
lean_ctor_set(v___x_3098_, 1, v_k_3101_);
lean_ctor_set(v___x_3098_, 0, v___x_3113_);
v___x_3122_ = v___x_3098_;
goto v_reusejp_3121_;
}
else
{
lean_object* v_reuseFailAlloc_3123_; 
v_reuseFailAlloc_3123_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3123_, 0, v___x_3113_);
lean_ctor_set(v_reuseFailAlloc_3123_, 1, v_k_3101_);
lean_ctor_set(v_reuseFailAlloc_3123_, 2, v_v_3102_);
lean_ctor_set(v_reuseFailAlloc_3123_, 3, v___y_3115_);
lean_ctor_set(v_reuseFailAlloc_3123_, 4, v___x_3120_);
v___x_3122_ = v_reuseFailAlloc_3123_;
goto v_reusejp_3121_;
}
v_reusejp_3121_:
{
return v___x_3122_;
}
}
}
v___jp_3125_:
{
lean_object* v___x_3127_; lean_object* v___x_3129_; 
v___x_3127_ = lean_nat_add(v___x_3112_, v___y_3126_);
lean_dec(v___y_3126_);
lean_dec(v___x_3112_);
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 4, v_l_3103_);
lean_ctor_set(v___x_2938_, 0, v___x_3127_);
v___x_3129_ = v___x_2938_;
goto v_reusejp_3128_;
}
else
{
lean_object* v_reuseFailAlloc_3133_; 
v_reuseFailAlloc_3133_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3133_, 0, v___x_3127_);
lean_ctor_set(v_reuseFailAlloc_3133_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_3133_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_3133_, 3, v_l_2935_);
lean_ctor_set(v_reuseFailAlloc_3133_, 4, v_l_3103_);
v___x_3129_ = v_reuseFailAlloc_3133_;
goto v_reusejp_3128_;
}
v_reusejp_3128_:
{
lean_object* v___x_3130_; 
v___x_3130_ = lean_nat_add(v___x_3082_, v_size_3105_);
if (lean_obj_tag(v_r_3104_) == 0)
{
lean_object* v_size_3131_; 
v_size_3131_ = lean_ctor_get(v_r_3104_, 0);
lean_inc(v_size_3131_);
v___y_3115_ = v___x_3129_;
v___y_3116_ = v___x_3130_;
v___y_3117_ = v_size_3131_;
goto v___jp_3114_;
}
else
{
lean_object* v___x_3132_; 
v___x_3132_ = lean_unsigned_to_nat(0u);
v___y_3115_ = v___x_3129_;
v___y_3116_ = v___x_3130_;
v___y_3117_ = v___x_3132_;
goto v___jp_3114_;
}
}
}
}
}
else
{
lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3146_; 
lean_del_object(v___x_2938_);
v___x_3142_ = lean_nat_add(v___x_3082_, v_size_3083_);
v___x_3143_ = lean_nat_add(v___x_3142_, v_size_3084_);
lean_dec(v_size_3084_);
v___x_3144_ = lean_nat_add(v___x_3142_, v_size_3100_);
lean_dec(v___x_3142_);
lean_inc_ref(v_l_2935_);
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 4, v_l_3087_);
lean_ctor_set(v___x_3098_, 3, v_l_2935_);
lean_ctor_set(v___x_3098_, 2, v_v_2934_);
lean_ctor_set(v___x_3098_, 1, v_k_2933_);
lean_ctor_set(v___x_3098_, 0, v___x_3144_);
v___x_3146_ = v___x_3098_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3159_; 
v_reuseFailAlloc_3159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3159_, 0, v___x_3144_);
lean_ctor_set(v_reuseFailAlloc_3159_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_3159_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_3159_, 3, v_l_2935_);
lean_ctor_set(v_reuseFailAlloc_3159_, 4, v_l_3087_);
v___x_3146_ = v_reuseFailAlloc_3159_;
goto v_reusejp_3145_;
}
v_reusejp_3145_:
{
lean_object* v___x_3148_; uint8_t v_isShared_3149_; uint8_t v_isSharedCheck_3153_; 
v_isSharedCheck_3153_ = !lean_is_exclusive(v_l_2935_);
if (v_isSharedCheck_3153_ == 0)
{
lean_object* v_unused_3154_; lean_object* v_unused_3155_; lean_object* v_unused_3156_; lean_object* v_unused_3157_; lean_object* v_unused_3158_; 
v_unused_3154_ = lean_ctor_get(v_l_2935_, 4);
lean_dec(v_unused_3154_);
v_unused_3155_ = lean_ctor_get(v_l_2935_, 3);
lean_dec(v_unused_3155_);
v_unused_3156_ = lean_ctor_get(v_l_2935_, 2);
lean_dec(v_unused_3156_);
v_unused_3157_ = lean_ctor_get(v_l_2935_, 1);
lean_dec(v_unused_3157_);
v_unused_3158_ = lean_ctor_get(v_l_2935_, 0);
lean_dec(v_unused_3158_);
v___x_3148_ = v_l_2935_;
v_isShared_3149_ = v_isSharedCheck_3153_;
goto v_resetjp_3147_;
}
else
{
lean_dec(v_l_2935_);
v___x_3148_ = lean_box(0);
v_isShared_3149_ = v_isSharedCheck_3153_;
goto v_resetjp_3147_;
}
v_resetjp_3147_:
{
lean_object* v___x_3151_; 
if (v_isShared_3149_ == 0)
{
lean_ctor_set(v___x_3148_, 4, v_r_3088_);
lean_ctor_set(v___x_3148_, 3, v___x_3146_);
lean_ctor_set(v___x_3148_, 2, v_v_3086_);
lean_ctor_set(v___x_3148_, 1, v_k_3085_);
lean_ctor_set(v___x_3148_, 0, v___x_3143_);
v___x_3151_ = v___x_3148_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3152_; 
v_reuseFailAlloc_3152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3152_, 0, v___x_3143_);
lean_ctor_set(v_reuseFailAlloc_3152_, 1, v_k_3085_);
lean_ctor_set(v_reuseFailAlloc_3152_, 2, v_v_3086_);
lean_ctor_set(v_reuseFailAlloc_3152_, 3, v___x_3146_);
lean_ctor_set(v_reuseFailAlloc_3152_, 4, v_r_3088_);
v___x_3151_ = v_reuseFailAlloc_3152_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
return v___x_3151_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3166_; 
v_l_3166_ = lean_ctor_get(v_impl_3081_, 3);
lean_inc(v_l_3166_);
if (lean_obj_tag(v_l_3166_) == 0)
{
lean_object* v_r_3167_; lean_object* v_k_3168_; lean_object* v_v_3169_; lean_object* v___x_3171_; uint8_t v_isShared_3172_; uint8_t v_isSharedCheck_3192_; 
v_r_3167_ = lean_ctor_get(v_impl_3081_, 4);
v_k_3168_ = lean_ctor_get(v_impl_3081_, 1);
v_v_3169_ = lean_ctor_get(v_impl_3081_, 2);
v_isSharedCheck_3192_ = !lean_is_exclusive(v_impl_3081_);
if (v_isSharedCheck_3192_ == 0)
{
lean_object* v_unused_3193_; lean_object* v_unused_3194_; 
v_unused_3193_ = lean_ctor_get(v_impl_3081_, 3);
lean_dec(v_unused_3193_);
v_unused_3194_ = lean_ctor_get(v_impl_3081_, 0);
lean_dec(v_unused_3194_);
v___x_3171_ = v_impl_3081_;
v_isShared_3172_ = v_isSharedCheck_3192_;
goto v_resetjp_3170_;
}
else
{
lean_inc(v_r_3167_);
lean_inc(v_v_3169_);
lean_inc(v_k_3168_);
lean_dec(v_impl_3081_);
v___x_3171_ = lean_box(0);
v_isShared_3172_ = v_isSharedCheck_3192_;
goto v_resetjp_3170_;
}
v_resetjp_3170_:
{
lean_object* v_k_3173_; lean_object* v_v_3174_; lean_object* v___x_3176_; uint8_t v_isShared_3177_; uint8_t v_isSharedCheck_3188_; 
v_k_3173_ = lean_ctor_get(v_l_3166_, 1);
v_v_3174_ = lean_ctor_get(v_l_3166_, 2);
v_isSharedCheck_3188_ = !lean_is_exclusive(v_l_3166_);
if (v_isSharedCheck_3188_ == 0)
{
lean_object* v_unused_3189_; lean_object* v_unused_3190_; lean_object* v_unused_3191_; 
v_unused_3189_ = lean_ctor_get(v_l_3166_, 4);
lean_dec(v_unused_3189_);
v_unused_3190_ = lean_ctor_get(v_l_3166_, 3);
lean_dec(v_unused_3190_);
v_unused_3191_ = lean_ctor_get(v_l_3166_, 0);
lean_dec(v_unused_3191_);
v___x_3176_ = v_l_3166_;
v_isShared_3177_ = v_isSharedCheck_3188_;
goto v_resetjp_3175_;
}
else
{
lean_inc(v_v_3174_);
lean_inc(v_k_3173_);
lean_dec(v_l_3166_);
v___x_3176_ = lean_box(0);
v_isShared_3177_ = v_isSharedCheck_3188_;
goto v_resetjp_3175_;
}
v_resetjp_3175_:
{
lean_object* v___x_3178_; lean_object* v___x_3180_; 
v___x_3178_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_3167_, 2);
if (v_isShared_3177_ == 0)
{
lean_ctor_set(v___x_3176_, 4, v_r_3167_);
lean_ctor_set(v___x_3176_, 3, v_r_3167_);
lean_ctor_set(v___x_3176_, 2, v_v_2934_);
lean_ctor_set(v___x_3176_, 1, v_k_2933_);
lean_ctor_set(v___x_3176_, 0, v___x_3082_);
v___x_3180_ = v___x_3176_;
goto v_reusejp_3179_;
}
else
{
lean_object* v_reuseFailAlloc_3187_; 
v_reuseFailAlloc_3187_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3187_, 0, v___x_3082_);
lean_ctor_set(v_reuseFailAlloc_3187_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_3187_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_3187_, 3, v_r_3167_);
lean_ctor_set(v_reuseFailAlloc_3187_, 4, v_r_3167_);
v___x_3180_ = v_reuseFailAlloc_3187_;
goto v_reusejp_3179_;
}
v_reusejp_3179_:
{
lean_object* v___x_3182_; 
lean_inc(v_r_3167_);
if (v_isShared_3172_ == 0)
{
lean_ctor_set(v___x_3171_, 3, v_r_3167_);
lean_ctor_set(v___x_3171_, 0, v___x_3082_);
v___x_3182_ = v___x_3171_;
goto v_reusejp_3181_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v___x_3082_);
lean_ctor_set(v_reuseFailAlloc_3186_, 1, v_k_3168_);
lean_ctor_set(v_reuseFailAlloc_3186_, 2, v_v_3169_);
lean_ctor_set(v_reuseFailAlloc_3186_, 3, v_r_3167_);
lean_ctor_set(v_reuseFailAlloc_3186_, 4, v_r_3167_);
v___x_3182_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3181_;
}
v_reusejp_3181_:
{
lean_object* v___x_3184_; 
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 4, v___x_3182_);
lean_ctor_set(v___x_2938_, 3, v___x_3180_);
lean_ctor_set(v___x_2938_, 2, v_v_3174_);
lean_ctor_set(v___x_2938_, 1, v_k_3173_);
lean_ctor_set(v___x_2938_, 0, v___x_3178_);
v___x_3184_ = v___x_2938_;
goto v_reusejp_3183_;
}
else
{
lean_object* v_reuseFailAlloc_3185_; 
v_reuseFailAlloc_3185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3185_, 0, v___x_3178_);
lean_ctor_set(v_reuseFailAlloc_3185_, 1, v_k_3173_);
lean_ctor_set(v_reuseFailAlloc_3185_, 2, v_v_3174_);
lean_ctor_set(v_reuseFailAlloc_3185_, 3, v___x_3180_);
lean_ctor_set(v_reuseFailAlloc_3185_, 4, v___x_3182_);
v___x_3184_ = v_reuseFailAlloc_3185_;
goto v_reusejp_3183_;
}
v_reusejp_3183_:
{
return v___x_3184_;
}
}
}
}
}
}
else
{
lean_object* v_r_3195_; 
v_r_3195_ = lean_ctor_get(v_impl_3081_, 4);
lean_inc(v_r_3195_);
if (lean_obj_tag(v_r_3195_) == 0)
{
lean_object* v_k_3196_; lean_object* v_v_3197_; lean_object* v___x_3199_; uint8_t v_isShared_3200_; uint8_t v_isSharedCheck_3208_; 
v_k_3196_ = lean_ctor_get(v_impl_3081_, 1);
v_v_3197_ = lean_ctor_get(v_impl_3081_, 2);
v_isSharedCheck_3208_ = !lean_is_exclusive(v_impl_3081_);
if (v_isSharedCheck_3208_ == 0)
{
lean_object* v_unused_3209_; lean_object* v_unused_3210_; lean_object* v_unused_3211_; 
v_unused_3209_ = lean_ctor_get(v_impl_3081_, 4);
lean_dec(v_unused_3209_);
v_unused_3210_ = lean_ctor_get(v_impl_3081_, 3);
lean_dec(v_unused_3210_);
v_unused_3211_ = lean_ctor_get(v_impl_3081_, 0);
lean_dec(v_unused_3211_);
v___x_3199_ = v_impl_3081_;
v_isShared_3200_ = v_isSharedCheck_3208_;
goto v_resetjp_3198_;
}
else
{
lean_inc(v_v_3197_);
lean_inc(v_k_3196_);
lean_dec(v_impl_3081_);
v___x_3199_ = lean_box(0);
v_isShared_3200_ = v_isSharedCheck_3208_;
goto v_resetjp_3198_;
}
v_resetjp_3198_:
{
lean_object* v___x_3201_; lean_object* v___x_3203_; 
v___x_3201_ = lean_unsigned_to_nat(3u);
if (v_isShared_3200_ == 0)
{
lean_ctor_set(v___x_3199_, 4, v_l_3166_);
lean_ctor_set(v___x_3199_, 2, v_v_2934_);
lean_ctor_set(v___x_3199_, 1, v_k_2933_);
lean_ctor_set(v___x_3199_, 0, v___x_3082_);
v___x_3203_ = v___x_3199_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v___x_3082_);
lean_ctor_set(v_reuseFailAlloc_3207_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_3207_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_3207_, 3, v_l_3166_);
lean_ctor_set(v_reuseFailAlloc_3207_, 4, v_l_3166_);
v___x_3203_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
lean_object* v___x_3205_; 
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 4, v_r_3195_);
lean_ctor_set(v___x_2938_, 3, v___x_3203_);
lean_ctor_set(v___x_2938_, 2, v_v_3197_);
lean_ctor_set(v___x_2938_, 1, v_k_3196_);
lean_ctor_set(v___x_2938_, 0, v___x_3201_);
v___x_3205_ = v___x_2938_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v___x_3201_);
lean_ctor_set(v_reuseFailAlloc_3206_, 1, v_k_3196_);
lean_ctor_set(v_reuseFailAlloc_3206_, 2, v_v_3197_);
lean_ctor_set(v_reuseFailAlloc_3206_, 3, v___x_3203_);
lean_ctor_set(v_reuseFailAlloc_3206_, 4, v_r_3195_);
v___x_3205_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
return v___x_3205_;
}
}
}
}
else
{
lean_object* v___x_3212_; lean_object* v___x_3214_; 
v___x_3212_ = lean_unsigned_to_nat(2u);
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 4, v_impl_3081_);
lean_ctor_set(v___x_2938_, 3, v_r_3195_);
lean_ctor_set(v___x_2938_, 0, v___x_3212_);
v___x_3214_ = v___x_2938_;
goto v_reusejp_3213_;
}
else
{
lean_object* v_reuseFailAlloc_3215_; 
v_reuseFailAlloc_3215_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3215_, 0, v___x_3212_);
lean_ctor_set(v_reuseFailAlloc_3215_, 1, v_k_2933_);
lean_ctor_set(v_reuseFailAlloc_3215_, 2, v_v_2934_);
lean_ctor_set(v_reuseFailAlloc_3215_, 3, v_r_3195_);
lean_ctor_set(v_reuseFailAlloc_3215_, 4, v_impl_3081_);
v___x_3214_ = v_reuseFailAlloc_3215_;
goto v_reusejp_3213_;
}
v_reusejp_3213_:
{
return v___x_3214_;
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
lean_object* v___x_3217_; lean_object* v___x_3218_; 
v___x_3217_ = lean_unsigned_to_nat(1u);
v___x_3218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3218_, 0, v___x_3217_);
lean_ctor_set(v___x_3218_, 1, v_k_2929_);
lean_ctor_set(v___x_3218_, 2, v_v_2930_);
lean_ctor_set(v___x_3218_, 3, v_t_2931_);
lean_ctor_set(v___x_3218_, 4, v_t_2931_);
return v___x_3218_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(lean_object* v_as_3219_, size_t v_sz_3220_, size_t v_i_3221_, lean_object* v_b_3222_){
_start:
{
uint8_t v___x_3224_; 
v___x_3224_ = lean_usize_dec_lt(v_i_3221_, v_sz_3220_);
if (v___x_3224_ == 0)
{
lean_object* v___x_3225_; 
v___x_3225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3225_, 0, v_b_3222_);
return v___x_3225_;
}
else
{
lean_object* v_fst_3226_; lean_object* v_snd_3227_; lean_object* v___x_3229_; uint8_t v_isShared_3230_; uint8_t v_isSharedCheck_3241_; 
v_fst_3226_ = lean_ctor_get(v_b_3222_, 0);
v_snd_3227_ = lean_ctor_get(v_b_3222_, 1);
v_isSharedCheck_3241_ = !lean_is_exclusive(v_b_3222_);
if (v_isSharedCheck_3241_ == 0)
{
v___x_3229_ = v_b_3222_;
v_isShared_3230_ = v_isSharedCheck_3241_;
goto v_resetjp_3228_;
}
else
{
lean_inc(v_snd_3227_);
lean_inc(v_fst_3226_);
lean_dec(v_b_3222_);
v___x_3229_ = lean_box(0);
v_isShared_3230_ = v_isSharedCheck_3241_;
goto v_resetjp_3228_;
}
v_resetjp_3228_:
{
lean_object* v_a_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3236_; 
v_a_3231_ = lean_array_uget_borrowed(v_as_3219_, v_i_3221_);
lean_inc(v_snd_3227_);
lean_inc(v_a_3231_);
v___x_3232_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_a_3231_, v_snd_3227_, v_fst_3226_);
v___x_3233_ = lean_unsigned_to_nat(1u);
v___x_3234_ = lean_nat_add(v_snd_3227_, v___x_3233_);
lean_dec(v_snd_3227_);
if (v_isShared_3230_ == 0)
{
lean_ctor_set(v___x_3229_, 1, v___x_3234_);
lean_ctor_set(v___x_3229_, 0, v___x_3232_);
v___x_3236_ = v___x_3229_;
goto v_reusejp_3235_;
}
else
{
lean_object* v_reuseFailAlloc_3240_; 
v_reuseFailAlloc_3240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3240_, 0, v___x_3232_);
lean_ctor_set(v_reuseFailAlloc_3240_, 1, v___x_3234_);
v___x_3236_ = v_reuseFailAlloc_3240_;
goto v_reusejp_3235_;
}
v_reusejp_3235_:
{
size_t v___x_3237_; size_t v___x_3238_; 
v___x_3237_ = ((size_t)1ULL);
v___x_3238_ = lean_usize_add(v_i_3221_, v___x_3237_);
v_i_3221_ = v___x_3238_;
v_b_3222_ = v___x_3236_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg___boxed(lean_object* v_as_3242_, lean_object* v_sz_3243_, lean_object* v_i_3244_, lean_object* v_b_3245_, lean_object* v___y_3246_){
_start:
{
size_t v_sz_boxed_3247_; size_t v_i_boxed_3248_; lean_object* v_res_3249_; 
v_sz_boxed_3247_ = lean_unbox_usize(v_sz_3243_);
lean_dec(v_sz_3243_);
v_i_boxed_3248_ = lean_unbox_usize(v_i_3244_);
lean_dec(v_i_3244_);
v_res_3249_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(v_as_3242_, v_sz_boxed_3247_, v_i_boxed_3248_, v_b_3245_);
lean_dec_ref(v_as_3242_);
return v_res_3249_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2(size_t v_sz_3250_, size_t v_i_3251_, lean_object* v_bs_3252_){
_start:
{
uint8_t v___x_3253_; 
v___x_3253_ = lean_usize_dec_lt(v_i_3251_, v_sz_3250_);
if (v___x_3253_ == 0)
{
return v_bs_3252_;
}
else
{
lean_object* v_v_3254_; lean_object* v___x_3255_; lean_object* v_bs_x27_3256_; lean_object* v___x_3257_; size_t v___x_3258_; size_t v___x_3259_; lean_object* v___x_3260_; 
v_v_3254_ = lean_array_uget(v_bs_3252_, v_i_3251_);
v___x_3255_ = lean_unsigned_to_nat(0u);
v_bs_x27_3256_ = lean_array_uset(v_bs_3252_, v_i_3251_, v___x_3255_);
v___x_3257_ = l_Lean_Expr_fvarId_x21(v_v_3254_);
lean_dec(v_v_3254_);
v___x_3258_ = ((size_t)1ULL);
v___x_3259_ = lean_usize_add(v_i_3251_, v___x_3258_);
v___x_3260_ = lean_array_uset(v_bs_x27_3256_, v_i_3251_, v___x_3257_);
v_i_3251_ = v___x_3259_;
v_bs_3252_ = v___x_3260_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2___boxed(lean_object* v_sz_3262_, lean_object* v_i_3263_, lean_object* v_bs_3264_){
_start:
{
size_t v_sz_boxed_3265_; size_t v_i_boxed_3266_; lean_object* v_res_3267_; 
v_sz_boxed_3265_ = lean_unbox_usize(v_sz_3262_);
lean_dec(v_sz_3262_);
v_i_boxed_3266_ = lean_unbox_usize(v_i_3263_);
lean_dec(v_i_3263_);
v_res_3267_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2(v_sz_boxed_3265_, v_i_boxed_3266_, v_bs_3264_);
return v_res_3267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(lean_object* v_f_3268_, lean_object* v_a_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_){
_start:
{
lean_object* v___y_3278_; lean_object* v___x_3281_; uint8_t v_debug_3282_; 
v___x_3281_ = lean_st_ref_get(v___y_3271_);
v_debug_3282_ = lean_ctor_get_uint8(v___x_3281_, sizeof(void*)*13);
lean_dec(v___x_3281_);
if (v_debug_3282_ == 0)
{
v___y_3278_ = v___y_3271_;
goto v___jp_3277_;
}
else
{
lean_object* v___x_3283_; 
v___x_3283_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_3268_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_, v___y_3274_, v___y_3275_);
if (lean_obj_tag(v___x_3283_) == 0)
{
lean_object* v___x_3284_; 
lean_dec_ref_known(v___x_3283_, 1);
v___x_3284_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_, v___y_3274_, v___y_3275_);
if (lean_obj_tag(v___x_3284_) == 0)
{
lean_dec_ref_known(v___x_3284_, 1);
v___y_3278_ = v___y_3271_;
goto v___jp_3277_;
}
else
{
lean_object* v_a_3285_; lean_object* v___x_3287_; uint8_t v_isShared_3288_; uint8_t v_isSharedCheck_3292_; 
lean_dec_ref(v_a_3269_);
lean_dec_ref(v_f_3268_);
v_a_3285_ = lean_ctor_get(v___x_3284_, 0);
v_isSharedCheck_3292_ = !lean_is_exclusive(v___x_3284_);
if (v_isSharedCheck_3292_ == 0)
{
v___x_3287_ = v___x_3284_;
v_isShared_3288_ = v_isSharedCheck_3292_;
goto v_resetjp_3286_;
}
else
{
lean_inc(v_a_3285_);
lean_dec(v___x_3284_);
v___x_3287_ = lean_box(0);
v_isShared_3288_ = v_isSharedCheck_3292_;
goto v_resetjp_3286_;
}
v_resetjp_3286_:
{
lean_object* v___x_3290_; 
if (v_isShared_3288_ == 0)
{
v___x_3290_ = v___x_3287_;
goto v_reusejp_3289_;
}
else
{
lean_object* v_reuseFailAlloc_3291_; 
v_reuseFailAlloc_3291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3291_, 0, v_a_3285_);
v___x_3290_ = v_reuseFailAlloc_3291_;
goto v_reusejp_3289_;
}
v_reusejp_3289_:
{
return v___x_3290_;
}
}
}
}
else
{
lean_object* v_a_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3300_; 
lean_dec_ref(v_a_3269_);
lean_dec_ref(v_f_3268_);
v_a_3293_ = lean_ctor_get(v___x_3283_, 0);
v_isSharedCheck_3300_ = !lean_is_exclusive(v___x_3283_);
if (v_isSharedCheck_3300_ == 0)
{
v___x_3295_ = v___x_3283_;
v_isShared_3296_ = v_isSharedCheck_3300_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_a_3293_);
lean_dec(v___x_3283_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3300_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
lean_object* v___x_3298_; 
if (v_isShared_3296_ == 0)
{
v___x_3298_ = v___x_3295_;
goto v_reusejp_3297_;
}
else
{
lean_object* v_reuseFailAlloc_3299_; 
v_reuseFailAlloc_3299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3299_, 0, v_a_3293_);
v___x_3298_ = v_reuseFailAlloc_3299_;
goto v_reusejp_3297_;
}
v_reusejp_3297_:
{
return v___x_3298_;
}
}
}
}
v___jp_3277_:
{
lean_object* v___x_3279_; lean_object* v___x_3280_; 
v___x_3279_ = l_Lean_Expr_app___override(v_f_3268_, v_a_3269_);
v___x_3280_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_3279_, v___y_3278_);
return v___x_3280_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg___boxed(lean_object* v_f_3301_, lean_object* v_a_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_){
_start:
{
lean_object* v_res_3310_; 
v_res_3310_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(v_f_3301_, v_a_3302_, v___y_3303_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_, v___y_3308_);
lean_dec(v___y_3308_);
lean_dec_ref(v___y_3307_);
lean_dec(v___y_3306_);
lean_dec_ref(v___y_3305_);
lean_dec(v___y_3304_);
lean_dec_ref(v___y_3303_);
return v_res_3310_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0(lean_object* v_body_3314_, lean_object* v_binderType_3315_, lean_object* v_binderName_3316_, uint8_t v_binderInfo_3317_, lean_object* v_e_3318_, lean_object* v_x_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_){
_start:
{
lean_object* v_universalFVars_3329_; lean_object* v_depth_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; size_t v_sz_3334_; lean_object* v___x_3335_; size_t v___x_3336_; lean_object* v_fvars_3337_; lean_object* v___x_3338_; size_t v_sz_3339_; lean_object* v___x_3340_; 
v_universalFVars_3329_ = lean_ctor_get(v___y_3320_, 0);
v_depth_3330_ = lean_ctor_get(v___y_3320_, 1);
v___x_3331_ = lean_unsigned_to_nat(1u);
v___x_3332_ = lean_mk_empty_array_with_capacity(v___x_3331_);
lean_inc_ref(v_x_3319_);
v___x_3333_ = lean_array_push(v___x_3332_, v_x_3319_);
v_sz_3334_ = lean_array_size(v___x_3333_);
v___x_3335_ = lean_expr_instantiate1(v_body_3314_, v_x_3319_);
lean_dec_ref(v_x_3319_);
v___x_3336_ = ((size_t)0ULL);
lean_inc_ref(v___x_3333_);
v_fvars_3337_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__2(v_sz_3334_, v___x_3336_, v___x_3333_);
lean_inc(v_depth_3330_);
lean_inc(v_universalFVars_3329_);
v___x_3338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3338_, 0, v_universalFVars_3329_);
lean_ctor_set(v___x_3338_, 1, v_depth_3330_);
v_sz_3339_ = lean_array_size(v_fvars_3337_);
v___x_3340_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(v_fvars_3337_, v_sz_3339_, v___x_3336_, v___x_3338_);
lean_dec_ref(v_fvars_3337_);
if (lean_obj_tag(v___x_3340_) == 0)
{
lean_object* v_a_3341_; lean_object* v_fst_3342_; lean_object* v_snd_3343_; lean_object* v___x_3345_; uint8_t v_isShared_3346_; uint8_t v_isSharedCheck_3443_; 
v_a_3341_ = lean_ctor_get(v___x_3340_, 0);
lean_inc(v_a_3341_);
lean_dec_ref_known(v___x_3340_, 1);
v_fst_3342_ = lean_ctor_get(v_a_3341_, 0);
v_snd_3343_ = lean_ctor_get(v_a_3341_, 1);
v_isSharedCheck_3443_ = !lean_is_exclusive(v_a_3341_);
if (v_isSharedCheck_3443_ == 0)
{
v___x_3345_ = v_a_3341_;
v_isShared_3346_ = v_isSharedCheck_3443_;
goto v_resetjp_3344_;
}
else
{
lean_inc(v_snd_3343_);
lean_inc(v_fst_3342_);
lean_dec(v_a_3341_);
v___x_3345_ = lean_box(0);
v_isShared_3346_ = v_isSharedCheck_3443_;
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
lean_object* v_reuseFailAlloc_3442_; 
v_reuseFailAlloc_3442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3442_, 0, v_fst_3342_);
lean_ctor_set(v_reuseFailAlloc_3442_, 1, v_snd_3343_);
v___x_3348_ = v_reuseFailAlloc_3442_;
goto v_reusejp_3347_;
}
v_reusejp_3347_:
{
lean_object* v___x_3349_; 
v___x_3349_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v___x_3335_, v___x_3348_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_);
lean_dec_ref(v___x_3348_);
if (lean_obj_tag(v___x_3349_) == 0)
{
lean_object* v_a_3350_; lean_object* v___x_3352_; uint8_t v_isShared_3353_; uint8_t v_isSharedCheck_3441_; 
v_a_3350_ = lean_ctor_get(v___x_3349_, 0);
v_isSharedCheck_3441_ = !lean_is_exclusive(v___x_3349_);
if (v_isSharedCheck_3441_ == 0)
{
v___x_3352_ = v___x_3349_;
v_isShared_3353_ = v_isSharedCheck_3441_;
goto v_resetjp_3351_;
}
else
{
lean_inc(v_a_3350_);
lean_dec(v___x_3349_);
v___x_3352_ = lean_box(0);
v_isShared_3353_ = v_isSharedCheck_3441_;
goto v_resetjp_3351_;
}
v_resetjp_3351_:
{
lean_object* v_snd_3354_; 
v_snd_3354_ = lean_ctor_get(v_a_3350_, 1);
lean_inc(v_snd_3354_);
if (lean_obj_tag(v_snd_3354_) == 1)
{
lean_object* v_fst_3355_; lean_object* v___x_3357_; uint8_t v_isShared_3358_; uint8_t v_isSharedCheck_3426_; 
lean_del_object(v___x_3352_);
lean_dec_ref(v_e_3318_);
v_fst_3355_ = lean_ctor_get(v_a_3350_, 0);
v_isSharedCheck_3426_ = !lean_is_exclusive(v_a_3350_);
if (v_isSharedCheck_3426_ == 0)
{
lean_object* v_unused_3427_; 
v_unused_3427_ = lean_ctor_get(v_a_3350_, 1);
lean_dec(v_unused_3427_);
v___x_3357_ = v_a_3350_;
v_isShared_3358_ = v_isSharedCheck_3426_;
goto v_resetjp_3356_;
}
else
{
lean_inc(v_fst_3355_);
lean_dec(v_a_3350_);
v___x_3357_ = lean_box(0);
v_isShared_3358_ = v_isSharedCheck_3426_;
goto v_resetjp_3356_;
}
v_resetjp_3356_:
{
lean_object* v_val_3359_; lean_object* v___x_3361_; uint8_t v_isShared_3362_; uint8_t v_isSharedCheck_3425_; 
v_val_3359_ = lean_ctor_get(v_snd_3354_, 0);
v_isSharedCheck_3425_ = !lean_is_exclusive(v_snd_3354_);
if (v_isSharedCheck_3425_ == 0)
{
v___x_3361_ = v_snd_3354_;
v_isShared_3362_ = v_isSharedCheck_3425_;
goto v_resetjp_3360_;
}
else
{
lean_inc(v_val_3359_);
lean_dec(v_snd_3354_);
v___x_3361_ = lean_box(0);
v_isShared_3362_ = v_isSharedCheck_3425_;
goto v_resetjp_3360_;
}
v_resetjp_3360_:
{
lean_object* v___x_3363_; 
lean_inc_ref(v_binderType_3315_);
v___x_3363_ = l_Lean_Meta_getLevel(v_binderType_3315_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_);
if (lean_obj_tag(v___x_3363_) == 0)
{
lean_object* v_a_3364_; uint8_t v___x_3365_; uint8_t v___x_3366_; uint8_t v___x_3367_; lean_object* v___x_3368_; 
v_a_3364_ = lean_ctor_get(v___x_3363_, 0);
lean_inc(v_a_3364_);
lean_dec_ref_known(v___x_3363_, 1);
v___x_3365_ = 0;
v___x_3366_ = 1;
v___x_3367_ = 1;
lean_inc(v_fst_3355_);
v___x_3368_ = l_Lean_Meta_mkLambdaFVars(v___x_3333_, v_fst_3355_, v___x_3365_, v___x_3366_, v___x_3365_, v___x_3366_, v___x_3367_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_);
if (lean_obj_tag(v___x_3368_) == 0)
{
lean_object* v_a_3369_; lean_object* v___x_3370_; 
v_a_3369_ = lean_ctor_get(v___x_3368_, 0);
lean_inc(v_a_3369_);
lean_dec_ref_known(v___x_3368_, 1);
v___x_3370_ = l_Lean_Meta_mkLambdaFVars(v___x_3333_, v_val_3359_, v___x_3365_, v___x_3366_, v___x_3365_, v___x_3366_, v___x_3367_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_);
if (lean_obj_tag(v___x_3370_) == 0)
{
lean_object* v_a_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; 
v_a_3371_ = lean_ctor_get(v___x_3370_, 0);
lean_inc(v_a_3371_);
lean_dec_ref_known(v___x_3370_, 1);
v___x_3372_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___closed__1));
v___x_3373_ = lean_box(0);
v___x_3374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3374_, 0, v_a_3364_);
lean_ctor_set(v___x_3374_, 1, v___x_3373_);
v___x_3375_ = l_Lean_mkConst(v___x_3372_, v___x_3374_);
lean_inc_ref(v_binderType_3315_);
v___x_3376_ = l_Lean_Expr_lam___override(v_binderName_3316_, v_binderType_3315_, v_body_3314_, v_binderInfo_3317_);
v___x_3377_ = l_Lean_mkApp4(v___x_3375_, v_binderType_3315_, v___x_3376_, v_a_3369_, v_a_3371_);
v___x_3378_ = l_Lean_Meta_mkForallFVars(v___x_3333_, v_fst_3355_, v___x_3365_, v___x_3366_, v___x_3366_, v___x_3367_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_);
lean_dec_ref(v___x_3333_);
if (lean_obj_tag(v___x_3378_) == 0)
{
lean_object* v_a_3379_; lean_object* v___x_3381_; uint8_t v_isShared_3382_; uint8_t v_isSharedCheck_3392_; 
v_a_3379_ = lean_ctor_get(v___x_3378_, 0);
v_isSharedCheck_3392_ = !lean_is_exclusive(v___x_3378_);
if (v_isSharedCheck_3392_ == 0)
{
v___x_3381_ = v___x_3378_;
v_isShared_3382_ = v_isSharedCheck_3392_;
goto v_resetjp_3380_;
}
else
{
lean_inc(v_a_3379_);
lean_dec(v___x_3378_);
v___x_3381_ = lean_box(0);
v_isShared_3382_ = v_isSharedCheck_3392_;
goto v_resetjp_3380_;
}
v_resetjp_3380_:
{
lean_object* v___x_3384_; 
if (v_isShared_3362_ == 0)
{
lean_ctor_set(v___x_3361_, 0, v___x_3377_);
v___x_3384_ = v___x_3361_;
goto v_reusejp_3383_;
}
else
{
lean_object* v_reuseFailAlloc_3391_; 
v_reuseFailAlloc_3391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3391_, 0, v___x_3377_);
v___x_3384_ = v_reuseFailAlloc_3391_;
goto v_reusejp_3383_;
}
v_reusejp_3383_:
{
lean_object* v___x_3386_; 
if (v_isShared_3358_ == 0)
{
lean_ctor_set(v___x_3357_, 1, v___x_3384_);
lean_ctor_set(v___x_3357_, 0, v_a_3379_);
v___x_3386_ = v___x_3357_;
goto v_reusejp_3385_;
}
else
{
lean_object* v_reuseFailAlloc_3390_; 
v_reuseFailAlloc_3390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3390_, 0, v_a_3379_);
lean_ctor_set(v_reuseFailAlloc_3390_, 1, v___x_3384_);
v___x_3386_ = v_reuseFailAlloc_3390_;
goto v_reusejp_3385_;
}
v_reusejp_3385_:
{
lean_object* v___x_3388_; 
if (v_isShared_3382_ == 0)
{
lean_ctor_set(v___x_3381_, 0, v___x_3386_);
v___x_3388_ = v___x_3381_;
goto v_reusejp_3387_;
}
else
{
lean_object* v_reuseFailAlloc_3389_; 
v_reuseFailAlloc_3389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3389_, 0, v___x_3386_);
v___x_3388_ = v_reuseFailAlloc_3389_;
goto v_reusejp_3387_;
}
v_reusejp_3387_:
{
return v___x_3388_;
}
}
}
}
}
else
{
lean_object* v_a_3393_; lean_object* v___x_3395_; uint8_t v_isShared_3396_; uint8_t v_isSharedCheck_3400_; 
lean_dec_ref(v___x_3377_);
lean_del_object(v___x_3361_);
lean_del_object(v___x_3357_);
v_a_3393_ = lean_ctor_get(v___x_3378_, 0);
v_isSharedCheck_3400_ = !lean_is_exclusive(v___x_3378_);
if (v_isSharedCheck_3400_ == 0)
{
v___x_3395_ = v___x_3378_;
v_isShared_3396_ = v_isSharedCheck_3400_;
goto v_resetjp_3394_;
}
else
{
lean_inc(v_a_3393_);
lean_dec(v___x_3378_);
v___x_3395_ = lean_box(0);
v_isShared_3396_ = v_isSharedCheck_3400_;
goto v_resetjp_3394_;
}
v_resetjp_3394_:
{
lean_object* v___x_3398_; 
if (v_isShared_3396_ == 0)
{
v___x_3398_ = v___x_3395_;
goto v_reusejp_3397_;
}
else
{
lean_object* v_reuseFailAlloc_3399_; 
v_reuseFailAlloc_3399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3399_, 0, v_a_3393_);
v___x_3398_ = v_reuseFailAlloc_3399_;
goto v_reusejp_3397_;
}
v_reusejp_3397_:
{
return v___x_3398_;
}
}
}
}
else
{
lean_object* v_a_3401_; lean_object* v___x_3403_; uint8_t v_isShared_3404_; uint8_t v_isSharedCheck_3408_; 
lean_dec(v_a_3369_);
lean_dec(v_a_3364_);
lean_del_object(v___x_3361_);
lean_del_object(v___x_3357_);
lean_dec(v_fst_3355_);
lean_dec_ref(v___x_3333_);
lean_dec(v_binderName_3316_);
lean_dec_ref(v_binderType_3315_);
lean_dec_ref(v_body_3314_);
v_a_3401_ = lean_ctor_get(v___x_3370_, 0);
v_isSharedCheck_3408_ = !lean_is_exclusive(v___x_3370_);
if (v_isSharedCheck_3408_ == 0)
{
v___x_3403_ = v___x_3370_;
v_isShared_3404_ = v_isSharedCheck_3408_;
goto v_resetjp_3402_;
}
else
{
lean_inc(v_a_3401_);
lean_dec(v___x_3370_);
v___x_3403_ = lean_box(0);
v_isShared_3404_ = v_isSharedCheck_3408_;
goto v_resetjp_3402_;
}
v_resetjp_3402_:
{
lean_object* v___x_3406_; 
if (v_isShared_3404_ == 0)
{
v___x_3406_ = v___x_3403_;
goto v_reusejp_3405_;
}
else
{
lean_object* v_reuseFailAlloc_3407_; 
v_reuseFailAlloc_3407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3407_, 0, v_a_3401_);
v___x_3406_ = v_reuseFailAlloc_3407_;
goto v_reusejp_3405_;
}
v_reusejp_3405_:
{
return v___x_3406_;
}
}
}
}
else
{
lean_object* v_a_3409_; lean_object* v___x_3411_; uint8_t v_isShared_3412_; uint8_t v_isSharedCheck_3416_; 
lean_dec(v_a_3364_);
lean_del_object(v___x_3361_);
lean_dec(v_val_3359_);
lean_del_object(v___x_3357_);
lean_dec(v_fst_3355_);
lean_dec_ref(v___x_3333_);
lean_dec(v_binderName_3316_);
lean_dec_ref(v_binderType_3315_);
lean_dec_ref(v_body_3314_);
v_a_3409_ = lean_ctor_get(v___x_3368_, 0);
v_isSharedCheck_3416_ = !lean_is_exclusive(v___x_3368_);
if (v_isSharedCheck_3416_ == 0)
{
v___x_3411_ = v___x_3368_;
v_isShared_3412_ = v_isSharedCheck_3416_;
goto v_resetjp_3410_;
}
else
{
lean_inc(v_a_3409_);
lean_dec(v___x_3368_);
v___x_3411_ = lean_box(0);
v_isShared_3412_ = v_isSharedCheck_3416_;
goto v_resetjp_3410_;
}
v_resetjp_3410_:
{
lean_object* v___x_3414_; 
if (v_isShared_3412_ == 0)
{
v___x_3414_ = v___x_3411_;
goto v_reusejp_3413_;
}
else
{
lean_object* v_reuseFailAlloc_3415_; 
v_reuseFailAlloc_3415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3415_, 0, v_a_3409_);
v___x_3414_ = v_reuseFailAlloc_3415_;
goto v_reusejp_3413_;
}
v_reusejp_3413_:
{
return v___x_3414_;
}
}
}
}
else
{
lean_object* v_a_3417_; lean_object* v___x_3419_; uint8_t v_isShared_3420_; uint8_t v_isSharedCheck_3424_; 
lean_del_object(v___x_3361_);
lean_dec(v_val_3359_);
lean_del_object(v___x_3357_);
lean_dec(v_fst_3355_);
lean_dec_ref(v___x_3333_);
lean_dec(v_binderName_3316_);
lean_dec_ref(v_binderType_3315_);
lean_dec_ref(v_body_3314_);
v_a_3417_ = lean_ctor_get(v___x_3363_, 0);
v_isSharedCheck_3424_ = !lean_is_exclusive(v___x_3363_);
if (v_isSharedCheck_3424_ == 0)
{
v___x_3419_ = v___x_3363_;
v_isShared_3420_ = v_isSharedCheck_3424_;
goto v_resetjp_3418_;
}
else
{
lean_inc(v_a_3417_);
lean_dec(v___x_3363_);
v___x_3419_ = lean_box(0);
v_isShared_3420_ = v_isSharedCheck_3424_;
goto v_resetjp_3418_;
}
v_resetjp_3418_:
{
lean_object* v___x_3422_; 
if (v_isShared_3420_ == 0)
{
v___x_3422_ = v___x_3419_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3423_; 
v_reuseFailAlloc_3423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3423_, 0, v_a_3417_);
v___x_3422_ = v_reuseFailAlloc_3423_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
return v___x_3422_;
}
}
}
}
}
}
else
{
lean_object* v___x_3429_; uint8_t v_isShared_3430_; uint8_t v_isSharedCheck_3438_; 
lean_dec(v_snd_3354_);
lean_dec_ref(v___x_3333_);
lean_dec(v_binderName_3316_);
lean_dec_ref(v_binderType_3315_);
lean_dec_ref(v_body_3314_);
v_isSharedCheck_3438_ = !lean_is_exclusive(v_a_3350_);
if (v_isSharedCheck_3438_ == 0)
{
lean_object* v_unused_3439_; lean_object* v_unused_3440_; 
v_unused_3439_ = lean_ctor_get(v_a_3350_, 1);
lean_dec(v_unused_3439_);
v_unused_3440_ = lean_ctor_get(v_a_3350_, 0);
lean_dec(v_unused_3440_);
v___x_3429_ = v_a_3350_;
v_isShared_3430_ = v_isSharedCheck_3438_;
goto v_resetjp_3428_;
}
else
{
lean_dec(v_a_3350_);
v___x_3429_ = lean_box(0);
v_isShared_3430_ = v_isSharedCheck_3438_;
goto v_resetjp_3428_;
}
v_resetjp_3428_:
{
lean_object* v___x_3431_; lean_object* v___x_3433_; 
v___x_3431_ = lean_box(0);
if (v_isShared_3430_ == 0)
{
lean_ctor_set(v___x_3429_, 1, v___x_3431_);
lean_ctor_set(v___x_3429_, 0, v_e_3318_);
v___x_3433_ = v___x_3429_;
goto v_reusejp_3432_;
}
else
{
lean_object* v_reuseFailAlloc_3437_; 
v_reuseFailAlloc_3437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3437_, 0, v_e_3318_);
lean_ctor_set(v_reuseFailAlloc_3437_, 1, v___x_3431_);
v___x_3433_ = v_reuseFailAlloc_3437_;
goto v_reusejp_3432_;
}
v_reusejp_3432_:
{
lean_object* v___x_3435_; 
if (v_isShared_3353_ == 0)
{
lean_ctor_set(v___x_3352_, 0, v___x_3433_);
v___x_3435_ = v___x_3352_;
goto v_reusejp_3434_;
}
else
{
lean_object* v_reuseFailAlloc_3436_; 
v_reuseFailAlloc_3436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3436_, 0, v___x_3433_);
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
else
{
lean_dec_ref(v___x_3333_);
lean_dec_ref(v_e_3318_);
lean_dec(v_binderName_3316_);
lean_dec_ref(v_binderType_3315_);
lean_dec_ref(v_body_3314_);
return v___x_3349_;
}
}
}
}
else
{
lean_object* v_a_3444_; lean_object* v___x_3446_; uint8_t v_isShared_3447_; uint8_t v_isSharedCheck_3451_; 
lean_dec_ref(v___x_3335_);
lean_dec_ref(v___x_3333_);
lean_dec_ref(v_e_3318_);
lean_dec(v_binderName_3316_);
lean_dec_ref(v_binderType_3315_);
lean_dec_ref(v_body_3314_);
v_a_3444_ = lean_ctor_get(v___x_3340_, 0);
v_isSharedCheck_3451_ = !lean_is_exclusive(v___x_3340_);
if (v_isSharedCheck_3451_ == 0)
{
v___x_3446_ = v___x_3340_;
v_isShared_3447_ = v_isSharedCheck_3451_;
goto v_resetjp_3445_;
}
else
{
lean_inc(v_a_3444_);
lean_dec(v___x_3340_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___boxed(lean_object* v_body_3452_, lean_object* v_binderType_3453_, lean_object* v_binderName_3454_, lean_object* v_binderInfo_3455_, lean_object* v_e_3456_, lean_object* v_x_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_){
_start:
{
uint8_t v_binderInfo_29603__boxed_3467_; lean_object* v_res_3468_; 
v_binderInfo_29603__boxed_3467_ = lean_unbox(v_binderInfo_3455_);
v_res_3468_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0(v_body_3452_, v_binderType_3453_, v_binderName_3454_, v_binderInfo_29603__boxed_3467_, v_e_3456_, v_x_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v___y_3462_, v___y_3463_, v___y_3464_, v___y_3465_);
lean_dec(v___y_3465_);
lean_dec_ref(v___y_3464_);
lean_dec(v___y_3463_);
lean_dec_ref(v___y_3462_);
lean_dec(v___y_3461_);
lean_dec_ref(v___y_3460_);
lean_dec(v___y_3459_);
lean_dec_ref(v___y_3458_);
return v_res_3468_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4(void){
_start:
{
lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; 
v___x_3475_ = lean_box(0);
v___x_3476_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1));
v___x_3477_ = l_Lean_mkConst(v___x_3476_, v___x_3475_);
return v___x_3477_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5(void){
_start:
{
lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; 
v___x_3478_ = lean_box(0);
v___x_3479_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__3));
v___x_3480_ = l_Lean_mkConst(v___x_3479_, v___x_3478_);
return v___x_3480_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15(void){
_start:
{
lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; 
v___x_3497_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3);
v___x_3498_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__14));
v___x_3499_ = l_Lean_mkConst(v___x_3498_, v___x_3497_);
return v___x_3499_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17(void){
_start:
{
lean_object* v___x_3501_; lean_object* v___x_3502_; 
v___x_3501_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__16));
v___x_3502_ = l_Lean_stringToMessageData(v___x_3501_);
return v___x_3502_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19(void){
_start:
{
lean_object* v___x_3504_; lean_object* v___x_3505_; 
v___x_3504_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__18));
v___x_3505_ = l_Lean_stringToMessageData(v___x_3504_);
return v___x_3505_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21(void){
_start:
{
lean_object* v___x_3507_; lean_object* v___x_3508_; 
v___x_3507_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__20));
v___x_3508_ = l_Lean_stringToMessageData(v___x_3507_);
return v___x_3508_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(lean_object* v_e_3509_, lean_object* v_a_3510_, lean_object* v_a_3511_, lean_object* v_a_3512_, lean_object* v_a_3513_, lean_object* v_a_3514_, lean_object* v_a_3515_, lean_object* v_a_3516_, lean_object* v_a_3517_){
_start:
{
if (lean_obj_tag(v_e_3509_) == 7)
{
lean_object* v_binderName_3523_; lean_object* v_binderType_3524_; lean_object* v_body_3525_; uint8_t v_binderInfo_3526_; lean_object* v___x_3527_; lean_object* v___f_3528_; uint8_t v___x_3529_; lean_object* v___x_3530_; 
v_binderName_3523_ = lean_ctor_get(v_e_3509_, 0);
lean_inc_n(v_binderName_3523_, 2);
v_binderType_3524_ = lean_ctor_get(v_e_3509_, 1);
lean_inc_ref_n(v_binderType_3524_, 2);
v_body_3525_ = lean_ctor_get(v_e_3509_, 2);
lean_inc_ref(v_body_3525_);
v_binderInfo_3526_ = lean_ctor_get_uint8(v_e_3509_, sizeof(void*)*3 + 8);
v___x_3527_ = lean_box(v_binderInfo_3526_);
v___f_3528_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___lam__0___boxed), 15, 5);
lean_closure_set(v___f_3528_, 0, v_body_3525_);
lean_closure_set(v___f_3528_, 1, v_binderType_3524_);
lean_closure_set(v___f_3528_, 2, v_binderName_3523_);
lean_closure_set(v___f_3528_, 3, v___x_3527_);
lean_closure_set(v___f_3528_, 4, v_e_3509_);
v___x_3529_ = 0;
v___x_3530_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(v_binderName_3523_, v_binderInfo_3526_, v_binderType_3524_, v___f_3528_, v___x_3529_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
return v___x_3530_;
}
else
{
lean_object* v___x_3531_; 
lean_inc_ref(v_e_3509_);
v___x_3531_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_3509_, v_a_3515_);
if (lean_obj_tag(v___x_3531_) == 0)
{
lean_object* v_a_3532_; lean_object* v___x_3533_; uint8_t v___x_3534_; 
v_a_3532_ = lean_ctor_get(v___x_3531_, 0);
lean_inc(v_a_3532_);
lean_dec_ref_known(v___x_3531_, 1);
v___x_3533_ = l_Lean_Expr_cleanupAnnotations(v_a_3532_);
lean_dec(v_a_3532_);
v___x_3534_ = l_Lean_Expr_isApp(v___x_3533_);
if (v___x_3534_ == 0)
{
lean_dec_ref(v___x_3533_);
goto v___jp_3519_;
}
else
{
lean_object* v___x_3535_; uint8_t v___x_3536_; 
v___x_3535_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3533_);
v___x_3536_ = l_Lean_Expr_isApp(v___x_3535_);
if (v___x_3536_ == 0)
{
lean_dec_ref(v___x_3535_);
lean_dec_ref(v___x_3533_);
goto v___jp_3519_;
}
else
{
lean_object* v_arg_3537_; lean_object* v_arg_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; uint8_t v___x_3541_; 
v_arg_3537_ = lean_ctor_get(v___x_3533_, 1);
lean_inc_ref(v_arg_3537_);
lean_dec_ref(v___x_3533_);
v_arg_3538_ = lean_ctor_get(v___x_3535_, 1);
lean_inc_ref(v_arg_3538_);
v___x_3539_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3535_);
lean_dec_ref(v___x_3535_);
v___x_3540_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__1));
v___x_3541_ = l_Lean_Expr_isConstOf(v___x_3539_, v___x_3540_);
if (v___x_3541_ == 0)
{
lean_object* v___x_3542_; uint8_t v___x_3543_; 
v___x_3542_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__3));
v___x_3543_ = l_Lean_Expr_isConstOf(v___x_3539_, v___x_3542_);
if (v___x_3543_ == 0)
{
lean_object* v___x_3544_; uint8_t v___x_3545_; 
v___x_3544_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten_flattenOne___closed__1));
v___x_3545_ = l_Lean_Expr_isConstOf(v___x_3539_, v___x_3544_);
lean_dec_ref(v___x_3539_);
if (v___x_3545_ == 0)
{
lean_dec_ref(v_arg_3538_);
lean_dec_ref(v_arg_3537_);
goto v___jp_3519_;
}
else
{
lean_object* v___x_3546_; lean_object* v___x_3547_; 
v___x_3546_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__4);
v___x_3547_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(v_e_3509_, v___x_3546_, v_arg_3538_, v_arg_3537_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
return v___x_3547_;
}
}
else
{
lean_object* v___x_3548_; lean_object* v___x_3549_; 
lean_dec_ref(v___x_3539_);
v___x_3548_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__5);
v___x_3549_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(v_e_3509_, v___x_3548_, v_arg_3538_, v_arg_3537_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
return v___x_3549_;
}
}
else
{
lean_object* v___x_3550_; 
lean_dec_ref(v___x_3539_);
lean_inc_ref(v_arg_3538_);
v___x_3550_ = l_Lean_Meta_getLevel(v_arg_3538_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
if (lean_obj_tag(v___x_3550_) == 0)
{
lean_object* v_a_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; 
v_a_3551_ = lean_ctor_get(v___x_3550_, 0);
lean_inc_n(v_a_3551_, 2);
lean_dec_ref_known(v___x_3550_, 1);
v___x_3552_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__7_spec__11_spec__16___closed__1));
v___x_3553_ = lean_box(0);
v___x_3554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3554_, 0, v_a_3551_);
lean_ctor_set(v___x_3554_, 1, v___x_3553_);
lean_inc_ref(v___x_3554_);
v___x_3555_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(v___x_3552_, v___x_3554_, v_a_3513_);
if (lean_obj_tag(v___x_3555_) == 0)
{
lean_object* v_a_3556_; lean_object* v___x_3557_; 
v_a_3556_ = lean_ctor_get(v___x_3555_, 0);
lean_inc(v_a_3556_);
lean_dec_ref_known(v___x_3555_, 1);
lean_inc_ref(v_arg_3538_);
v___x_3557_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(v_a_3556_, v_arg_3538_, v_a_3512_, v_a_3513_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
if (lean_obj_tag(v___x_3557_) == 0)
{
lean_object* v_a_3558_; lean_object* v___x_3559_; 
v_a_3558_ = lean_ctor_get(v___x_3557_, 0);
lean_inc(v_a_3558_);
lean_dec_ref_known(v___x_3557_, 1);
v___x_3559_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_3558_, v_a_3513_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
if (lean_obj_tag(v___x_3559_) == 0)
{
lean_object* v_a_3560_; 
v_a_3560_ = lean_ctor_get(v___x_3559_, 0);
lean_inc(v_a_3560_);
lean_dec_ref_known(v___x_3559_, 1);
if (lean_obj_tag(v_a_3560_) == 1)
{
lean_object* v_val_3561_; lean_object* v___x_3563_; uint8_t v_isShared_3564_; uint8_t v_isSharedCheck_3651_; 
v_val_3561_ = lean_ctor_get(v_a_3560_, 0);
v_isSharedCheck_3651_ = !lean_is_exclusive(v_a_3560_);
if (v_isSharedCheck_3651_ == 0)
{
v___x_3563_ = v_a_3560_;
v_isShared_3564_ = v_isSharedCheck_3651_;
goto v_resetjp_3562_;
}
else
{
lean_inc(v_val_3561_);
lean_dec(v_a_3560_);
v___x_3563_ = lean_box(0);
v_isShared_3564_ = v_isSharedCheck_3651_;
goto v_resetjp_3562_;
}
v_resetjp_3562_:
{
lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___y_3572_; 
v___x_3565_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__8));
lean_inc_ref(v___x_3554_);
v___x_3566_ = l_Lean_mkConst(v___x_3565_, v___x_3554_);
lean_inc_ref_n(v_arg_3537_, 2);
lean_inc(v_val_3561_);
lean_inc_ref_n(v_arg_3538_, 2);
v___x_3567_ = l_Lean_mkApp3(v___x_3566_, v_arg_3538_, v_val_3561_, v_arg_3537_);
v___x_3568_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__12));
v___x_3569_ = l_Lean_mkConst(v___x_3568_, v___x_3554_);
v___x_3570_ = l_Lean_mkApp3(v___x_3569_, v_arg_3538_, v_val_3561_, v_arg_3537_);
if (lean_obj_tag(v_arg_3537_) == 6)
{
lean_object* v_binderName_3648_; lean_object* v___x_3649_; 
v_binderName_3648_ = lean_ctor_get(v_arg_3537_, 0);
lean_inc(v_binderName_3648_);
v___x_3649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3649_, 0, v_binderName_3648_);
v___y_3572_ = v___x_3649_;
goto v___jp_3571_;
}
else
{
lean_object* v___x_3650_; 
v___x_3650_ = lean_box(0);
v___y_3572_ = v___x_3650_;
goto v___jp_3571_;
}
v___jp_3571_:
{
lean_object* v___x_3573_; 
lean_inc_ref(v___x_3567_);
lean_inc_ref(v_arg_3538_);
lean_inc(v_a_3551_);
v___x_3573_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_registerSkolemFn(v_a_3551_, v_arg_3538_, v___y_3572_, v___x_3567_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
if (lean_obj_tag(v___x_3573_) == 0)
{
lean_object* v_a_3574_; lean_object* v_fst_3575_; lean_object* v_snd_3576_; lean_object* v___x_3578_; uint8_t v_isShared_3579_; uint8_t v_isSharedCheck_3639_; 
v_a_3574_ = lean_ctor_get(v___x_3573_, 0);
lean_inc(v_a_3574_);
lean_dec_ref_known(v___x_3573_, 1);
v_fst_3575_ = lean_ctor_get(v_a_3574_, 0);
v_snd_3576_ = lean_ctor_get(v_a_3574_, 1);
v_isSharedCheck_3639_ = !lean_is_exclusive(v_a_3574_);
if (v_isSharedCheck_3639_ == 0)
{
v___x_3578_ = v_a_3574_;
v_isShared_3579_ = v_isSharedCheck_3639_;
goto v_resetjp_3577_;
}
else
{
lean_inc(v_snd_3576_);
lean_inc(v_fst_3575_);
lean_dec(v_a_3574_);
v___x_3578_ = lean_box(0);
v_isShared_3579_ = v_isSharedCheck_3639_;
goto v_resetjp_3577_;
}
v_resetjp_3577_:
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3587_; 
v___x_3580_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__1);
lean_inc_ref(v___x_3567_);
lean_inc_ref_n(v_arg_3537_, 2);
v___x_3581_ = l_Lean_Expr_app___override(v_arg_3537_, v___x_3567_);
lean_inc(v_fst_3575_);
v___x_3582_ = l_Lean_Expr_app___override(v_arg_3537_, v_fst_3575_);
v___x_3583_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__1));
v___x_3584_ = lean_unsigned_to_nat(1u);
v___x_3585_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___lam__0___closed__3);
if (v_isShared_3579_ == 0)
{
lean_ctor_set_tag(v___x_3578_, 1);
lean_ctor_set(v___x_3578_, 1, v___x_3585_);
lean_ctor_set(v___x_3578_, 0, v_a_3551_);
v___x_3587_ = v___x_3578_;
goto v_reusejp_3586_;
}
else
{
lean_object* v_reuseFailAlloc_3638_; 
v_reuseFailAlloc_3638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3638_, 0, v_a_3551_);
lean_ctor_set(v_reuseFailAlloc_3638_, 1, v___x_3585_);
v___x_3587_ = v_reuseFailAlloc_3638_;
goto v_reusejp_3586_;
}
v_reusejp_3586_:
{
lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; 
v___x_3588_ = l_Lean_mkConst(v___x_3583_, v___x_3587_);
lean_inc_ref(v_arg_3537_);
lean_inc(v_fst_3575_);
v___x_3589_ = l_Lean_mkApp6(v___x_3588_, v_arg_3538_, v___x_3580_, v___x_3567_, v_fst_3575_, v_arg_3537_, v_snd_3576_);
v___x_3590_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__15);
lean_inc_ref(v___x_3582_);
lean_inc_ref(v_e_3509_);
v___x_3591_ = l_Lean_mkApp6(v___x_3590_, v___x_3580_, v_e_3509_, v___x_3581_, v___x_3582_, v___x_3570_, v___x_3589_);
v___x_3592_ = lean_mk_empty_array_with_capacity(v___x_3584_);
v___x_3593_ = lean_array_push(v___x_3592_, v_fst_3575_);
v___x_3594_ = l_Lean_Expr_beta(v_arg_3537_, v___x_3593_);
v___x_3595_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v___x_3594_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
if (lean_obj_tag(v___x_3595_) == 0)
{
lean_object* v_a_3596_; lean_object* v___x_3598_; uint8_t v_isShared_3599_; uint8_t v_isSharedCheck_3637_; 
v_a_3596_ = lean_ctor_get(v___x_3595_, 0);
v_isSharedCheck_3637_ = !lean_is_exclusive(v___x_3595_);
if (v_isSharedCheck_3637_ == 0)
{
v___x_3598_ = v___x_3595_;
v_isShared_3599_ = v_isSharedCheck_3637_;
goto v_resetjp_3597_;
}
else
{
lean_inc(v_a_3596_);
lean_dec(v___x_3595_);
v___x_3598_ = lean_box(0);
v_isShared_3599_ = v_isSharedCheck_3637_;
goto v_resetjp_3597_;
}
v_resetjp_3597_:
{
lean_object* v_snd_3600_; 
v_snd_3600_ = lean_ctor_get(v_a_3596_, 1);
lean_inc(v_snd_3600_);
if (lean_obj_tag(v_snd_3600_) == 1)
{
lean_object* v_fst_3601_; lean_object* v___x_3603_; uint8_t v_isShared_3604_; uint8_t v_isSharedCheck_3620_; 
lean_del_object(v___x_3563_);
v_fst_3601_ = lean_ctor_get(v_a_3596_, 0);
v_isSharedCheck_3620_ = !lean_is_exclusive(v_a_3596_);
if (v_isSharedCheck_3620_ == 0)
{
lean_object* v_unused_3621_; 
v_unused_3621_ = lean_ctor_get(v_a_3596_, 1);
lean_dec(v_unused_3621_);
v___x_3603_ = v_a_3596_;
v_isShared_3604_ = v_isSharedCheck_3620_;
goto v_resetjp_3602_;
}
else
{
lean_inc(v_fst_3601_);
lean_dec(v_a_3596_);
v___x_3603_ = lean_box(0);
v_isShared_3604_ = v_isSharedCheck_3620_;
goto v_resetjp_3602_;
}
v_resetjp_3602_:
{
lean_object* v_val_3605_; lean_object* v___x_3607_; uint8_t v_isShared_3608_; uint8_t v_isSharedCheck_3619_; 
v_val_3605_ = lean_ctor_get(v_snd_3600_, 0);
v_isSharedCheck_3619_ = !lean_is_exclusive(v_snd_3600_);
if (v_isSharedCheck_3619_ == 0)
{
v___x_3607_ = v_snd_3600_;
v_isShared_3608_ = v_isSharedCheck_3619_;
goto v_resetjp_3606_;
}
else
{
lean_inc(v_val_3605_);
lean_dec(v_snd_3600_);
v___x_3607_ = lean_box(0);
v_isShared_3608_ = v_isSharedCheck_3619_;
goto v_resetjp_3606_;
}
v_resetjp_3606_:
{
lean_object* v___x_3609_; lean_object* v___x_3611_; 
lean_inc(v_fst_3601_);
v___x_3609_ = l_Lean_mkApp6(v___x_3590_, v___x_3580_, v_e_3509_, v___x_3582_, v_fst_3601_, v___x_3591_, v_val_3605_);
if (v_isShared_3608_ == 0)
{
lean_ctor_set(v___x_3607_, 0, v___x_3609_);
v___x_3611_ = v___x_3607_;
goto v_reusejp_3610_;
}
else
{
lean_object* v_reuseFailAlloc_3618_; 
v_reuseFailAlloc_3618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3618_, 0, v___x_3609_);
v___x_3611_ = v_reuseFailAlloc_3618_;
goto v_reusejp_3610_;
}
v_reusejp_3610_:
{
lean_object* v___x_3613_; 
if (v_isShared_3604_ == 0)
{
lean_ctor_set(v___x_3603_, 1, v___x_3611_);
v___x_3613_ = v___x_3603_;
goto v_reusejp_3612_;
}
else
{
lean_object* v_reuseFailAlloc_3617_; 
v_reuseFailAlloc_3617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3617_, 0, v_fst_3601_);
lean_ctor_set(v_reuseFailAlloc_3617_, 1, v___x_3611_);
v___x_3613_ = v_reuseFailAlloc_3617_;
goto v_reusejp_3612_;
}
v_reusejp_3612_:
{
lean_object* v___x_3615_; 
if (v_isShared_3599_ == 0)
{
lean_ctor_set(v___x_3598_, 0, v___x_3613_);
v___x_3615_ = v___x_3598_;
goto v_reusejp_3614_;
}
else
{
lean_object* v_reuseFailAlloc_3616_; 
v_reuseFailAlloc_3616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3616_, 0, v___x_3613_);
v___x_3615_ = v_reuseFailAlloc_3616_;
goto v_reusejp_3614_;
}
v_reusejp_3614_:
{
return v___x_3615_;
}
}
}
}
}
}
else
{
lean_object* v_fst_3622_; lean_object* v___x_3624_; uint8_t v_isShared_3625_; uint8_t v_isSharedCheck_3635_; 
lean_dec(v_snd_3600_);
lean_dec_ref(v___x_3582_);
lean_dec_ref(v_e_3509_);
v_fst_3622_ = lean_ctor_get(v_a_3596_, 0);
v_isSharedCheck_3635_ = !lean_is_exclusive(v_a_3596_);
if (v_isSharedCheck_3635_ == 0)
{
lean_object* v_unused_3636_; 
v_unused_3636_ = lean_ctor_get(v_a_3596_, 1);
lean_dec(v_unused_3636_);
v___x_3624_ = v_a_3596_;
v_isShared_3625_ = v_isSharedCheck_3635_;
goto v_resetjp_3623_;
}
else
{
lean_inc(v_fst_3622_);
lean_dec(v_a_3596_);
v___x_3624_ = lean_box(0);
v_isShared_3625_ = v_isSharedCheck_3635_;
goto v_resetjp_3623_;
}
v_resetjp_3623_:
{
lean_object* v___x_3627_; 
if (v_isShared_3564_ == 0)
{
lean_ctor_set(v___x_3563_, 0, v___x_3591_);
v___x_3627_ = v___x_3563_;
goto v_reusejp_3626_;
}
else
{
lean_object* v_reuseFailAlloc_3634_; 
v_reuseFailAlloc_3634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3634_, 0, v___x_3591_);
v___x_3627_ = v_reuseFailAlloc_3634_;
goto v_reusejp_3626_;
}
v_reusejp_3626_:
{
lean_object* v___x_3629_; 
if (v_isShared_3625_ == 0)
{
lean_ctor_set(v___x_3624_, 1, v___x_3627_);
v___x_3629_ = v___x_3624_;
goto v_reusejp_3628_;
}
else
{
lean_object* v_reuseFailAlloc_3633_; 
v_reuseFailAlloc_3633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3633_, 0, v_fst_3622_);
lean_ctor_set(v_reuseFailAlloc_3633_, 1, v___x_3627_);
v___x_3629_ = v_reuseFailAlloc_3633_;
goto v_reusejp_3628_;
}
v_reusejp_3628_:
{
lean_object* v___x_3631_; 
if (v_isShared_3599_ == 0)
{
lean_ctor_set(v___x_3598_, 0, v___x_3629_);
v___x_3631_ = v___x_3598_;
goto v_reusejp_3630_;
}
else
{
lean_object* v_reuseFailAlloc_3632_; 
v_reuseFailAlloc_3632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3632_, 0, v___x_3629_);
v___x_3631_ = v_reuseFailAlloc_3632_;
goto v_reusejp_3630_;
}
v_reusejp_3630_:
{
return v___x_3631_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_3591_);
lean_dec_ref(v___x_3582_);
lean_del_object(v___x_3563_);
lean_dec_ref(v_e_3509_);
return v___x_3595_;
}
}
}
}
else
{
lean_object* v_a_3640_; lean_object* v___x_3642_; uint8_t v_isShared_3643_; uint8_t v_isSharedCheck_3647_; 
lean_dec_ref(v___x_3570_);
lean_dec_ref(v___x_3567_);
lean_del_object(v___x_3563_);
lean_dec(v_a_3551_);
lean_dec_ref(v_arg_3538_);
lean_dec_ref(v_arg_3537_);
lean_dec_ref(v_e_3509_);
v_a_3640_ = lean_ctor_get(v___x_3573_, 0);
v_isSharedCheck_3647_ = !lean_is_exclusive(v___x_3573_);
if (v_isSharedCheck_3647_ == 0)
{
v___x_3642_ = v___x_3573_;
v_isShared_3643_ = v_isSharedCheck_3647_;
goto v_resetjp_3641_;
}
else
{
lean_inc(v_a_3640_);
lean_dec(v___x_3573_);
v___x_3642_ = lean_box(0);
v_isShared_3643_ = v_isSharedCheck_3647_;
goto v_resetjp_3641_;
}
v_resetjp_3641_:
{
lean_object* v___x_3645_; 
if (v_isShared_3643_ == 0)
{
v___x_3645_ = v___x_3642_;
goto v_reusejp_3644_;
}
else
{
lean_object* v_reuseFailAlloc_3646_; 
v_reuseFailAlloc_3646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3646_, 0, v_a_3640_);
v___x_3645_ = v_reuseFailAlloc_3646_;
goto v_reusejp_3644_;
}
v_reusejp_3644_:
{
return v___x_3645_;
}
}
}
}
}
}
else
{
lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; 
lean_dec(v_a_3560_);
lean_dec_ref_known(v___x_3554_, 2);
lean_dec(v_a_3551_);
lean_dec_ref(v_arg_3537_);
v___x_3652_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__17);
v___x_3653_ = l_Lean_MessageData_ofExpr(v_e_3509_);
v___x_3654_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3654_, 0, v___x_3652_);
lean_ctor_set(v___x_3654_, 1, v___x_3653_);
v___x_3655_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__19);
v___x_3656_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3656_, 0, v___x_3654_);
lean_ctor_set(v___x_3656_, 1, v___x_3655_);
v___x_3657_ = l_Lean_MessageData_ofExpr(v_arg_3538_);
v___x_3658_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3658_, 0, v___x_3656_);
lean_ctor_set(v___x_3658_, 1, v___x_3657_);
v___x_3659_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__21);
v___x_3660_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3660_, 0, v___x_3658_);
lean_ctor_set(v___x_3660_, 1, v___x_3659_);
v___x_3661_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(v___x_3660_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
return v___x_3661_;
}
}
else
{
lean_object* v_a_3662_; lean_object* v___x_3664_; uint8_t v_isShared_3665_; uint8_t v_isSharedCheck_3669_; 
lean_dec_ref_known(v___x_3554_, 2);
lean_dec(v_a_3551_);
lean_dec_ref(v_arg_3538_);
lean_dec_ref(v_arg_3537_);
lean_dec_ref(v_e_3509_);
v_a_3662_ = lean_ctor_get(v___x_3559_, 0);
v_isSharedCheck_3669_ = !lean_is_exclusive(v___x_3559_);
if (v_isSharedCheck_3669_ == 0)
{
v___x_3664_ = v___x_3559_;
v_isShared_3665_ = v_isSharedCheck_3669_;
goto v_resetjp_3663_;
}
else
{
lean_inc(v_a_3662_);
lean_dec(v___x_3559_);
v___x_3664_ = lean_box(0);
v_isShared_3665_ = v_isSharedCheck_3669_;
goto v_resetjp_3663_;
}
v_resetjp_3663_:
{
lean_object* v___x_3667_; 
if (v_isShared_3665_ == 0)
{
v___x_3667_ = v___x_3664_;
goto v_reusejp_3666_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v_a_3662_);
v___x_3667_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3666_;
}
v_reusejp_3666_:
{
return v___x_3667_;
}
}
}
}
else
{
lean_object* v_a_3670_; lean_object* v___x_3672_; uint8_t v_isShared_3673_; uint8_t v_isSharedCheck_3677_; 
lean_dec_ref_known(v___x_3554_, 2);
lean_dec(v_a_3551_);
lean_dec_ref(v_arg_3538_);
lean_dec_ref(v_arg_3537_);
lean_dec_ref(v_e_3509_);
v_a_3670_ = lean_ctor_get(v___x_3557_, 0);
v_isSharedCheck_3677_ = !lean_is_exclusive(v___x_3557_);
if (v_isSharedCheck_3677_ == 0)
{
v___x_3672_ = v___x_3557_;
v_isShared_3673_ = v_isSharedCheck_3677_;
goto v_resetjp_3671_;
}
else
{
lean_inc(v_a_3670_);
lean_dec(v___x_3557_);
v___x_3672_ = lean_box(0);
v_isShared_3673_ = v_isSharedCheck_3677_;
goto v_resetjp_3671_;
}
v_resetjp_3671_:
{
lean_object* v___x_3675_; 
if (v_isShared_3673_ == 0)
{
v___x_3675_ = v___x_3672_;
goto v_reusejp_3674_;
}
else
{
lean_object* v_reuseFailAlloc_3676_; 
v_reuseFailAlloc_3676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3676_, 0, v_a_3670_);
v___x_3675_ = v_reuseFailAlloc_3676_;
goto v_reusejp_3674_;
}
v_reusejp_3674_:
{
return v___x_3675_;
}
}
}
}
else
{
lean_object* v_a_3678_; lean_object* v___x_3680_; uint8_t v_isShared_3681_; uint8_t v_isSharedCheck_3685_; 
lean_dec_ref_known(v___x_3554_, 2);
lean_dec(v_a_3551_);
lean_dec_ref(v_arg_3538_);
lean_dec_ref(v_arg_3537_);
lean_dec_ref(v_e_3509_);
v_a_3678_ = lean_ctor_get(v___x_3555_, 0);
v_isSharedCheck_3685_ = !lean_is_exclusive(v___x_3555_);
if (v_isSharedCheck_3685_ == 0)
{
v___x_3680_ = v___x_3555_;
v_isShared_3681_ = v_isSharedCheck_3685_;
goto v_resetjp_3679_;
}
else
{
lean_inc(v_a_3678_);
lean_dec(v___x_3555_);
v___x_3680_ = lean_box(0);
v_isShared_3681_ = v_isSharedCheck_3685_;
goto v_resetjp_3679_;
}
v_resetjp_3679_:
{
lean_object* v___x_3683_; 
if (v_isShared_3681_ == 0)
{
v___x_3683_ = v___x_3680_;
goto v_reusejp_3682_;
}
else
{
lean_object* v_reuseFailAlloc_3684_; 
v_reuseFailAlloc_3684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3684_, 0, v_a_3678_);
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
else
{
lean_object* v_a_3686_; lean_object* v___x_3688_; uint8_t v_isShared_3689_; uint8_t v_isSharedCheck_3693_; 
lean_dec_ref(v_arg_3538_);
lean_dec_ref(v_arg_3537_);
lean_dec_ref(v_e_3509_);
v_a_3686_ = lean_ctor_get(v___x_3550_, 0);
v_isSharedCheck_3693_ = !lean_is_exclusive(v___x_3550_);
if (v_isSharedCheck_3693_ == 0)
{
v___x_3688_ = v___x_3550_;
v_isShared_3689_ = v_isSharedCheck_3693_;
goto v_resetjp_3687_;
}
else
{
lean_inc(v_a_3686_);
lean_dec(v___x_3550_);
v___x_3688_ = lean_box(0);
v_isShared_3689_ = v_isSharedCheck_3693_;
goto v_resetjp_3687_;
}
v_resetjp_3687_:
{
lean_object* v___x_3691_; 
if (v_isShared_3689_ == 0)
{
v___x_3691_ = v___x_3688_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3692_; 
v_reuseFailAlloc_3692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3692_, 0, v_a_3686_);
v___x_3691_ = v_reuseFailAlloc_3692_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
return v___x_3691_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3694_; lean_object* v___x_3696_; uint8_t v_isShared_3697_; uint8_t v_isSharedCheck_3701_; 
lean_dec_ref(v_e_3509_);
v_a_3694_ = lean_ctor_get(v___x_3531_, 0);
v_isSharedCheck_3701_ = !lean_is_exclusive(v___x_3531_);
if (v_isSharedCheck_3701_ == 0)
{
v___x_3696_ = v___x_3531_;
v_isShared_3697_ = v_isSharedCheck_3701_;
goto v_resetjp_3695_;
}
else
{
lean_inc(v_a_3694_);
lean_dec(v___x_3531_);
v___x_3696_ = lean_box(0);
v_isShared_3697_ = v_isSharedCheck_3701_;
goto v_resetjp_3695_;
}
v_resetjp_3695_:
{
lean_object* v___x_3699_; 
if (v_isShared_3697_ == 0)
{
v___x_3699_ = v___x_3696_;
goto v_reusejp_3698_;
}
else
{
lean_object* v_reuseFailAlloc_3700_; 
v_reuseFailAlloc_3700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3700_, 0, v_a_3694_);
v___x_3699_ = v_reuseFailAlloc_3700_;
goto v_reusejp_3698_;
}
v_reusejp_3698_:
{
return v___x_3699_;
}
}
}
}
v___jp_3519_:
{
lean_object* v___x_3520_; lean_object* v___x_3521_; lean_object* v___x_3522_; 
v___x_3520_ = lean_box(0);
v___x_3521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3521_, 0, v_e_3509_);
lean_ctor_set(v___x_3521_, 1, v___x_3520_);
v___x_3522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3522_, 0, v___x_3521_);
return v___x_3522_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(lean_object* v_e_3702_, lean_object* v_op_3703_, lean_object* v_lhs_3704_, lean_object* v_rhs_3705_, lean_object* v_a_3706_, lean_object* v_a_3707_, lean_object* v_a_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_){
_start:
{
lean_object* v___x_3715_; 
lean_inc_ref(v_lhs_3704_);
v___x_3715_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_lhs_3704_, v_a_3706_, v_a_3707_, v_a_3708_, v_a_3709_, v_a_3710_, v_a_3711_, v_a_3712_, v_a_3713_);
if (lean_obj_tag(v___x_3715_) == 0)
{
lean_object* v_a_3716_; lean_object* v___x_3718_; uint8_t v_isShared_3719_; uint8_t v_isSharedCheck_3753_; 
v_a_3716_ = lean_ctor_get(v___x_3715_, 0);
v_isSharedCheck_3753_ = !lean_is_exclusive(v___x_3715_);
if (v_isSharedCheck_3753_ == 0)
{
v___x_3718_ = v___x_3715_;
v_isShared_3719_ = v_isSharedCheck_3753_;
goto v_resetjp_3717_;
}
else
{
lean_inc(v_a_3716_);
lean_dec(v___x_3715_);
v___x_3718_ = lean_box(0);
v_isShared_3719_ = v_isSharedCheck_3753_;
goto v_resetjp_3717_;
}
v_resetjp_3717_:
{
lean_object* v_fst_3720_; lean_object* v_snd_3721_; lean_object* v___x_3723_; uint8_t v_isShared_3724_; uint8_t v_isSharedCheck_3752_; 
v_fst_3720_ = lean_ctor_get(v_a_3716_, 0);
v_snd_3721_ = lean_ctor_get(v_a_3716_, 1);
v_isSharedCheck_3752_ = !lean_is_exclusive(v_a_3716_);
if (v_isSharedCheck_3752_ == 0)
{
v___x_3723_ = v_a_3716_;
v_isShared_3724_ = v_isSharedCheck_3752_;
goto v_resetjp_3722_;
}
else
{
lean_inc(v_snd_3721_);
lean_inc(v_fst_3720_);
lean_dec(v_a_3716_);
v___x_3723_ = lean_box(0);
v_isShared_3724_ = v_isSharedCheck_3752_;
goto v_resetjp_3722_;
}
v_resetjp_3722_:
{
lean_object* v___x_3725_; 
lean_inc_ref(v_rhs_3705_);
v___x_3725_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_rhs_3705_, v_a_3706_, v_a_3707_, v_a_3708_, v_a_3709_, v_a_3710_, v_a_3711_, v_a_3712_, v_a_3713_);
if (lean_obj_tag(v___x_3725_) == 0)
{
lean_object* v_a_3726_; lean_object* v___x_3728_; uint8_t v_isShared_3729_; uint8_t v_isSharedCheck_3751_; 
v_a_3726_ = lean_ctor_get(v___x_3725_, 0);
v_isSharedCheck_3751_ = !lean_is_exclusive(v___x_3725_);
if (v_isSharedCheck_3751_ == 0)
{
v___x_3728_ = v___x_3725_;
v_isShared_3729_ = v_isSharedCheck_3751_;
goto v_resetjp_3727_;
}
else
{
lean_inc(v_a_3726_);
lean_dec(v___x_3725_);
v___x_3728_ = lean_box(0);
v_isShared_3729_ = v_isSharedCheck_3751_;
goto v_resetjp_3727_;
}
v_resetjp_3727_:
{
lean_object* v_fst_3730_; lean_object* v_snd_3731_; lean_object* v___x_3733_; uint8_t v_isShared_3734_; uint8_t v_isSharedCheck_3750_; 
v_fst_3730_ = lean_ctor_get(v_a_3726_, 0);
v_snd_3731_ = lean_ctor_get(v_a_3726_, 1);
v_isSharedCheck_3750_ = !lean_is_exclusive(v_a_3726_);
if (v_isSharedCheck_3750_ == 0)
{
v___x_3733_ = v_a_3726_;
v_isShared_3734_ = v_isSharedCheck_3750_;
goto v_resetjp_3732_;
}
else
{
lean_inc(v_snd_3731_);
lean_inc(v_fst_3730_);
lean_dec(v_a_3726_);
v___x_3733_ = lean_box(0);
v_isShared_3734_ = v_isSharedCheck_3750_;
goto v_resetjp_3732_;
}
v_resetjp_3732_:
{
if (lean_obj_tag(v_snd_3721_) == 0)
{
if (lean_obj_tag(v_snd_3731_) == 0)
{
lean_object* v___x_3745_; 
lean_del_object(v___x_3733_);
lean_dec(v_fst_3730_);
lean_del_object(v___x_3728_);
lean_dec(v_fst_3720_);
lean_dec_ref(v_rhs_3705_);
lean_dec_ref(v_lhs_3704_);
lean_dec_ref(v_op_3703_);
if (v_isShared_3724_ == 0)
{
lean_ctor_set(v___x_3723_, 1, v_snd_3731_);
lean_ctor_set(v___x_3723_, 0, v_e_3702_);
v___x_3745_ = v___x_3723_;
goto v_reusejp_3744_;
}
else
{
lean_object* v_reuseFailAlloc_3749_; 
v_reuseFailAlloc_3749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3749_, 0, v_e_3702_);
lean_ctor_set(v_reuseFailAlloc_3749_, 1, v_snd_3731_);
v___x_3745_ = v_reuseFailAlloc_3749_;
goto v_reusejp_3744_;
}
v_reusejp_3744_:
{
lean_object* v___x_3747_; 
if (v_isShared_3719_ == 0)
{
lean_ctor_set(v___x_3718_, 0, v___x_3745_);
v___x_3747_ = v___x_3718_;
goto v_reusejp_3746_;
}
else
{
lean_object* v_reuseFailAlloc_3748_; 
v_reuseFailAlloc_3748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3748_, 0, v___x_3745_);
v___x_3747_ = v_reuseFailAlloc_3748_;
goto v_reusejp_3746_;
}
v_reusejp_3746_:
{
return v___x_3747_;
}
}
}
else
{
lean_del_object(v___x_3723_);
lean_del_object(v___x_3718_);
lean_dec_ref(v_e_3702_);
goto v___jp_3735_;
}
}
else
{
lean_del_object(v___x_3723_);
lean_del_object(v___x_3718_);
lean_dec_ref(v_e_3702_);
goto v___jp_3735_;
}
v___jp_3735_:
{
lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3739_; 
lean_inc(v_fst_3730_);
lean_inc(v_fst_3720_);
lean_inc_ref(v_op_3703_);
v___x_3736_ = l_Lean_mkAppB(v_op_3703_, v_fst_3720_, v_fst_3730_);
v___x_3737_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082(v_op_3703_, v_lhs_3704_, v_fst_3720_, v_rhs_3705_, v_fst_3730_, v_snd_3721_, v_snd_3731_);
if (v_isShared_3734_ == 0)
{
lean_ctor_set(v___x_3733_, 1, v___x_3737_);
lean_ctor_set(v___x_3733_, 0, v___x_3736_);
v___x_3739_ = v___x_3733_;
goto v_reusejp_3738_;
}
else
{
lean_object* v_reuseFailAlloc_3743_; 
v_reuseFailAlloc_3743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3743_, 0, v___x_3736_);
lean_ctor_set(v_reuseFailAlloc_3743_, 1, v___x_3737_);
v___x_3739_ = v_reuseFailAlloc_3743_;
goto v_reusejp_3738_;
}
v_reusejp_3738_:
{
lean_object* v___x_3741_; 
if (v_isShared_3729_ == 0)
{
lean_ctor_set(v___x_3728_, 0, v___x_3739_);
v___x_3741_ = v___x_3728_;
goto v_reusejp_3740_;
}
else
{
lean_object* v_reuseFailAlloc_3742_; 
v_reuseFailAlloc_3742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3742_, 0, v___x_3739_);
v___x_3741_ = v_reuseFailAlloc_3742_;
goto v_reusejp_3740_;
}
v_reusejp_3740_:
{
return v___x_3741_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_3723_);
lean_dec(v_snd_3721_);
lean_dec(v_fst_3720_);
lean_del_object(v___x_3718_);
lean_dec_ref(v_rhs_3705_);
lean_dec_ref(v_lhs_3704_);
lean_dec_ref(v_op_3703_);
lean_dec_ref(v_e_3702_);
return v___x_3725_;
}
}
}
}
else
{
lean_dec_ref(v_rhs_3705_);
lean_dec_ref(v_lhs_3704_);
lean_dec_ref(v_op_3703_);
lean_dec_ref(v_e_3702_);
return v___x_3715_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary___boxed(lean_object* v_e_3754_, lean_object* v_op_3755_, lean_object* v_lhs_3756_, lean_object* v_rhs_3757_, lean_object* v_a_3758_, lean_object* v_a_3759_, lean_object* v_a_3760_, lean_object* v_a_3761_, lean_object* v_a_3762_, lean_object* v_a_3763_, lean_object* v_a_3764_, lean_object* v_a_3765_, lean_object* v_a_3766_){
_start:
{
lean_object* v_res_3767_; 
v_res_3767_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_goBinary(v_e_3754_, v_op_3755_, v_lhs_3756_, v_rhs_3757_, v_a_3758_, v_a_3759_, v_a_3760_, v_a_3761_, v_a_3762_, v_a_3763_, v_a_3764_, v_a_3765_);
lean_dec(v_a_3765_);
lean_dec_ref(v_a_3764_);
lean_dec(v_a_3763_);
lean_dec_ref(v_a_3762_);
lean_dec(v_a_3761_);
lean_dec_ref(v_a_3760_);
lean_dec(v_a_3759_);
lean_dec_ref(v_a_3758_);
return v_res_3767_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___boxed(lean_object* v_e_3768_, lean_object* v_a_3769_, lean_object* v_a_3770_, lean_object* v_a_3771_, lean_object* v_a_3772_, lean_object* v_a_3773_, lean_object* v_a_3774_, lean_object* v_a_3775_, lean_object* v_a_3776_, lean_object* v_a_3777_){
_start:
{
lean_object* v_res_3778_; 
v_res_3778_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_e_3768_, v_a_3769_, v_a_3770_, v_a_3771_, v_a_3772_, v_a_3773_, v_a_3774_, v_a_3775_, v_a_3776_);
lean_dec(v_a_3776_);
lean_dec_ref(v_a_3775_);
lean_dec(v_a_3774_);
lean_dec_ref(v_a_3773_);
lean_dec(v_a_3772_);
lean_dec_ref(v_a_3771_);
lean_dec(v_a_3770_);
lean_dec_ref(v_a_3769_);
return v_res_3778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4(lean_object* v_00_u03b1_3779_, lean_object* v_name_3780_, uint8_t v_bi_3781_, lean_object* v_type_3782_, lean_object* v_k_3783_, uint8_t v_kind_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_, lean_object* v___y_3790_, lean_object* v___y_3791_, lean_object* v___y_3792_){
_start:
{
lean_object* v___x_3794_; 
v___x_3794_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___redArg(v_name_3780_, v_bi_3781_, v_type_3782_, v_k_3783_, v_kind_3784_, v___y_3785_, v___y_3786_, v___y_3787_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_, v___y_3792_);
return v___x_3794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4___boxed(lean_object* v_00_u03b1_3795_, lean_object* v_name_3796_, lean_object* v_bi_3797_, lean_object* v_type_3798_, lean_object* v_k_3799_, lean_object* v_kind_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_, lean_object* v___y_3808_, lean_object* v___y_3809_){
_start:
{
uint8_t v_bi_boxed_3810_; uint8_t v_kind_boxed_3811_; lean_object* v_res_3812_; 
v_bi_boxed_3810_ = lean_unbox(v_bi_3797_);
v_kind_boxed_3811_ = lean_unbox(v_kind_3800_);
v_res_3812_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__4(v_00_u03b1_3795_, v_name_3796_, v_bi_boxed_3810_, v_type_3798_, v_k_3799_, v_kind_boxed_3811_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_, v___y_3807_, v___y_3808_);
lean_dec(v___y_3808_);
lean_dec_ref(v___y_3807_);
lean_dec(v___y_3806_);
lean_dec_ref(v___y_3805_);
lean_dec(v___y_3804_);
lean_dec_ref(v___y_3803_);
lean_dec(v___y_3802_);
lean_dec_ref(v___y_3801_);
return v_res_3812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5(lean_object* v_declName_3813_, lean_object* v_us_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_){
_start:
{
lean_object* v___x_3824_; 
v___x_3824_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___redArg(v_declName_3813_, v_us_3814_, v___y_3818_);
return v___x_3824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5___boxed(lean_object* v_declName_3825_, lean_object* v_us_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_){
_start:
{
lean_object* v_res_3836_; 
v_res_3836_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__5(v_declName_3825_, v_us_3826_, v___y_3827_, v___y_3828_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_, v___y_3833_, v___y_3834_);
lean_dec(v___y_3834_);
lean_dec_ref(v___y_3833_);
lean_dec(v___y_3832_);
lean_dec_ref(v___y_3831_);
lean_dec(v___y_3830_);
lean_dec_ref(v___y_3829_);
lean_dec(v___y_3828_);
lean_dec_ref(v___y_3827_);
return v_res_3836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6(lean_object* v_f_3837_, lean_object* v_a_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_, lean_object* v___y_3841_, lean_object* v___y_3842_, lean_object* v___y_3843_, lean_object* v___y_3844_, lean_object* v___y_3845_, lean_object* v___y_3846_){
_start:
{
lean_object* v___x_3848_; 
v___x_3848_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___redArg(v_f_3837_, v_a_3838_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_, v___y_3846_);
return v___x_3848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6___boxed(lean_object* v_f_3849_, lean_object* v_a_3850_, lean_object* v___y_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_, lean_object* v___y_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_){
_start:
{
lean_object* v_res_3860_; 
v_res_3860_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__6(v_f_3849_, v_a_3850_, v___y_3851_, v___y_3852_, v___y_3853_, v___y_3854_, v___y_3855_, v___y_3856_, v___y_3857_, v___y_3858_);
lean_dec(v___y_3858_);
lean_dec_ref(v___y_3857_);
lean_dec(v___y_3856_);
lean_dec_ref(v___y_3855_);
lean_dec(v___y_3854_);
lean_dec_ref(v___y_3853_);
lean_dec(v___y_3852_);
lean_dec_ref(v___y_3851_);
return v_res_3860_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1(lean_object* v_00_u03b2_3861_, lean_object* v_k_3862_, lean_object* v_v_3863_, lean_object* v_t_3864_, lean_object* v_hl_3865_){
_start:
{
lean_object* v___x_3866_; 
v___x_3866_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__1___redArg(v_k_3862_, v_v_3863_, v_t_3864_);
return v___x_3866_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3(lean_object* v_as_3867_, size_t v_sz_3868_, size_t v_i_3869_, lean_object* v_b_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_, lean_object* v___y_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_){
_start:
{
lean_object* v___x_3880_; 
v___x_3880_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___redArg(v_as_3867_, v_sz_3868_, v_i_3869_, v_b_3870_);
return v___x_3880_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3___boxed(lean_object* v_as_3881_, lean_object* v_sz_3882_, lean_object* v_i_3883_, lean_object* v_b_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_, lean_object* v___y_3888_, lean_object* v___y_3889_, lean_object* v___y_3890_, lean_object* v___y_3891_, lean_object* v___y_3892_, lean_object* v___y_3893_){
_start:
{
size_t v_sz_boxed_3894_; size_t v_i_boxed_3895_; lean_object* v_res_3896_; 
v_sz_boxed_3894_ = lean_unbox_usize(v_sz_3882_);
lean_dec(v_sz_3882_);
v_i_boxed_3895_ = lean_unbox_usize(v_i_3883_);
lean_dec(v_i_3883_);
v_res_3896_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__3(v_as_3881_, v_sz_boxed_3894_, v_i_boxed_3895_, v_b_3884_, v___y_3885_, v___y_3886_, v___y_3887_, v___y_3888_, v___y_3889_, v___y_3890_, v___y_3891_, v___y_3892_);
lean_dec(v___y_3892_);
lean_dec_ref(v___y_3891_);
lean_dec(v___y_3890_);
lean_dec_ref(v___y_3889_);
lean_dec(v___y_3888_);
lean_dec_ref(v___y_3887_);
lean_dec(v___y_3886_);
lean_dec_ref(v___y_3885_);
lean_dec_ref(v_as_3881_);
return v_res_3896_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7(lean_object* v_00_u03b1_3897_, lean_object* v_msg_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_, lean_object* v___y_3906_){
_start:
{
lean_object* v___x_3908_; 
v___x_3908_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___redArg(v_msg_3898_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_);
return v___x_3908_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7___boxed(lean_object* v_00_u03b1_3909_, lean_object* v_msg_3910_, lean_object* v___y_3911_, lean_object* v___y_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_, lean_object* v___y_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_){
_start:
{
lean_object* v_res_3920_; 
v_res_3920_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go_spec__7(v_00_u03b1_3909_, v_msg_3910_, v___y_3911_, v___y_3912_, v___y_3913_, v___y_3914_, v___y_3915_, v___y_3916_, v___y_3917_, v___y_3918_);
lean_dec(v___y_3918_);
lean_dec_ref(v___y_3917_);
lean_dec(v___y_3916_);
lean_dec_ref(v___y_3915_);
lean_dec(v___y_3914_);
lean_dec_ref(v___y_3913_);
lean_dec(v___y_3912_);
lean_dec_ref(v___y_3911_);
return v_res_3920_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns(lean_object* v_e_3928_, lean_object* v_a_3929_, lean_object* v_a_3930_, lean_object* v_a_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_, lean_object* v_a_3934_){
_start:
{
lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___x_3939_; 
v___x_3936_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__0));
v___x_3937_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___closed__2));
v___x_3938_ = lean_st_mk_ref(v___x_3937_);
v___x_3939_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go(v_e_3928_, v___x_3936_, v___x_3938_, v_a_3929_, v_a_3930_, v_a_3931_, v_a_3932_, v_a_3933_, v_a_3934_);
if (lean_obj_tag(v___x_3939_) == 0)
{
lean_object* v_a_3940_; lean_object* v___x_3942_; uint8_t v_isShared_3943_; uint8_t v_isSharedCheck_3958_; 
v_a_3940_ = lean_ctor_get(v___x_3939_, 0);
v_isSharedCheck_3958_ = !lean_is_exclusive(v___x_3939_);
if (v_isSharedCheck_3958_ == 0)
{
v___x_3942_ = v___x_3939_;
v_isShared_3943_ = v_isSharedCheck_3958_;
goto v_resetjp_3941_;
}
else
{
lean_inc(v_a_3940_);
lean_dec(v___x_3939_);
v___x_3942_ = lean_box(0);
v_isShared_3943_ = v_isSharedCheck_3958_;
goto v_resetjp_3941_;
}
v_resetjp_3941_:
{
lean_object* v___x_3944_; lean_object* v_fst_3945_; lean_object* v_snd_3946_; lean_object* v___x_3948_; uint8_t v_isShared_3949_; uint8_t v_isSharedCheck_3957_; 
v___x_3944_ = lean_st_ref_get(v___x_3938_);
lean_dec(v___x_3938_);
v_fst_3945_ = lean_ctor_get(v_a_3940_, 0);
v_snd_3946_ = lean_ctor_get(v_a_3940_, 1);
v_isSharedCheck_3957_ = !lean_is_exclusive(v_a_3940_);
if (v_isSharedCheck_3957_ == 0)
{
v___x_3948_ = v_a_3940_;
v_isShared_3949_ = v_isSharedCheck_3957_;
goto v_resetjp_3947_;
}
else
{
lean_inc(v_snd_3946_);
lean_inc(v_fst_3945_);
lean_dec(v_a_3940_);
v___x_3948_ = lean_box(0);
v_isShared_3949_ = v_isSharedCheck_3957_;
goto v_resetjp_3947_;
}
v_resetjp_3947_:
{
lean_object* v___x_3951_; 
if (v_isShared_3949_ == 0)
{
lean_ctor_set(v___x_3948_, 1, v___x_3944_);
lean_ctor_set(v___x_3948_, 0, v_snd_3946_);
v___x_3951_ = v___x_3948_;
goto v_reusejp_3950_;
}
else
{
lean_object* v_reuseFailAlloc_3956_; 
v_reuseFailAlloc_3956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3956_, 0, v_snd_3946_);
lean_ctor_set(v_reuseFailAlloc_3956_, 1, v___x_3944_);
v___x_3951_ = v_reuseFailAlloc_3956_;
goto v_reusejp_3950_;
}
v_reusejp_3950_:
{
lean_object* v___x_3952_; lean_object* v___x_3954_; 
v___x_3952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3952_, 0, v_fst_3945_);
lean_ctor_set(v___x_3952_, 1, v___x_3951_);
if (v_isShared_3943_ == 0)
{
lean_ctor_set(v___x_3942_, 0, v___x_3952_);
v___x_3954_ = v___x_3942_;
goto v_reusejp_3953_;
}
else
{
lean_object* v_reuseFailAlloc_3955_; 
v_reuseFailAlloc_3955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3955_, 0, v___x_3952_);
v___x_3954_ = v_reuseFailAlloc_3955_;
goto v_reusejp_3953_;
}
v_reusejp_3953_:
{
return v___x_3954_;
}
}
}
}
}
else
{
lean_object* v_a_3959_; lean_object* v___x_3961_; uint8_t v_isShared_3962_; uint8_t v_isSharedCheck_3966_; 
lean_dec(v___x_3938_);
v_a_3959_ = lean_ctor_get(v___x_3939_, 0);
v_isSharedCheck_3966_ = !lean_is_exclusive(v___x_3939_);
if (v_isSharedCheck_3966_ == 0)
{
v___x_3961_ = v___x_3939_;
v_isShared_3962_ = v_isSharedCheck_3966_;
goto v_resetjp_3960_;
}
else
{
lean_inc(v_a_3959_);
lean_dec(v___x_3939_);
v___x_3961_ = lean_box(0);
v_isShared_3962_ = v_isSharedCheck_3966_;
goto v_resetjp_3960_;
}
v_resetjp_3960_:
{
lean_object* v___x_3964_; 
if (v_isShared_3962_ == 0)
{
v___x_3964_ = v___x_3961_;
goto v_reusejp_3963_;
}
else
{
lean_object* v_reuseFailAlloc_3965_; 
v_reuseFailAlloc_3965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3965_, 0, v_a_3959_);
v___x_3964_ = v_reuseFailAlloc_3965_;
goto v_reusejp_3963_;
}
v_reusejp_3963_:
{
return v___x_3964_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns___boxed(lean_object* v_e_3967_, lean_object* v_a_3968_, lean_object* v_a_3969_, lean_object* v_a_3970_, lean_object* v_a_3971_, lean_object* v_a_3972_, lean_object* v_a_3973_, lean_object* v_a_3974_){
_start:
{
lean_object* v_res_3975_; 
v_res_3975_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns(v_e_3967_, v_a_3968_, v_a_3969_, v_a_3970_, v_a_3971_, v_a_3972_, v_a_3973_);
lean_dec(v_a_3973_);
lean_dec_ref(v_a_3972_);
lean_dec(v_a_3971_);
lean_dec_ref(v_a_3970_);
lean_dec(v_a_3969_);
lean_dec_ref(v_a_3968_);
return v_res_3975_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize(lean_object* v_cfg_3984_, lean_object* v_hyp_3985_, lean_object* v_a_3986_, lean_object* v_a_3987_, lean_object* v_a_3988_, lean_object* v_a_3989_, lean_object* v_a_3990_, lean_object* v_a_3991_){
_start:
{
lean_object* v_config_3993_; lean_object* v_maxSteps_3994_; lean_object* v_type_3995_; lean_object* v___x_3996_; lean_object* v_cfg_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; 
v_config_3993_ = lean_ctor_get(v_cfg_3984_, 5);
v_maxSteps_3994_ = lean_ctor_get(v_config_3993_, 1);
v_type_3995_ = lean_ctor_get(v_hyp_3985_, 1);
v___x_3996_ = lean_unsigned_to_nat(2u);
lean_inc(v_maxSteps_3994_);
v_cfg_3997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cfg_3997_, 0, v_maxSteps_3994_);
lean_ctor_set(v_cfg_3997_, 1, v___x_3996_);
v___x_3998_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__1));
lean_inc_ref(v_type_3995_);
v___x_3999_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_3999_, 0, v_type_3995_);
lean_inc_ref(v_cfg_3997_);
v___x_4000_ = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_3999_, v___x_3998_, v_cfg_3997_, v_a_3986_, v_a_3987_, v_a_3988_, v_a_3989_, v_a_3990_, v_a_3991_);
if (lean_obj_tag(v___x_4000_) == 0)
{
lean_object* v_a_4001_; lean_object* v___x_4002_; 
v_a_4001_ = lean_ctor_get(v___x_4000_, 0);
lean_inc(v_a_4001_);
lean_dec_ref_known(v___x_4000_, 1);
v___x_4002_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_3985_, v_a_4001_, v_a_3987_, v_a_3988_, v_a_3989_, v_a_3990_, v_a_3991_);
if (lean_obj_tag(v___x_4002_) == 0)
{
lean_object* v_a_4003_; lean_object* v_type_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; 
v_a_4003_ = lean_ctor_get(v___x_4002_, 0);
lean_inc(v_a_4003_);
lean_dec_ref_known(v___x_4002_, 1);
v_type_4004_ = lean_ctor_get(v_a_4003_, 1);
v___x_4005_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___closed__3));
lean_inc_ref(v_type_4004_);
v___x_4006_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_4006_, 0, v_type_4004_);
v___x_4007_ = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_4006_, v___x_4005_, v_cfg_3997_, v_a_3986_, v_a_3987_, v_a_3988_, v_a_3989_, v_a_3990_, v_a_3991_);
if (lean_obj_tag(v___x_4007_) == 0)
{
lean_object* v_a_4008_; lean_object* v___x_4009_; 
v_a_4008_ = lean_ctor_get(v___x_4007_, 0);
lean_inc(v_a_4008_);
lean_dec_ref_known(v___x_4007_, 1);
v___x_4009_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_a_4003_, v_a_4008_, v_a_3987_, v_a_3988_, v_a_3989_, v_a_3990_, v_a_3991_);
return v___x_4009_;
}
else
{
lean_object* v_a_4010_; lean_object* v___x_4012_; uint8_t v_isShared_4013_; uint8_t v_isSharedCheck_4017_; 
lean_dec(v_a_4003_);
v_a_4010_ = lean_ctor_get(v___x_4007_, 0);
v_isSharedCheck_4017_ = !lean_is_exclusive(v___x_4007_);
if (v_isSharedCheck_4017_ == 0)
{
v___x_4012_ = v___x_4007_;
v_isShared_4013_ = v_isSharedCheck_4017_;
goto v_resetjp_4011_;
}
else
{
lean_inc(v_a_4010_);
lean_dec(v___x_4007_);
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
lean_dec_ref_known(v_cfg_3997_, 2);
return v___x_4002_;
}
}
else
{
lean_object* v_a_4018_; lean_object* v___x_4020_; uint8_t v_isShared_4021_; uint8_t v_isSharedCheck_4025_; 
lean_dec_ref_known(v_cfg_3997_, 2);
lean_dec_ref(v_hyp_3985_);
v_a_4018_ = lean_ctor_get(v___x_4000_, 0);
v_isSharedCheck_4025_ = !lean_is_exclusive(v___x_4000_);
if (v_isSharedCheck_4025_ == 0)
{
v___x_4020_ = v___x_4000_;
v_isShared_4021_ = v_isSharedCheck_4025_;
goto v_resetjp_4019_;
}
else
{
lean_inc(v_a_4018_);
lean_dec(v___x_4000_);
v___x_4020_ = lean_box(0);
v_isShared_4021_ = v_isSharedCheck_4025_;
goto v_resetjp_4019_;
}
v_resetjp_4019_:
{
lean_object* v___x_4023_; 
if (v_isShared_4021_ == 0)
{
v___x_4023_ = v___x_4020_;
goto v_reusejp_4022_;
}
else
{
lean_object* v_reuseFailAlloc_4024_; 
v_reuseFailAlloc_4024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4024_, 0, v_a_4018_);
v___x_4023_ = v_reuseFailAlloc_4024_;
goto v_reusejp_4022_;
}
v_reusejp_4022_:
{
return v___x_4023_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize___boxed(lean_object* v_cfg_4026_, lean_object* v_hyp_4027_, lean_object* v_a_4028_, lean_object* v_a_4029_, lean_object* v_a_4030_, lean_object* v_a_4031_, lean_object* v_a_4032_, lean_object* v_a_4033_, lean_object* v_a_4034_){
_start:
{
lean_object* v_res_4035_; 
v_res_4035_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize(v_cfg_4026_, v_hyp_4027_, v_a_4028_, v_a_4029_, v_a_4030_, v_a_4031_, v_a_4032_, v_a_4033_);
lean_dec(v_a_4033_);
lean_dec_ref(v_a_4032_);
lean_dec(v_a_4031_);
lean_dec_ref(v_a_4030_);
lean_dec(v_a_4029_);
lean_dec_ref(v_a_4028_);
lean_dec_ref(v_cfg_4026_);
return v_res_4035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg(lean_object* v_decls_4036_, lean_object* v_x_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_){
_start:
{
lean_object* v___f_4045_; lean_object* v___x_4046_; 
lean_inc(v___y_4039_);
lean_inc_ref(v___y_4038_);
v___f_4045_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4045_, 0, v_x_4037_);
lean_closure_set(v___f_4045_, 1, v___y_4038_);
lean_closure_set(v___f_4045_, 2, v___y_4039_);
v___x_4046_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_4036_, v___f_4045_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_);
if (lean_obj_tag(v___x_4046_) == 0)
{
return v___x_4046_;
}
else
{
lean_object* v_a_4047_; lean_object* v___x_4049_; uint8_t v_isShared_4050_; uint8_t v_isSharedCheck_4054_; 
v_a_4047_ = lean_ctor_get(v___x_4046_, 0);
v_isSharedCheck_4054_ = !lean_is_exclusive(v___x_4046_);
if (v_isSharedCheck_4054_ == 0)
{
v___x_4049_ = v___x_4046_;
v_isShared_4050_ = v_isSharedCheck_4054_;
goto v_resetjp_4048_;
}
else
{
lean_inc(v_a_4047_);
lean_dec(v___x_4046_);
v___x_4049_ = lean_box(0);
v_isShared_4050_ = v_isSharedCheck_4054_;
goto v_resetjp_4048_;
}
v_resetjp_4048_:
{
lean_object* v___x_4052_; 
if (v_isShared_4050_ == 0)
{
v___x_4052_ = v___x_4049_;
goto v_reusejp_4051_;
}
else
{
lean_object* v_reuseFailAlloc_4053_; 
v_reuseFailAlloc_4053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4053_, 0, v_a_4047_);
v___x_4052_ = v_reuseFailAlloc_4053_;
goto v_reusejp_4051_;
}
v_reusejp_4051_:
{
return v___x_4052_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg___boxed(lean_object* v_decls_4055_, lean_object* v_x_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_, lean_object* v___y_4063_){
_start:
{
lean_object* v_res_4064_; 
v_res_4064_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg(v_decls_4055_, v_x_4056_, v___y_4057_, v___y_4058_, v___y_4059_, v___y_4060_, v___y_4061_, v___y_4062_);
lean_dec(v___y_4062_);
lean_dec_ref(v___y_4061_);
lean_dec(v___y_4060_);
lean_dec_ref(v___y_4059_);
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4057_);
return v_res_4064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2(lean_object* v_00_u03b1_4065_, lean_object* v_decls_4066_, lean_object* v_x_4067_, lean_object* v___y_4068_, lean_object* v___y_4069_, lean_object* v___y_4070_, lean_object* v___y_4071_, lean_object* v___y_4072_, lean_object* v___y_4073_){
_start:
{
lean_object* v___x_4075_; 
v___x_4075_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___redArg(v_decls_4066_, v_x_4067_, v___y_4068_, v___y_4069_, v___y_4070_, v___y_4071_, v___y_4072_, v___y_4073_);
return v___x_4075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___boxed(lean_object* v_00_u03b1_4076_, lean_object* v_decls_4077_, lean_object* v_x_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_){
_start:
{
lean_object* v_res_4086_; 
v_res_4086_ = l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2(v_00_u03b1_4076_, v_decls_4077_, v_x_4078_, v___y_4079_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_);
lean_dec(v___y_4084_);
lean_dec_ref(v___y_4083_);
lean_dec(v___y_4082_);
lean_dec_ref(v___y_4081_);
lean_dec(v___y_4080_);
lean_dec_ref(v___y_4079_);
return v_res_4086_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; 
v___x_4091_ = lean_box(0);
v___x_4092_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_mkPropCongr_u2082___closed__0);
v___x_4093_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4093_, 0, v___x_4092_);
lean_ctor_set(v___x_4093_, 1, v___x_4091_);
return v___x_4093_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4094_; lean_object* v___x_4095_; lean_object* v___x_4096_; 
v___x_4094_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__2);
v___x_4095_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__1));
v___x_4096_ = l_Lean_mkConst(v___x_4095_, v___x_4094_);
return v___x_4096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0(lean_object* v_fst_4097_, lean_object* v_name_4098_, lean_object* v_source_4099_, lean_object* v_a_4100_, lean_object* v_fst_4101_, lean_object* v_value_4102_, lean_object* v_type_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_, lean_object* v___y_4109_){
_start:
{
lean_object* v___x_4111_; 
v___x_4111_ = l_Lean_Meta_Sym_shareCommon(v_fst_4097_, v___y_4104_, v___y_4105_, v___y_4106_, v___y_4107_, v___y_4108_, v___y_4109_);
if (lean_obj_tag(v___x_4111_) == 0)
{
lean_object* v_a_4112_; lean_object* v___x_4114_; uint8_t v_isShared_4115_; uint8_t v_isSharedCheck_4126_; 
v_a_4112_ = lean_ctor_get(v___x_4111_, 0);
v_isSharedCheck_4126_ = !lean_is_exclusive(v___x_4111_);
if (v_isSharedCheck_4126_ == 0)
{
v___x_4114_ = v___x_4111_;
v_isShared_4115_ = v_isSharedCheck_4126_;
goto v_resetjp_4113_;
}
else
{
lean_inc(v_a_4112_);
lean_dec(v___x_4111_);
v___x_4114_ = lean_box(0);
v_isShared_4115_ = v_isSharedCheck_4126_;
goto v_resetjp_4113_;
}
v_resetjp_4113_:
{
lean_object* v___y_4117_; 
if (lean_obj_tag(v_fst_4101_) == 0)
{
lean_dec_ref(v_type_4103_);
v___y_4117_ = v_value_4102_;
goto v___jp_4116_;
}
else
{
lean_object* v_val_4123_; lean_object* v___x_4124_; lean_object* v___x_4125_; 
v_val_4123_ = lean_ctor_get(v_fst_4101_, 0);
lean_inc(v_val_4123_);
lean_dec_ref_known(v_fst_4101_, 1);
v___x_4124_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___closed__3);
lean_inc(v_a_4112_);
v___x_4125_ = l_Lean_mkApp4(v___x_4124_, v_type_4103_, v_a_4112_, v_val_4123_, v_value_4102_);
v___y_4117_ = v___x_4125_;
goto v___jp_4116_;
}
v___jp_4116_:
{
lean_object* v___x_4118_; lean_object* v___x_4119_; lean_object* v___x_4121_; 
v___x_4118_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4118_, 0, v_name_4098_);
lean_ctor_set(v___x_4118_, 1, v_a_4112_);
lean_ctor_set(v___x_4118_, 2, v___y_4117_);
lean_ctor_set(v___x_4118_, 3, v_source_4099_);
v___x_4119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4119_, 0, v_a_4100_);
lean_ctor_set(v___x_4119_, 1, v___x_4118_);
if (v_isShared_4115_ == 0)
{
lean_ctor_set(v___x_4114_, 0, v___x_4119_);
v___x_4121_ = v___x_4114_;
goto v_reusejp_4120_;
}
else
{
lean_object* v_reuseFailAlloc_4122_; 
v_reuseFailAlloc_4122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4122_, 0, v___x_4119_);
v___x_4121_ = v_reuseFailAlloc_4122_;
goto v_reusejp_4120_;
}
v_reusejp_4120_:
{
return v___x_4121_;
}
}
}
}
else
{
lean_object* v_a_4127_; lean_object* v___x_4129_; uint8_t v_isShared_4130_; uint8_t v_isSharedCheck_4134_; 
lean_dec_ref(v_type_4103_);
lean_dec_ref(v_value_4102_);
lean_dec(v_fst_4101_);
lean_dec(v_a_4100_);
lean_dec(v_source_4099_);
lean_dec(v_name_4098_);
v_a_4127_ = lean_ctor_get(v___x_4111_, 0);
v_isSharedCheck_4134_ = !lean_is_exclusive(v___x_4111_);
if (v_isSharedCheck_4134_ == 0)
{
v___x_4129_ = v___x_4111_;
v_isShared_4130_ = v_isSharedCheck_4134_;
goto v_resetjp_4128_;
}
else
{
lean_inc(v_a_4127_);
lean_dec(v___x_4111_);
v___x_4129_ = lean_box(0);
v_isShared_4130_ = v_isSharedCheck_4134_;
goto v_resetjp_4128_;
}
v_resetjp_4128_:
{
lean_object* v___x_4132_; 
if (v_isShared_4130_ == 0)
{
v___x_4132_ = v___x_4129_;
goto v_reusejp_4131_;
}
else
{
lean_object* v_reuseFailAlloc_4133_; 
v_reuseFailAlloc_4133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4133_, 0, v_a_4127_);
v___x_4132_ = v_reuseFailAlloc_4133_;
goto v_reusejp_4131_;
}
v_reusejp_4131_:
{
return v___x_4132_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___boxed(lean_object* v_fst_4135_, lean_object* v_name_4136_, lean_object* v_source_4137_, lean_object* v_a_4138_, lean_object* v_fst_4139_, lean_object* v_value_4140_, lean_object* v_type_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_){
_start:
{
lean_object* v_res_4149_; 
v_res_4149_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0(v_fst_4135_, v_name_4136_, v_source_4137_, v_a_4138_, v_fst_4139_, v_value_4140_, v_type_4141_, v___y_4142_, v___y_4143_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_);
lean_dec(v___y_4147_);
lean_dec_ref(v___y_4146_);
lean_dec(v___y_4145_);
lean_dec_ref(v___y_4144_);
lean_dec(v___y_4143_);
lean_dec_ref(v___y_4142_);
return v_res_4149_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(lean_object* v_as_4150_, size_t v_sz_4151_, size_t v_i_4152_, lean_object* v_b_4153_, lean_object* v___y_4154_, lean_object* v___y_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_){
_start:
{
uint8_t v___x_4159_; 
v___x_4159_ = lean_usize_dec_lt(v_i_4152_, v_sz_4151_);
if (v___x_4159_ == 0)
{
lean_object* v___x_4160_; 
v___x_4160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4160_, 0, v_b_4153_);
return v___x_4160_;
}
else
{
lean_object* v_a_4161_; lean_object* v_snd_4162_; lean_object* v_snd_4163_; lean_object* v_fst_4164_; lean_object* v_fst_4165_; lean_object* v_fst_4166_; lean_object* v_snd_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; uint8_t v___x_4174_; uint8_t v___x_4175_; lean_object* v___x_4176_; 
v_a_4161_ = lean_array_uget_borrowed(v_as_4150_, v_i_4152_);
v_snd_4162_ = lean_ctor_get(v_a_4161_, 1);
v_snd_4163_ = lean_ctor_get(v_snd_4162_, 1);
v_fst_4164_ = lean_ctor_get(v_a_4161_, 0);
v_fst_4165_ = lean_ctor_get(v_snd_4162_, 0);
v_fst_4166_ = lean_ctor_get(v_snd_4163_, 0);
v_snd_4167_ = lean_ctor_get(v_snd_4163_, 1);
lean_inc(v_fst_4164_);
v___x_4168_ = l_Lean_LocalDecl_toExpr(v_fst_4164_);
lean_inc(v_fst_4166_);
v___x_4169_ = l_Lean_LocalDecl_toExpr(v_fst_4166_);
v___x_4170_ = lean_unsigned_to_nat(2u);
v___x_4171_ = lean_mk_empty_array_with_capacity(v___x_4170_);
v___x_4172_ = lean_array_push(v___x_4171_, v___x_4168_);
v___x_4173_ = lean_array_push(v___x_4172_, v___x_4169_);
v___x_4174_ = 0;
v___x_4175_ = 1;
v___x_4176_ = l_Lean_Meta_mkLambdaFVars(v___x_4173_, v_b_4153_, v___x_4174_, v___x_4159_, v___x_4174_, v___x_4159_, v___x_4175_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_);
lean_dec_ref(v___x_4173_);
if (lean_obj_tag(v___x_4176_) == 0)
{
lean_object* v_a_4177_; lean_object* v___x_4178_; size_t v___x_4179_; size_t v___x_4180_; 
v_a_4177_ = lean_ctor_get(v___x_4176_, 0);
lean_inc(v_a_4177_);
lean_dec_ref_known(v___x_4176_, 1);
lean_inc(v_snd_4167_);
lean_inc(v_fst_4165_);
v___x_4178_ = l_Lean_mkAppB(v_a_4177_, v_fst_4165_, v_snd_4167_);
v___x_4179_ = ((size_t)1ULL);
v___x_4180_ = lean_usize_add(v_i_4152_, v___x_4179_);
v_i_4152_ = v___x_4180_;
v_b_4153_ = v___x_4178_;
goto _start;
}
else
{
return v___x_4176_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg___boxed(lean_object* v_as_4182_, lean_object* v_sz_4183_, lean_object* v_i_4184_, lean_object* v_b_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_){
_start:
{
size_t v_sz_boxed_4191_; size_t v_i_boxed_4192_; lean_object* v_res_4193_; 
v_sz_boxed_4191_ = lean_unbox_usize(v_sz_4183_);
lean_dec(v_sz_4183_);
v_i_boxed_4192_ = lean_unbox_usize(v_i_4184_);
lean_dec(v_i_4184_);
v_res_4193_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(v_as_4182_, v_sz_boxed_4191_, v_i_boxed_4192_, v_b_4185_, v___y_4186_, v___y_4187_, v___y_4188_, v___y_4189_);
lean_dec(v___y_4189_);
lean_dec_ref(v___y_4188_);
lean_dec(v___y_4187_);
lean_dec_ref(v___y_4186_);
lean_dec_ref(v_as_4182_);
return v_res_4193_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_4194_, lean_object* v_x_4195_, lean_object* v_x_4196_, lean_object* v_x_4197_){
_start:
{
lean_object* v_ks_4198_; lean_object* v_vs_4199_; lean_object* v___x_4201_; uint8_t v_isShared_4202_; uint8_t v_isSharedCheck_4223_; 
v_ks_4198_ = lean_ctor_get(v_x_4194_, 0);
v_vs_4199_ = lean_ctor_get(v_x_4194_, 1);
v_isSharedCheck_4223_ = !lean_is_exclusive(v_x_4194_);
if (v_isSharedCheck_4223_ == 0)
{
v___x_4201_ = v_x_4194_;
v_isShared_4202_ = v_isSharedCheck_4223_;
goto v_resetjp_4200_;
}
else
{
lean_inc(v_vs_4199_);
lean_inc(v_ks_4198_);
lean_dec(v_x_4194_);
v___x_4201_ = lean_box(0);
v_isShared_4202_ = v_isSharedCheck_4223_;
goto v_resetjp_4200_;
}
v_resetjp_4200_:
{
lean_object* v___x_4203_; uint8_t v___x_4204_; 
v___x_4203_ = lean_array_get_size(v_ks_4198_);
v___x_4204_ = lean_nat_dec_lt(v_x_4195_, v___x_4203_);
if (v___x_4204_ == 0)
{
lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4208_; 
lean_dec(v_x_4195_);
v___x_4205_ = lean_array_push(v_ks_4198_, v_x_4196_);
v___x_4206_ = lean_array_push(v_vs_4199_, v_x_4197_);
if (v_isShared_4202_ == 0)
{
lean_ctor_set(v___x_4201_, 1, v___x_4206_);
lean_ctor_set(v___x_4201_, 0, v___x_4205_);
v___x_4208_ = v___x_4201_;
goto v_reusejp_4207_;
}
else
{
lean_object* v_reuseFailAlloc_4209_; 
v_reuseFailAlloc_4209_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4209_, 0, v___x_4205_);
lean_ctor_set(v_reuseFailAlloc_4209_, 1, v___x_4206_);
v___x_4208_ = v_reuseFailAlloc_4209_;
goto v_reusejp_4207_;
}
v_reusejp_4207_:
{
return v___x_4208_;
}
}
else
{
lean_object* v_k_x27_4210_; uint8_t v___x_4211_; 
v_k_x27_4210_ = lean_array_fget_borrowed(v_ks_4198_, v_x_4195_);
v___x_4211_ = l_Lean_instBEqMVarId_beq(v_x_4196_, v_k_x27_4210_);
if (v___x_4211_ == 0)
{
lean_object* v___x_4213_; 
if (v_isShared_4202_ == 0)
{
v___x_4213_ = v___x_4201_;
goto v_reusejp_4212_;
}
else
{
lean_object* v_reuseFailAlloc_4217_; 
v_reuseFailAlloc_4217_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4217_, 0, v_ks_4198_);
lean_ctor_set(v_reuseFailAlloc_4217_, 1, v_vs_4199_);
v___x_4213_ = v_reuseFailAlloc_4217_;
goto v_reusejp_4212_;
}
v_reusejp_4212_:
{
lean_object* v___x_4214_; lean_object* v___x_4215_; 
v___x_4214_ = lean_unsigned_to_nat(1u);
v___x_4215_ = lean_nat_add(v_x_4195_, v___x_4214_);
lean_dec(v_x_4195_);
v_x_4194_ = v___x_4213_;
v_x_4195_ = v___x_4215_;
goto _start;
}
}
else
{
lean_object* v___x_4218_; lean_object* v___x_4219_; lean_object* v___x_4221_; 
v___x_4218_ = lean_array_fset(v_ks_4198_, v_x_4195_, v_x_4196_);
v___x_4219_ = lean_array_fset(v_vs_4199_, v_x_4195_, v_x_4197_);
lean_dec(v_x_4195_);
if (v_isShared_4202_ == 0)
{
lean_ctor_set(v___x_4201_, 1, v___x_4219_);
lean_ctor_set(v___x_4201_, 0, v___x_4218_);
v___x_4221_ = v___x_4201_;
goto v_reusejp_4220_;
}
else
{
lean_object* v_reuseFailAlloc_4222_; 
v_reuseFailAlloc_4222_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4222_, 0, v___x_4218_);
lean_ctor_set(v_reuseFailAlloc_4222_, 1, v___x_4219_);
v___x_4221_ = v_reuseFailAlloc_4222_;
goto v_reusejp_4220_;
}
v_reusejp_4220_:
{
return v___x_4221_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4___redArg(lean_object* v_n_4224_, lean_object* v_k_4225_, lean_object* v_v_4226_){
_start:
{
lean_object* v___x_4227_; lean_object* v___x_4228_; 
v___x_4227_ = lean_unsigned_to_nat(0u);
v___x_4228_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_n_4224_, v___x_4227_, v_k_4225_, v_v_4226_);
return v___x_4228_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_4229_; 
v___x_4229_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_4229_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(lean_object* v_x_4230_, size_t v_x_4231_, size_t v_x_4232_, lean_object* v_x_4233_, lean_object* v_x_4234_){
_start:
{
if (lean_obj_tag(v_x_4230_) == 0)
{
lean_object* v_es_4235_; size_t v___x_4236_; size_t v___x_4237_; lean_object* v_j_4238_; lean_object* v___x_4239_; uint8_t v___x_4240_; 
v_es_4235_ = lean_ctor_get(v_x_4230_, 0);
v___x_4236_ = ((size_t)31ULL);
v___x_4237_ = lean_usize_land(v_x_4231_, v___x_4236_);
v_j_4238_ = lean_usize_to_nat(v___x_4237_);
v___x_4239_ = lean_array_get_size(v_es_4235_);
v___x_4240_ = lean_nat_dec_lt(v_j_4238_, v___x_4239_);
if (v___x_4240_ == 0)
{
lean_dec(v_j_4238_);
lean_dec(v_x_4234_);
lean_dec(v_x_4233_);
return v_x_4230_;
}
else
{
lean_object* v___x_4242_; uint8_t v_isShared_4243_; uint8_t v_isSharedCheck_4279_; 
lean_inc_ref(v_es_4235_);
v_isSharedCheck_4279_ = !lean_is_exclusive(v_x_4230_);
if (v_isSharedCheck_4279_ == 0)
{
lean_object* v_unused_4280_; 
v_unused_4280_ = lean_ctor_get(v_x_4230_, 0);
lean_dec(v_unused_4280_);
v___x_4242_ = v_x_4230_;
v_isShared_4243_ = v_isSharedCheck_4279_;
goto v_resetjp_4241_;
}
else
{
lean_dec(v_x_4230_);
v___x_4242_ = lean_box(0);
v_isShared_4243_ = v_isSharedCheck_4279_;
goto v_resetjp_4241_;
}
v_resetjp_4241_:
{
lean_object* v_v_4244_; lean_object* v___x_4245_; lean_object* v_xs_x27_4246_; lean_object* v___y_4248_; 
v_v_4244_ = lean_array_fget(v_es_4235_, v_j_4238_);
v___x_4245_ = lean_box(0);
v_xs_x27_4246_ = lean_array_fset(v_es_4235_, v_j_4238_, v___x_4245_);
switch(lean_obj_tag(v_v_4244_))
{
case 0:
{
lean_object* v_key_4253_; lean_object* v_val_4254_; lean_object* v___x_4256_; uint8_t v_isShared_4257_; uint8_t v_isSharedCheck_4264_; 
v_key_4253_ = lean_ctor_get(v_v_4244_, 0);
v_val_4254_ = lean_ctor_get(v_v_4244_, 1);
v_isSharedCheck_4264_ = !lean_is_exclusive(v_v_4244_);
if (v_isSharedCheck_4264_ == 0)
{
v___x_4256_ = v_v_4244_;
v_isShared_4257_ = v_isSharedCheck_4264_;
goto v_resetjp_4255_;
}
else
{
lean_inc(v_val_4254_);
lean_inc(v_key_4253_);
lean_dec(v_v_4244_);
v___x_4256_ = lean_box(0);
v_isShared_4257_ = v_isSharedCheck_4264_;
goto v_resetjp_4255_;
}
v_resetjp_4255_:
{
uint8_t v___x_4258_; 
v___x_4258_ = l_Lean_instBEqMVarId_beq(v_x_4233_, v_key_4253_);
if (v___x_4258_ == 0)
{
lean_object* v___x_4259_; lean_object* v___x_4260_; 
lean_del_object(v___x_4256_);
v___x_4259_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_4253_, v_val_4254_, v_x_4233_, v_x_4234_);
v___x_4260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4260_, 0, v___x_4259_);
v___y_4248_ = v___x_4260_;
goto v___jp_4247_;
}
else
{
lean_object* v___x_4262_; 
lean_dec(v_val_4254_);
lean_dec(v_key_4253_);
if (v_isShared_4257_ == 0)
{
lean_ctor_set(v___x_4256_, 1, v_x_4234_);
lean_ctor_set(v___x_4256_, 0, v_x_4233_);
v___x_4262_ = v___x_4256_;
goto v_reusejp_4261_;
}
else
{
lean_object* v_reuseFailAlloc_4263_; 
v_reuseFailAlloc_4263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4263_, 0, v_x_4233_);
lean_ctor_set(v_reuseFailAlloc_4263_, 1, v_x_4234_);
v___x_4262_ = v_reuseFailAlloc_4263_;
goto v_reusejp_4261_;
}
v_reusejp_4261_:
{
v___y_4248_ = v___x_4262_;
goto v___jp_4247_;
}
}
}
}
case 1:
{
lean_object* v_node_4265_; lean_object* v___x_4267_; uint8_t v_isShared_4268_; uint8_t v_isSharedCheck_4277_; 
v_node_4265_ = lean_ctor_get(v_v_4244_, 0);
v_isSharedCheck_4277_ = !lean_is_exclusive(v_v_4244_);
if (v_isSharedCheck_4277_ == 0)
{
v___x_4267_ = v_v_4244_;
v_isShared_4268_ = v_isSharedCheck_4277_;
goto v_resetjp_4266_;
}
else
{
lean_inc(v_node_4265_);
lean_dec(v_v_4244_);
v___x_4267_ = lean_box(0);
v_isShared_4268_ = v_isSharedCheck_4277_;
goto v_resetjp_4266_;
}
v_resetjp_4266_:
{
size_t v___x_4269_; size_t v___x_4270_; size_t v___x_4271_; size_t v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4275_; 
v___x_4269_ = ((size_t)5ULL);
v___x_4270_ = lean_usize_shift_right(v_x_4231_, v___x_4269_);
v___x_4271_ = ((size_t)1ULL);
v___x_4272_ = lean_usize_add(v_x_4232_, v___x_4271_);
v___x_4273_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_node_4265_, v___x_4270_, v___x_4272_, v_x_4233_, v_x_4234_);
if (v_isShared_4268_ == 0)
{
lean_ctor_set(v___x_4267_, 0, v___x_4273_);
v___x_4275_ = v___x_4267_;
goto v_reusejp_4274_;
}
else
{
lean_object* v_reuseFailAlloc_4276_; 
v_reuseFailAlloc_4276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4276_, 0, v___x_4273_);
v___x_4275_ = v_reuseFailAlloc_4276_;
goto v_reusejp_4274_;
}
v_reusejp_4274_:
{
v___y_4248_ = v___x_4275_;
goto v___jp_4247_;
}
}
}
default: 
{
lean_object* v___x_4278_; 
v___x_4278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4278_, 0, v_x_4233_);
lean_ctor_set(v___x_4278_, 1, v_x_4234_);
v___y_4248_ = v___x_4278_;
goto v___jp_4247_;
}
}
v___jp_4247_:
{
lean_object* v___x_4249_; lean_object* v___x_4251_; 
v___x_4249_ = lean_array_fset(v_xs_x27_4246_, v_j_4238_, v___y_4248_);
lean_dec(v_j_4238_);
if (v_isShared_4243_ == 0)
{
lean_ctor_set(v___x_4242_, 0, v___x_4249_);
v___x_4251_ = v___x_4242_;
goto v_reusejp_4250_;
}
else
{
lean_object* v_reuseFailAlloc_4252_; 
v_reuseFailAlloc_4252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4252_, 0, v___x_4249_);
v___x_4251_ = v_reuseFailAlloc_4252_;
goto v_reusejp_4250_;
}
v_reusejp_4250_:
{
return v___x_4251_;
}
}
}
}
}
else
{
lean_object* v_ks_4281_; lean_object* v_vs_4282_; lean_object* v___x_4284_; uint8_t v_isShared_4285_; uint8_t v_isSharedCheck_4300_; 
v_ks_4281_ = lean_ctor_get(v_x_4230_, 0);
v_vs_4282_ = lean_ctor_get(v_x_4230_, 1);
v_isSharedCheck_4300_ = !lean_is_exclusive(v_x_4230_);
if (v_isSharedCheck_4300_ == 0)
{
v___x_4284_ = v_x_4230_;
v_isShared_4285_ = v_isSharedCheck_4300_;
goto v_resetjp_4283_;
}
else
{
lean_inc(v_vs_4282_);
lean_inc(v_ks_4281_);
lean_dec(v_x_4230_);
v___x_4284_ = lean_box(0);
v_isShared_4285_ = v_isSharedCheck_4300_;
goto v_resetjp_4283_;
}
v_resetjp_4283_:
{
lean_object* v___x_4287_; 
if (v_isShared_4285_ == 0)
{
v___x_4287_ = v___x_4284_;
goto v_reusejp_4286_;
}
else
{
lean_object* v_reuseFailAlloc_4299_; 
v_reuseFailAlloc_4299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4299_, 0, v_ks_4281_);
lean_ctor_set(v_reuseFailAlloc_4299_, 1, v_vs_4282_);
v___x_4287_ = v_reuseFailAlloc_4299_;
goto v_reusejp_4286_;
}
v_reusejp_4286_:
{
lean_object* v_newNode_4288_; size_t v___x_4289_; uint8_t v___x_4290_; 
v_newNode_4288_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4___redArg(v___x_4287_, v_x_4233_, v_x_4234_);
v___x_4289_ = ((size_t)7ULL);
v___x_4290_ = lean_usize_dec_le(v___x_4289_, v_x_4232_);
if (v___x_4290_ == 0)
{
lean_object* v___x_4291_; lean_object* v___x_4292_; uint8_t v___x_4293_; 
v___x_4291_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_4288_);
v___x_4292_ = lean_unsigned_to_nat(4u);
v___x_4293_ = lean_nat_dec_lt(v___x_4291_, v___x_4292_);
lean_dec(v___x_4291_);
if (v___x_4293_ == 0)
{
lean_object* v_ks_4294_; lean_object* v_vs_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; 
v_ks_4294_ = lean_ctor_get(v_newNode_4288_, 0);
lean_inc_ref(v_ks_4294_);
v_vs_4295_ = lean_ctor_get(v_newNode_4288_, 1);
lean_inc_ref(v_vs_4295_);
lean_dec_ref(v_newNode_4288_);
v___x_4296_ = lean_unsigned_to_nat(0u);
v___x_4297_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_4298_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(v_x_4232_, v_ks_4294_, v_vs_4295_, v___x_4296_, v___x_4297_);
lean_dec_ref(v_vs_4295_);
lean_dec_ref(v_ks_4294_);
return v___x_4298_;
}
else
{
return v_newNode_4288_;
}
}
else
{
return v_newNode_4288_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(size_t v_depth_4301_, lean_object* v_keys_4302_, lean_object* v_vals_4303_, lean_object* v_i_4304_, lean_object* v_entries_4305_){
_start:
{
lean_object* v___x_4306_; uint8_t v___x_4307_; 
v___x_4306_ = lean_array_get_size(v_keys_4302_);
v___x_4307_ = lean_nat_dec_lt(v_i_4304_, v___x_4306_);
if (v___x_4307_ == 0)
{
lean_dec(v_i_4304_);
return v_entries_4305_;
}
else
{
lean_object* v_k_4308_; lean_object* v_v_4309_; uint64_t v___x_4310_; size_t v_h_4311_; size_t v___x_4312_; lean_object* v___x_4313_; size_t v___x_4314_; size_t v___x_4315_; size_t v___x_4316_; size_t v_h_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; 
v_k_4308_ = lean_array_fget_borrowed(v_keys_4302_, v_i_4304_);
v_v_4309_ = lean_array_fget_borrowed(v_vals_4303_, v_i_4304_);
v___x_4310_ = l_Lean_instHashableMVarId_hash(v_k_4308_);
v_h_4311_ = lean_uint64_to_usize(v___x_4310_);
v___x_4312_ = ((size_t)5ULL);
v___x_4313_ = lean_unsigned_to_nat(1u);
v___x_4314_ = ((size_t)1ULL);
v___x_4315_ = lean_usize_sub(v_depth_4301_, v___x_4314_);
v___x_4316_ = lean_usize_mul(v___x_4312_, v___x_4315_);
v_h_4317_ = lean_usize_shift_right(v_h_4311_, v___x_4316_);
v___x_4318_ = lean_nat_add(v_i_4304_, v___x_4313_);
lean_dec(v_i_4304_);
lean_inc(v_v_4309_);
lean_inc(v_k_4308_);
v___x_4319_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_entries_4305_, v_h_4317_, v_depth_4301_, v_k_4308_, v_v_4309_);
v_i_4304_ = v___x_4318_;
v_entries_4305_ = v___x_4319_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_depth_4321_, lean_object* v_keys_4322_, lean_object* v_vals_4323_, lean_object* v_i_4324_, lean_object* v_entries_4325_){
_start:
{
size_t v_depth_boxed_4326_; lean_object* v_res_4327_; 
v_depth_boxed_4326_ = lean_unbox_usize(v_depth_4321_);
lean_dec(v_depth_4321_);
v_res_4327_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_boxed_4326_, v_keys_4322_, v_vals_4323_, v_i_4324_, v_entries_4325_);
lean_dec_ref(v_vals_4323_);
lean_dec_ref(v_keys_4322_);
return v_res_4327_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_4328_, lean_object* v_x_4329_, lean_object* v_x_4330_, lean_object* v_x_4331_, lean_object* v_x_4332_){
_start:
{
size_t v_x_9450__boxed_4333_; size_t v_x_9451__boxed_4334_; lean_object* v_res_4335_; 
v_x_9450__boxed_4333_ = lean_unbox_usize(v_x_4329_);
lean_dec(v_x_4329_);
v_x_9451__boxed_4334_ = lean_unbox_usize(v_x_4330_);
lean_dec(v_x_4330_);
v_res_4335_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_x_4328_, v_x_9450__boxed_4333_, v_x_9451__boxed_4334_, v_x_4331_, v_x_4332_);
return v_res_4335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1___redArg(lean_object* v_x_4336_, lean_object* v_x_4337_, lean_object* v_x_4338_){
_start:
{
uint64_t v___x_4339_; size_t v___x_4340_; size_t v___x_4341_; lean_object* v___x_4342_; 
v___x_4339_ = l_Lean_instHashableMVarId_hash(v_x_4337_);
v___x_4340_ = lean_uint64_to_usize(v___x_4339_);
v___x_4341_ = ((size_t)1ULL);
v___x_4342_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_x_4336_, v___x_4340_, v___x_4341_, v_x_4337_, v_x_4338_);
return v___x_4342_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(lean_object* v_mvarId_4343_, lean_object* v_val_4344_, lean_object* v___y_4345_){
_start:
{
lean_object* v___x_4347_; lean_object* v_mctx_4348_; lean_object* v_cache_4349_; lean_object* v_zetaDeltaFVarIds_4350_; lean_object* v_postponed_4351_; lean_object* v_diag_4352_; lean_object* v___x_4354_; uint8_t v_isShared_4355_; uint8_t v_isSharedCheck_4381_; 
v___x_4347_ = lean_st_ref_take(v___y_4345_);
v_mctx_4348_ = lean_ctor_get(v___x_4347_, 0);
v_cache_4349_ = lean_ctor_get(v___x_4347_, 1);
v_zetaDeltaFVarIds_4350_ = lean_ctor_get(v___x_4347_, 2);
v_postponed_4351_ = lean_ctor_get(v___x_4347_, 3);
v_diag_4352_ = lean_ctor_get(v___x_4347_, 4);
v_isSharedCheck_4381_ = !lean_is_exclusive(v___x_4347_);
if (v_isSharedCheck_4381_ == 0)
{
v___x_4354_ = v___x_4347_;
v_isShared_4355_ = v_isSharedCheck_4381_;
goto v_resetjp_4353_;
}
else
{
lean_inc(v_diag_4352_);
lean_inc(v_postponed_4351_);
lean_inc(v_zetaDeltaFVarIds_4350_);
lean_inc(v_cache_4349_);
lean_inc(v_mctx_4348_);
lean_dec(v___x_4347_);
v___x_4354_ = lean_box(0);
v_isShared_4355_ = v_isSharedCheck_4381_;
goto v_resetjp_4353_;
}
v_resetjp_4353_:
{
lean_object* v_depth_4356_; lean_object* v_levelAssignDepth_4357_; lean_object* v_lmvarCounter_4358_; lean_object* v_mvarCounter_4359_; lean_object* v_lDecls_4360_; lean_object* v_decls_4361_; lean_object* v_userNames_4362_; lean_object* v_lAssignment_4363_; lean_object* v_eAssignment_4364_; lean_object* v_dAssignment_4365_; lean_object* v_instanceTypedMVars_4366_; lean_object* v___x_4368_; uint8_t v_isShared_4369_; uint8_t v_isSharedCheck_4380_; 
v_depth_4356_ = lean_ctor_get(v_mctx_4348_, 0);
v_levelAssignDepth_4357_ = lean_ctor_get(v_mctx_4348_, 1);
v_lmvarCounter_4358_ = lean_ctor_get(v_mctx_4348_, 2);
v_mvarCounter_4359_ = lean_ctor_get(v_mctx_4348_, 3);
v_lDecls_4360_ = lean_ctor_get(v_mctx_4348_, 4);
v_decls_4361_ = lean_ctor_get(v_mctx_4348_, 5);
v_userNames_4362_ = lean_ctor_get(v_mctx_4348_, 6);
v_lAssignment_4363_ = lean_ctor_get(v_mctx_4348_, 7);
v_eAssignment_4364_ = lean_ctor_get(v_mctx_4348_, 8);
v_dAssignment_4365_ = lean_ctor_get(v_mctx_4348_, 9);
v_instanceTypedMVars_4366_ = lean_ctor_get(v_mctx_4348_, 10);
v_isSharedCheck_4380_ = !lean_is_exclusive(v_mctx_4348_);
if (v_isSharedCheck_4380_ == 0)
{
v___x_4368_ = v_mctx_4348_;
v_isShared_4369_ = v_isSharedCheck_4380_;
goto v_resetjp_4367_;
}
else
{
lean_inc(v_instanceTypedMVars_4366_);
lean_inc(v_dAssignment_4365_);
lean_inc(v_eAssignment_4364_);
lean_inc(v_lAssignment_4363_);
lean_inc(v_userNames_4362_);
lean_inc(v_decls_4361_);
lean_inc(v_lDecls_4360_);
lean_inc(v_mvarCounter_4359_);
lean_inc(v_lmvarCounter_4358_);
lean_inc(v_levelAssignDepth_4357_);
lean_inc(v_depth_4356_);
lean_dec(v_mctx_4348_);
v___x_4368_ = lean_box(0);
v_isShared_4369_ = v_isSharedCheck_4380_;
goto v_resetjp_4367_;
}
v_resetjp_4367_:
{
lean_object* v___x_4370_; lean_object* v___x_4371_; lean_object* v___x_4373_; 
v___x_4370_ = lean_box(0);
v___x_4371_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1___redArg(v_eAssignment_4364_, v_mvarId_4343_, v_val_4344_);
if (v_isShared_4369_ == 0)
{
lean_ctor_set(v___x_4368_, 8, v___x_4371_);
v___x_4373_ = v___x_4368_;
goto v_reusejp_4372_;
}
else
{
lean_object* v_reuseFailAlloc_4379_; 
v_reuseFailAlloc_4379_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_4379_, 0, v_depth_4356_);
lean_ctor_set(v_reuseFailAlloc_4379_, 1, v_levelAssignDepth_4357_);
lean_ctor_set(v_reuseFailAlloc_4379_, 2, v_lmvarCounter_4358_);
lean_ctor_set(v_reuseFailAlloc_4379_, 3, v_mvarCounter_4359_);
lean_ctor_set(v_reuseFailAlloc_4379_, 4, v_lDecls_4360_);
lean_ctor_set(v_reuseFailAlloc_4379_, 5, v_decls_4361_);
lean_ctor_set(v_reuseFailAlloc_4379_, 6, v_userNames_4362_);
lean_ctor_set(v_reuseFailAlloc_4379_, 7, v_lAssignment_4363_);
lean_ctor_set(v_reuseFailAlloc_4379_, 8, v___x_4371_);
lean_ctor_set(v_reuseFailAlloc_4379_, 9, v_dAssignment_4365_);
lean_ctor_set(v_reuseFailAlloc_4379_, 10, v_instanceTypedMVars_4366_);
v___x_4373_ = v_reuseFailAlloc_4379_;
goto v_reusejp_4372_;
}
v_reusejp_4372_:
{
lean_object* v___x_4375_; 
if (v_isShared_4355_ == 0)
{
lean_ctor_set(v___x_4354_, 0, v___x_4373_);
v___x_4375_ = v___x_4354_;
goto v_reusejp_4374_;
}
else
{
lean_object* v_reuseFailAlloc_4378_; 
v_reuseFailAlloc_4378_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4378_, 0, v___x_4373_);
lean_ctor_set(v_reuseFailAlloc_4378_, 1, v_cache_4349_);
lean_ctor_set(v_reuseFailAlloc_4378_, 2, v_zetaDeltaFVarIds_4350_);
lean_ctor_set(v_reuseFailAlloc_4378_, 3, v_postponed_4351_);
lean_ctor_set(v_reuseFailAlloc_4378_, 4, v_diag_4352_);
v___x_4375_ = v_reuseFailAlloc_4378_;
goto v_reusejp_4374_;
}
v_reusejp_4374_:
{
lean_object* v___x_4376_; lean_object* v___x_4377_; 
v___x_4376_ = lean_st_ref_put(v___y_4345_, v___x_4375_);
v___x_4377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4377_, 0, v___x_4370_);
return v___x_4377_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg___boxed(lean_object* v_mvarId_4382_, lean_object* v_val_4383_, lean_object* v___y_4384_, lean_object* v___y_4385_){
_start:
{
lean_object* v_res_4386_; 
v_res_4386_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(v_mvarId_4382_, v_val_4383_, v___y_4384_);
lean_dec(v___y_4384_);
return v_res_4386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1(lean_object* v_g_4387_, lean_object* v_snd_4388_, lean_object* v_fst_4389_, lean_object* v_name_4390_, lean_object* v_source_4391_, lean_object* v_fst_4392_, lean_object* v_value_4393_, lean_object* v_type_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_){
_start:
{
lean_object* v___x_4402_; 
lean_inc(v_g_4387_);
v___x_4402_ = l_Lean_MVarId_getType(v_g_4387_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_);
if (lean_obj_tag(v___x_4402_) == 0)
{
lean_object* v_a_4403_; lean_object* v___x_4404_; 
v_a_4403_ = lean_ctor_get(v___x_4402_, 0);
lean_inc(v_a_4403_);
lean_dec_ref_known(v___x_4402_, 1);
lean_inc(v_g_4387_);
v___x_4404_ = l_Lean_MVarId_getTag(v_g_4387_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_);
if (lean_obj_tag(v___x_4404_) == 0)
{
lean_object* v_a_4405_; lean_object* v___x_4406_; 
v_a_4405_ = lean_ctor_get(v___x_4404_, 0);
lean_inc(v_a_4405_);
lean_dec_ref_known(v___x_4404_, 1);
v___x_4406_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_4403_, v_a_4405_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_);
if (lean_obj_tag(v___x_4406_) == 0)
{
lean_object* v_a_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; size_t v_sz_4410_; size_t v___x_4411_; lean_object* v___x_4412_; 
v_a_4407_ = lean_ctor_get(v___x_4406_, 0);
lean_inc_n(v_a_4407_, 2);
lean_dec_ref_known(v___x_4406_, 1);
v___x_4408_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_SkolemState_zip(v_snd_4388_);
v___x_4409_ = l_Array_reverse___redArg(v___x_4408_);
v_sz_4410_ = lean_array_size(v___x_4409_);
v___x_4411_ = ((size_t)0ULL);
v___x_4412_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(v___x_4409_, v_sz_4410_, v___x_4411_, v_a_4407_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_);
lean_dec_ref(v___x_4409_);
if (lean_obj_tag(v___x_4412_) == 0)
{
lean_object* v_a_4413_; lean_object* v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; 
v_a_4413_ = lean_ctor_get(v___x_4412_, 0);
lean_inc(v_a_4413_);
lean_dec_ref_known(v___x_4412_, 1);
v___x_4414_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(v_g_4387_, v_a_4413_, v___y_4398_);
lean_dec_ref(v___x_4414_);
v___x_4415_ = l_Lean_Expr_mvarId_x21(v_a_4407_);
lean_dec(v_a_4407_);
v___x_4416_ = l_Lean_Meta_Sym_preprocessMVar(v___x_4415_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_);
if (lean_obj_tag(v___x_4416_) == 0)
{
lean_object* v_a_4417_; lean_object* v___f_4418_; lean_object* v___x_4419_; 
v_a_4417_ = lean_ctor_get(v___x_4416_, 0);
lean_inc_n(v_a_4417_, 2);
lean_dec_ref_known(v___x_4416_, 1);
v___f_4418_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__0___boxed), 14, 7);
lean_closure_set(v___f_4418_, 0, v_fst_4389_);
lean_closure_set(v___f_4418_, 1, v_name_4390_);
lean_closure_set(v___f_4418_, 2, v_source_4391_);
lean_closure_set(v___f_4418_, 3, v_a_4417_);
lean_closure_set(v___f_4418_, 4, v_fst_4392_);
lean_closure_set(v___f_4418_, 5, v_value_4393_);
lean_closure_set(v___f_4418_, 6, v_type_4394_);
v___x_4419_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_a_4417_, v___f_4418_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_);
return v___x_4419_;
}
else
{
lean_object* v_a_4420_; lean_object* v___x_4422_; uint8_t v_isShared_4423_; uint8_t v_isSharedCheck_4427_; 
lean_dec_ref(v_type_4394_);
lean_dec_ref(v_value_4393_);
lean_dec(v_fst_4392_);
lean_dec(v_source_4391_);
lean_dec(v_name_4390_);
lean_dec_ref(v_fst_4389_);
v_a_4420_ = lean_ctor_get(v___x_4416_, 0);
v_isSharedCheck_4427_ = !lean_is_exclusive(v___x_4416_);
if (v_isSharedCheck_4427_ == 0)
{
v___x_4422_ = v___x_4416_;
v_isShared_4423_ = v_isSharedCheck_4427_;
goto v_resetjp_4421_;
}
else
{
lean_inc(v_a_4420_);
lean_dec(v___x_4416_);
v___x_4422_ = lean_box(0);
v_isShared_4423_ = v_isSharedCheck_4427_;
goto v_resetjp_4421_;
}
v_resetjp_4421_:
{
lean_object* v___x_4425_; 
if (v_isShared_4423_ == 0)
{
v___x_4425_ = v___x_4422_;
goto v_reusejp_4424_;
}
else
{
lean_object* v_reuseFailAlloc_4426_; 
v_reuseFailAlloc_4426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4426_, 0, v_a_4420_);
v___x_4425_ = v_reuseFailAlloc_4426_;
goto v_reusejp_4424_;
}
v_reusejp_4424_:
{
return v___x_4425_;
}
}
}
}
else
{
lean_object* v_a_4428_; lean_object* v___x_4430_; uint8_t v_isShared_4431_; uint8_t v_isSharedCheck_4435_; 
lean_dec(v_a_4407_);
lean_dec_ref(v_type_4394_);
lean_dec_ref(v_value_4393_);
lean_dec(v_fst_4392_);
lean_dec(v_source_4391_);
lean_dec(v_name_4390_);
lean_dec_ref(v_fst_4389_);
lean_dec(v_g_4387_);
v_a_4428_ = lean_ctor_get(v___x_4412_, 0);
v_isSharedCheck_4435_ = !lean_is_exclusive(v___x_4412_);
if (v_isSharedCheck_4435_ == 0)
{
v___x_4430_ = v___x_4412_;
v_isShared_4431_ = v_isSharedCheck_4435_;
goto v_resetjp_4429_;
}
else
{
lean_inc(v_a_4428_);
lean_dec(v___x_4412_);
v___x_4430_ = lean_box(0);
v_isShared_4431_ = v_isSharedCheck_4435_;
goto v_resetjp_4429_;
}
v_resetjp_4429_:
{
lean_object* v___x_4433_; 
if (v_isShared_4431_ == 0)
{
v___x_4433_ = v___x_4430_;
goto v_reusejp_4432_;
}
else
{
lean_object* v_reuseFailAlloc_4434_; 
v_reuseFailAlloc_4434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4434_, 0, v_a_4428_);
v___x_4433_ = v_reuseFailAlloc_4434_;
goto v_reusejp_4432_;
}
v_reusejp_4432_:
{
return v___x_4433_;
}
}
}
}
else
{
lean_object* v_a_4436_; lean_object* v___x_4438_; uint8_t v_isShared_4439_; uint8_t v_isSharedCheck_4443_; 
lean_dec_ref(v_type_4394_);
lean_dec_ref(v_value_4393_);
lean_dec(v_fst_4392_);
lean_dec(v_source_4391_);
lean_dec(v_name_4390_);
lean_dec_ref(v_fst_4389_);
lean_dec(v_g_4387_);
v_a_4436_ = lean_ctor_get(v___x_4406_, 0);
v_isSharedCheck_4443_ = !lean_is_exclusive(v___x_4406_);
if (v_isSharedCheck_4443_ == 0)
{
v___x_4438_ = v___x_4406_;
v_isShared_4439_ = v_isSharedCheck_4443_;
goto v_resetjp_4437_;
}
else
{
lean_inc(v_a_4436_);
lean_dec(v___x_4406_);
v___x_4438_ = lean_box(0);
v_isShared_4439_ = v_isSharedCheck_4443_;
goto v_resetjp_4437_;
}
v_resetjp_4437_:
{
lean_object* v___x_4441_; 
if (v_isShared_4439_ == 0)
{
v___x_4441_ = v___x_4438_;
goto v_reusejp_4440_;
}
else
{
lean_object* v_reuseFailAlloc_4442_; 
v_reuseFailAlloc_4442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4442_, 0, v_a_4436_);
v___x_4441_ = v_reuseFailAlloc_4442_;
goto v_reusejp_4440_;
}
v_reusejp_4440_:
{
return v___x_4441_;
}
}
}
}
else
{
lean_object* v_a_4444_; lean_object* v___x_4446_; uint8_t v_isShared_4447_; uint8_t v_isSharedCheck_4451_; 
lean_dec(v_a_4403_);
lean_dec_ref(v_type_4394_);
lean_dec_ref(v_value_4393_);
lean_dec(v_fst_4392_);
lean_dec(v_source_4391_);
lean_dec(v_name_4390_);
lean_dec_ref(v_fst_4389_);
lean_dec(v_g_4387_);
v_a_4444_ = lean_ctor_get(v___x_4404_, 0);
v_isSharedCheck_4451_ = !lean_is_exclusive(v___x_4404_);
if (v_isSharedCheck_4451_ == 0)
{
v___x_4446_ = v___x_4404_;
v_isShared_4447_ = v_isSharedCheck_4451_;
goto v_resetjp_4445_;
}
else
{
lean_inc(v_a_4444_);
lean_dec(v___x_4404_);
v___x_4446_ = lean_box(0);
v_isShared_4447_ = v_isSharedCheck_4451_;
goto v_resetjp_4445_;
}
v_resetjp_4445_:
{
lean_object* v___x_4449_; 
if (v_isShared_4447_ == 0)
{
v___x_4449_ = v___x_4446_;
goto v_reusejp_4448_;
}
else
{
lean_object* v_reuseFailAlloc_4450_; 
v_reuseFailAlloc_4450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4450_, 0, v_a_4444_);
v___x_4449_ = v_reuseFailAlloc_4450_;
goto v_reusejp_4448_;
}
v_reusejp_4448_:
{
return v___x_4449_;
}
}
}
}
else
{
lean_object* v_a_4452_; lean_object* v___x_4454_; uint8_t v_isShared_4455_; uint8_t v_isSharedCheck_4459_; 
lean_dec_ref(v_type_4394_);
lean_dec_ref(v_value_4393_);
lean_dec(v_fst_4392_);
lean_dec(v_source_4391_);
lean_dec(v_name_4390_);
lean_dec_ref(v_fst_4389_);
lean_dec(v_g_4387_);
v_a_4452_ = lean_ctor_get(v___x_4402_, 0);
v_isSharedCheck_4459_ = !lean_is_exclusive(v___x_4402_);
if (v_isSharedCheck_4459_ == 0)
{
v___x_4454_ = v___x_4402_;
v_isShared_4455_ = v_isSharedCheck_4459_;
goto v_resetjp_4453_;
}
else
{
lean_inc(v_a_4452_);
lean_dec(v___x_4402_);
v___x_4454_ = lean_box(0);
v_isShared_4455_ = v_isSharedCheck_4459_;
goto v_resetjp_4453_;
}
v_resetjp_4453_:
{
lean_object* v___x_4457_; 
if (v_isShared_4455_ == 0)
{
v___x_4457_ = v___x_4454_;
goto v_reusejp_4456_;
}
else
{
lean_object* v_reuseFailAlloc_4458_; 
v_reuseFailAlloc_4458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4458_, 0, v_a_4452_);
v___x_4457_ = v_reuseFailAlloc_4458_;
goto v_reusejp_4456_;
}
v_reusejp_4456_:
{
return v___x_4457_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1___boxed(lean_object* v_g_4460_, lean_object* v_snd_4461_, lean_object* v_fst_4462_, lean_object* v_name_4463_, lean_object* v_source_4464_, lean_object* v_fst_4465_, lean_object* v_value_4466_, lean_object* v_type_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_, lean_object* v___y_4470_, lean_object* v___y_4471_, lean_object* v___y_4472_, lean_object* v___y_4473_, lean_object* v___y_4474_){
_start:
{
lean_object* v_res_4475_; 
v_res_4475_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1(v_g_4460_, v_snd_4461_, v_fst_4462_, v_name_4463_, v_source_4464_, v_fst_4465_, v_value_4466_, v_type_4467_, v___y_4468_, v___y_4469_, v___y_4470_, v___y_4471_, v___y_4472_, v___y_4473_);
lean_dec(v___y_4473_);
lean_dec_ref(v___y_4472_);
lean_dec(v___y_4471_);
lean_dec_ref(v___y_4470_);
lean_dec(v___y_4469_);
lean_dec_ref(v___y_4468_);
lean_dec_ref(v_snd_4461_);
return v_res_4475_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize(lean_object* v_g_4476_, lean_object* v_hyp_4477_, lean_object* v_cfg_4478_, lean_object* v_a_4479_, lean_object* v_a_4480_, lean_object* v_a_4481_, lean_object* v_a_4482_, lean_object* v_a_4483_, lean_object* v_a_4484_){
_start:
{
lean_object* v___x_4486_; 
v___x_4486_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_prepareSkolemize(v_cfg_4478_, v_hyp_4477_, v_a_4479_, v_a_4480_, v_a_4481_, v_a_4482_, v_a_4483_, v_a_4484_);
if (lean_obj_tag(v___x_4486_) == 0)
{
lean_object* v_a_4487_; lean_object* v_name_4488_; lean_object* v_type_4489_; lean_object* v_value_4490_; lean_object* v_source_4491_; lean_object* v___x_4492_; 
v_a_4487_ = lean_ctor_get(v___x_4486_, 0);
lean_inc(v_a_4487_);
lean_dec_ref_known(v___x_4486_, 1);
v_name_4488_ = lean_ctor_get(v_a_4487_, 0);
lean_inc(v_name_4488_);
v_type_4489_ = lean_ctor_get(v_a_4487_, 1);
lean_inc_ref_n(v_type_4489_, 2);
v_value_4490_ = lean_ctor_get(v_a_4487_, 2);
lean_inc_ref(v_value_4490_);
v_source_4491_ = lean_ctor_get(v_a_4487_, 3);
lean_inc(v_source_4491_);
lean_dec(v_a_4487_);
v___x_4492_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns(v_type_4489_, v_a_4479_, v_a_4480_, v_a_4481_, v_a_4482_, v_a_4483_, v_a_4484_);
if (lean_obj_tag(v___x_4492_) == 0)
{
lean_object* v_a_4493_; lean_object* v_snd_4494_; lean_object* v_snd_4495_; lean_object* v_fst_4496_; lean_object* v_fst_4497_; lean_object* v_skFnDecls_4498_; lean_object* v_skHypDecls_4499_; lean_object* v___f_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; lean_object* v___x_4503_; lean_object* v___x_4504_; 
v_a_4493_ = lean_ctor_get(v___x_4492_, 0);
lean_inc(v_a_4493_);
lean_dec_ref_known(v___x_4492_, 1);
v_snd_4494_ = lean_ctor_get(v_a_4493_, 1);
lean_inc(v_snd_4494_);
v_snd_4495_ = lean_ctor_get(v_snd_4494_, 1);
lean_inc(v_snd_4495_);
v_fst_4496_ = lean_ctor_get(v_a_4493_, 0);
lean_inc(v_fst_4496_);
lean_dec(v_a_4493_);
v_fst_4497_ = lean_ctor_get(v_snd_4494_, 0);
lean_inc(v_fst_4497_);
lean_dec(v_snd_4494_);
v_skFnDecls_4498_ = lean_ctor_get(v_snd_4495_, 0);
lean_inc_ref(v_skFnDecls_4498_);
v_skHypDecls_4499_ = lean_ctor_get(v_snd_4495_, 2);
lean_inc_ref(v_skHypDecls_4499_);
lean_inc(v_g_4476_);
v___f_4500_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___lam__1___boxed), 15, 8);
lean_closure_set(v___f_4500_, 0, v_g_4476_);
lean_closure_set(v___f_4500_, 1, v_snd_4495_);
lean_closure_set(v___f_4500_, 2, v_fst_4496_);
lean_closure_set(v___f_4500_, 3, v_name_4488_);
lean_closure_set(v___f_4500_, 4, v_source_4491_);
lean_closure_set(v___f_4500_, 5, v_fst_4497_);
lean_closure_set(v___f_4500_, 6, v_value_4490_);
lean_closure_set(v___f_4500_, 7, v_type_4489_);
v___x_4501_ = l_Array_append___redArg(v_skFnDecls_4498_, v_skHypDecls_4499_);
lean_dec_ref(v_skHypDecls_4499_);
v___x_4502_ = lean_array_to_list(v___x_4501_);
v___x_4503_ = lean_alloc_closure((void*)(l_Lean_Meta_withExistingLocalDecls___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__2___boxed), 10, 3);
lean_closure_set(v___x_4503_, 0, lean_box(0));
lean_closure_set(v___x_4503_, 1, v___x_4502_);
lean_closure_set(v___x_4503_, 2, v___f_4500_);
v___x_4504_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty_spec__8___redArg(v_g_4476_, v___x_4503_, v_a_4479_, v_a_4480_, v_a_4481_, v_a_4482_, v_a_4483_, v_a_4484_);
return v___x_4504_;
}
else
{
lean_object* v_a_4505_; lean_object* v___x_4507_; uint8_t v_isShared_4508_; uint8_t v_isSharedCheck_4512_; 
lean_dec(v_source_4491_);
lean_dec_ref(v_value_4490_);
lean_dec_ref(v_type_4489_);
lean_dec(v_name_4488_);
lean_dec(v_g_4476_);
v_a_4505_ = lean_ctor_get(v___x_4492_, 0);
v_isSharedCheck_4512_ = !lean_is_exclusive(v___x_4492_);
if (v_isSharedCheck_4512_ == 0)
{
v___x_4507_ = v___x_4492_;
v_isShared_4508_ = v_isSharedCheck_4512_;
goto v_resetjp_4506_;
}
else
{
lean_inc(v_a_4505_);
lean_dec(v___x_4492_);
v___x_4507_ = lean_box(0);
v_isShared_4508_ = v_isSharedCheck_4512_;
goto v_resetjp_4506_;
}
v_resetjp_4506_:
{
lean_object* v___x_4510_; 
if (v_isShared_4508_ == 0)
{
v___x_4510_ = v___x_4507_;
goto v_reusejp_4509_;
}
else
{
lean_object* v_reuseFailAlloc_4511_; 
v_reuseFailAlloc_4511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4511_, 0, v_a_4505_);
v___x_4510_ = v_reuseFailAlloc_4511_;
goto v_reusejp_4509_;
}
v_reusejp_4509_:
{
return v___x_4510_;
}
}
}
}
else
{
lean_object* v_a_4513_; lean_object* v___x_4515_; uint8_t v_isShared_4516_; uint8_t v_isSharedCheck_4520_; 
lean_dec(v_g_4476_);
v_a_4513_ = lean_ctor_get(v___x_4486_, 0);
v_isSharedCheck_4520_ = !lean_is_exclusive(v___x_4486_);
if (v_isSharedCheck_4520_ == 0)
{
v___x_4515_ = v___x_4486_;
v_isShared_4516_ = v_isSharedCheck_4520_;
goto v_resetjp_4514_;
}
else
{
lean_inc(v_a_4513_);
lean_dec(v___x_4486_);
v___x_4515_ = lean_box(0);
v_isShared_4516_ = v_isSharedCheck_4520_;
goto v_resetjp_4514_;
}
v_resetjp_4514_:
{
lean_object* v___x_4518_; 
if (v_isShared_4516_ == 0)
{
v___x_4518_ = v___x_4515_;
goto v_reusejp_4517_;
}
else
{
lean_object* v_reuseFailAlloc_4519_; 
v_reuseFailAlloc_4519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4519_, 0, v_a_4513_);
v___x_4518_ = v_reuseFailAlloc_4519_;
goto v_reusejp_4517_;
}
v_reusejp_4517_:
{
return v___x_4518_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize___boxed(lean_object* v_g_4521_, lean_object* v_hyp_4522_, lean_object* v_cfg_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_, lean_object* v_a_4527_, lean_object* v_a_4528_, lean_object* v_a_4529_, lean_object* v_a_4530_){
_start:
{
lean_object* v_res_4531_; 
v_res_4531_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize(v_g_4521_, v_hyp_4522_, v_cfg_4523_, v_a_4524_, v_a_4525_, v_a_4526_, v_a_4527_, v_a_4528_, v_a_4529_);
lean_dec(v_a_4529_);
lean_dec_ref(v_a_4528_);
lean_dec(v_a_4527_);
lean_dec_ref(v_a_4526_);
lean_dec(v_a_4525_);
lean_dec_ref(v_a_4524_);
lean_dec_ref(v_cfg_4523_);
return v_res_4531_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0(lean_object* v_as_4532_, size_t v_sz_4533_, size_t v_i_4534_, lean_object* v_b_4535_, lean_object* v___y_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_){
_start:
{
lean_object* v___x_4543_; 
v___x_4543_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___redArg(v_as_4532_, v_sz_4533_, v_i_4534_, v_b_4535_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_);
return v___x_4543_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0___boxed(lean_object* v_as_4544_, lean_object* v_sz_4545_, lean_object* v_i_4546_, lean_object* v_b_4547_, lean_object* v___y_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_){
_start:
{
size_t v_sz_boxed_4555_; size_t v_i_boxed_4556_; lean_object* v_res_4557_; 
v_sz_boxed_4555_ = lean_unbox_usize(v_sz_4545_);
lean_dec(v_sz_4545_);
v_i_boxed_4556_ = lean_unbox_usize(v_i_4546_);
lean_dec(v_i_4546_);
v_res_4557_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__0(v_as_4544_, v_sz_boxed_4555_, v_i_boxed_4556_, v_b_4547_, v___y_4548_, v___y_4549_, v___y_4550_, v___y_4551_, v___y_4552_, v___y_4553_);
lean_dec(v___y_4553_);
lean_dec_ref(v___y_4552_);
lean_dec(v___y_4551_);
lean_dec_ref(v___y_4550_);
lean_dec(v___y_4549_);
lean_dec_ref(v___y_4548_);
lean_dec_ref(v_as_4544_);
return v_res_4557_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1(lean_object* v_mvarId_4558_, lean_object* v_val_4559_, lean_object* v___y_4560_, lean_object* v___y_4561_, lean_object* v___y_4562_, lean_object* v___y_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_){
_start:
{
lean_object* v___x_4567_; 
v___x_4567_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___redArg(v_mvarId_4558_, v_val_4559_, v___y_4563_);
return v___x_4567_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1___boxed(lean_object* v_mvarId_4568_, lean_object* v_val_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_){
_start:
{
lean_object* v_res_4577_; 
v_res_4577_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1(v_mvarId_4568_, v_val_4569_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_, v___y_4574_, v___y_4575_);
lean_dec(v___y_4575_);
lean_dec_ref(v___y_4574_);
lean_dec(v___y_4573_);
lean_dec_ref(v___y_4572_);
lean_dec(v___y_4571_);
lean_dec_ref(v___y_4570_);
return v_res_4577_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1(lean_object* v_00_u03b2_4578_, lean_object* v_x_4579_, lean_object* v_x_4580_, lean_object* v_x_4581_){
_start:
{
lean_object* v___x_4582_; 
v___x_4582_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1___redArg(v_x_4579_, v_x_4580_, v_x_4581_);
return v___x_4582_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_4583_, lean_object* v_x_4584_, size_t v_x_4585_, size_t v_x_4586_, lean_object* v_x_4587_, lean_object* v_x_4588_){
_start:
{
lean_object* v___x_4589_; 
v___x_4589_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___redArg(v_x_4584_, v_x_4585_, v_x_4586_, v_x_4587_, v_x_4588_);
return v___x_4589_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_4590_, lean_object* v_x_4591_, lean_object* v_x_4592_, lean_object* v_x_4593_, lean_object* v_x_4594_, lean_object* v_x_4595_){
_start:
{
size_t v_x_9921__boxed_4596_; size_t v_x_9922__boxed_4597_; lean_object* v_res_4598_; 
v_x_9921__boxed_4596_ = lean_unbox_usize(v_x_4592_);
lean_dec(v_x_4592_);
v_x_9922__boxed_4597_ = lean_unbox_usize(v_x_4593_);
lean_dec(v_x_4593_);
v_res_4598_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3(v_00_u03b2_4590_, v_x_4591_, v_x_9921__boxed_4596_, v_x_9922__boxed_4597_, v_x_4594_, v_x_4595_);
return v_res_4598_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_4599_, lean_object* v_n_4600_, lean_object* v_k_4601_, lean_object* v_v_4602_){
_start:
{
lean_object* v___x_4603_; 
v___x_4603_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4___redArg(v_n_4600_, v_k_4601_, v_v_4602_);
return v___x_4603_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_4604_, size_t v_depth_4605_, lean_object* v_keys_4606_, lean_object* v_vals_4607_, lean_object* v_heq_4608_, lean_object* v_i_4609_, lean_object* v_entries_4610_){
_start:
{
lean_object* v___x_4611_; 
v___x_4611_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_4605_, v_keys_4606_, v_vals_4607_, v_i_4609_, v_entries_4610_);
return v___x_4611_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b2_4612_, lean_object* v_depth_4613_, lean_object* v_keys_4614_, lean_object* v_vals_4615_, lean_object* v_heq_4616_, lean_object* v_i_4617_, lean_object* v_entries_4618_){
_start:
{
size_t v_depth_boxed_4619_; lean_object* v_res_4620_; 
v_depth_boxed_4619_ = lean_unbox_usize(v_depth_4613_);
lean_dec(v_depth_4613_);
v_res_4620_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__5(v_00_u03b2_4612_, v_depth_boxed_4619_, v_keys_4614_, v_vals_4615_, v_heq_4616_, v_i_4617_, v_entries_4618_);
lean_dec_ref(v_vals_4615_);
lean_dec_ref(v_keys_4614_);
return v_res_4620_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_4621_, lean_object* v_x_4622_, lean_object* v_x_4623_, lean_object* v_x_4624_, lean_object* v_x_4625_){
_start:
{
lean_object* v___x_4626_; 
v___x_4626_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_x_4622_, v_x_4623_, v_x_4624_, v_x_4625_);
return v___x_4626_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0(lean_object* v_x_4627_, lean_object* v___y_4628_, lean_object* v___y_4629_, lean_object* v___y_4630_, lean_object* v___y_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_, lean_object* v___y_4634_, lean_object* v___y_4635_, lean_object* v___y_4636_){
_start:
{
lean_object* v___x_4638_; 
lean_inc(v___y_4632_);
lean_inc_ref(v___y_4631_);
lean_inc(v___y_4630_);
lean_inc_ref(v___y_4629_);
lean_inc(v___y_4628_);
v___x_4638_ = lean_apply_10(v_x_4627_, v___y_4628_, v___y_4629_, v___y_4630_, v___y_4631_, v___y_4632_, v___y_4633_, v___y_4634_, v___y_4635_, v___y_4636_, lean_box(0));
return v___x_4638_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0___boxed(lean_object* v_x_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_, lean_object* v___y_4648_, lean_object* v___y_4649_){
_start:
{
lean_object* v_res_4650_; 
v_res_4650_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0(v_x_4639_, v___y_4640_, v___y_4641_, v___y_4642_, v___y_4643_, v___y_4644_, v___y_4645_, v___y_4646_, v___y_4647_, v___y_4648_);
lean_dec(v___y_4644_);
lean_dec_ref(v___y_4643_);
lean_dec(v___y_4642_);
lean_dec_ref(v___y_4641_);
lean_dec(v___y_4640_);
return v_res_4650_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(lean_object* v_mvarId_4651_, lean_object* v_x_4652_, lean_object* v___y_4653_, lean_object* v___y_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_, lean_object* v___y_4661_){
_start:
{
lean_object* v___f_4663_; lean_object* v___x_4664_; 
lean_inc(v___y_4657_);
lean_inc_ref(v___y_4656_);
lean_inc(v___y_4655_);
lean_inc_ref(v___y_4654_);
lean_inc(v___y_4653_);
v___f_4663_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_4663_, 0, v_x_4652_);
lean_closure_set(v___f_4663_, 1, v___y_4653_);
lean_closure_set(v___f_4663_, 2, v___y_4654_);
lean_closure_set(v___f_4663_, 3, v___y_4655_);
lean_closure_set(v___f_4663_, 4, v___y_4656_);
lean_closure_set(v___f_4663_, 5, v___y_4657_);
v___x_4664_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_4651_, v___f_4663_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_);
if (lean_obj_tag(v___x_4664_) == 0)
{
return v___x_4664_;
}
else
{
lean_object* v_a_4665_; lean_object* v___x_4667_; uint8_t v_isShared_4668_; uint8_t v_isSharedCheck_4672_; 
v_a_4665_ = lean_ctor_get(v___x_4664_, 0);
v_isSharedCheck_4672_ = !lean_is_exclusive(v___x_4664_);
if (v_isSharedCheck_4672_ == 0)
{
v___x_4667_ = v___x_4664_;
v_isShared_4668_ = v_isSharedCheck_4672_;
goto v_resetjp_4666_;
}
else
{
lean_inc(v_a_4665_);
lean_dec(v___x_4664_);
v___x_4667_ = lean_box(0);
v_isShared_4668_ = v_isSharedCheck_4672_;
goto v_resetjp_4666_;
}
v_resetjp_4666_:
{
lean_object* v___x_4670_; 
if (v_isShared_4668_ == 0)
{
v___x_4670_ = v___x_4667_;
goto v_reusejp_4669_;
}
else
{
lean_object* v_reuseFailAlloc_4671_; 
v_reuseFailAlloc_4671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4671_, 0, v_a_4665_);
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
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg___boxed(lean_object* v_mvarId_4673_, lean_object* v_x_4674_, lean_object* v___y_4675_, lean_object* v___y_4676_, lean_object* v___y_4677_, lean_object* v___y_4678_, lean_object* v___y_4679_, lean_object* v___y_4680_, lean_object* v___y_4681_, lean_object* v___y_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_){
_start:
{
lean_object* v_res_4685_; 
v_res_4685_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_mvarId_4673_, v_x_4674_, v___y_4675_, v___y_4676_, v___y_4677_, v___y_4678_, v___y_4679_, v___y_4680_, v___y_4681_, v___y_4682_, v___y_4683_);
lean_dec(v___y_4683_);
lean_dec_ref(v___y_4682_);
lean_dec(v___y_4681_);
lean_dec_ref(v___y_4680_);
lean_dec(v___y_4679_);
lean_dec_ref(v___y_4678_);
lean_dec(v___y_4677_);
lean_dec_ref(v___y_4676_);
lean_dec(v___y_4675_);
return v_res_4685_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0(lean_object* v_00_u03b1_4686_, lean_object* v_mvarId_4687_, lean_object* v_x_4688_, lean_object* v___y_4689_, lean_object* v___y_4690_, lean_object* v___y_4691_, lean_object* v___y_4692_, lean_object* v___y_4693_, lean_object* v___y_4694_, lean_object* v___y_4695_, lean_object* v___y_4696_, lean_object* v___y_4697_){
_start:
{
lean_object* v___x_4699_; 
v___x_4699_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_mvarId_4687_, v_x_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_, v___y_4696_, v___y_4697_);
return v___x_4699_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___boxed(lean_object* v_00_u03b1_4700_, lean_object* v_mvarId_4701_, lean_object* v_x_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_, lean_object* v___y_4709_, lean_object* v___y_4710_, lean_object* v___y_4711_, lean_object* v___y_4712_){
_start:
{
lean_object* v_res_4713_; 
v_res_4713_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0(v_00_u03b1_4700_, v_mvarId_4701_, v_x_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_, v___y_4709_, v___y_4710_, v___y_4711_);
lean_dec(v___y_4711_);
lean_dec_ref(v___y_4710_);
lean_dec(v___y_4709_);
lean_dec_ref(v___y_4708_);
lean_dec(v___y_4707_);
lean_dec_ref(v___y_4706_);
lean_dec(v___y_4705_);
lean_dec_ref(v___y_4704_);
lean_dec(v___y_4703_);
return v_res_4713_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(lean_object* v_mvarId_4714_, lean_object* v_x_4715_, lean_object* v___y_4716_, lean_object* v___y_4717_, lean_object* v___y_4718_, lean_object* v___y_4719_){
_start:
{
lean_object* v___x_4721_; 
v___x_4721_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_4714_, v_x_4715_, v___y_4716_, v___y_4717_, v___y_4718_, v___y_4719_);
if (lean_obj_tag(v___x_4721_) == 0)
{
lean_object* v_a_4722_; lean_object* v___x_4724_; uint8_t v_isShared_4725_; uint8_t v_isSharedCheck_4729_; 
v_a_4722_ = lean_ctor_get(v___x_4721_, 0);
v_isSharedCheck_4729_ = !lean_is_exclusive(v___x_4721_);
if (v_isSharedCheck_4729_ == 0)
{
v___x_4724_ = v___x_4721_;
v_isShared_4725_ = v_isSharedCheck_4729_;
goto v_resetjp_4723_;
}
else
{
lean_inc(v_a_4722_);
lean_dec(v___x_4721_);
v___x_4724_ = lean_box(0);
v_isShared_4725_ = v_isSharedCheck_4729_;
goto v_resetjp_4723_;
}
v_resetjp_4723_:
{
lean_object* v___x_4727_; 
if (v_isShared_4725_ == 0)
{
v___x_4727_ = v___x_4724_;
goto v_reusejp_4726_;
}
else
{
lean_object* v_reuseFailAlloc_4728_; 
v_reuseFailAlloc_4728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4728_, 0, v_a_4722_);
v___x_4727_ = v_reuseFailAlloc_4728_;
goto v_reusejp_4726_;
}
v_reusejp_4726_:
{
return v___x_4727_;
}
}
}
else
{
lean_object* v_a_4730_; lean_object* v___x_4732_; uint8_t v_isShared_4733_; uint8_t v_isSharedCheck_4737_; 
v_a_4730_ = lean_ctor_get(v___x_4721_, 0);
v_isSharedCheck_4737_ = !lean_is_exclusive(v___x_4721_);
if (v_isSharedCheck_4737_ == 0)
{
v___x_4732_ = v___x_4721_;
v_isShared_4733_ = v_isSharedCheck_4737_;
goto v_resetjp_4731_;
}
else
{
lean_inc(v_a_4730_);
lean_dec(v___x_4721_);
v___x_4732_ = lean_box(0);
v_isShared_4733_ = v_isSharedCheck_4737_;
goto v_resetjp_4731_;
}
v_resetjp_4731_:
{
lean_object* v___x_4735_; 
if (v_isShared_4733_ == 0)
{
v___x_4735_ = v___x_4732_;
goto v_reusejp_4734_;
}
else
{
lean_object* v_reuseFailAlloc_4736_; 
v_reuseFailAlloc_4736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4736_, 0, v_a_4730_);
v___x_4735_ = v_reuseFailAlloc_4736_;
goto v_reusejp_4734_;
}
v_reusejp_4734_:
{
return v___x_4735_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg___boxed(lean_object* v_mvarId_4738_, lean_object* v_x_4739_, lean_object* v___y_4740_, lean_object* v___y_4741_, lean_object* v___y_4742_, lean_object* v___y_4743_, lean_object* v___y_4744_){
_start:
{
lean_object* v_res_4745_; 
v_res_4745_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(v_mvarId_4738_, v_x_4739_, v___y_4740_, v___y_4741_, v___y_4742_, v___y_4743_);
lean_dec(v___y_4743_);
lean_dec_ref(v___y_4742_);
lean_dec(v___y_4741_);
lean_dec_ref(v___y_4740_);
return v_res_4745_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2(lean_object* v_00_u03b1_4746_, lean_object* v_mvarId_4747_, lean_object* v_x_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_){
_start:
{
lean_object* v___x_4754_; 
v___x_4754_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(v_mvarId_4747_, v_x_4748_, v___y_4749_, v___y_4750_, v___y_4751_, v___y_4752_);
return v___x_4754_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___boxed(lean_object* v_00_u03b1_4755_, lean_object* v_mvarId_4756_, lean_object* v_x_4757_, lean_object* v___y_4758_, lean_object* v___y_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_, lean_object* v___y_4762_){
_start:
{
lean_object* v_res_4763_; 
v_res_4763_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2(v_00_u03b1_4755_, v_mvarId_4756_, v_x_4757_, v___y_4758_, v___y_4759_, v___y_4760_, v___y_4761_);
lean_dec(v___y_4761_);
lean_dec_ref(v___y_4760_);
lean_dec(v___y_4759_);
lean_dec_ref(v___y_4758_);
return v_res_4763_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2(lean_object* v_snd_4764_, lean_object* v_a_4765_, lean_object* v_cfg_4766_, lean_object* v___y_4767_, lean_object* v___y_4768_, lean_object* v___y_4769_, lean_object* v___y_4770_, lean_object* v___y_4771_, lean_object* v___y_4772_, lean_object* v___y_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_){
_start:
{
lean_object* v___x_4777_; 
v___x_4777_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_skolemize(v_snd_4764_, v_a_4765_, v_cfg_4766_, v___y_4770_, v___y_4771_, v___y_4772_, v___y_4773_, v___y_4774_, v___y_4775_);
return v___x_4777_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2___boxed(lean_object* v_snd_4778_, lean_object* v_a_4779_, lean_object* v_cfg_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_, lean_object* v___y_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_, lean_object* v___y_4790_){
_start:
{
lean_object* v_res_4791_; 
v_res_4791_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2(v_snd_4778_, v_a_4779_, v_cfg_4780_, v___y_4781_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_, v___y_4786_, v___y_4787_, v___y_4788_, v___y_4789_);
lean_dec(v___y_4789_);
lean_dec_ref(v___y_4788_);
lean_dec(v___y_4787_);
lean_dec_ref(v___y_4786_);
lean_dec(v___y_4785_);
lean_dec_ref(v___y_4784_);
lean_dec(v___y_4783_);
lean_dec_ref(v___y_4782_);
lean_dec(v___y_4781_);
lean_dec_ref(v_cfg_4780_);
return v_res_4791_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0(lean_object* v_e_4792_){
_start:
{
lean_object* v___x_4793_; uint8_t v___x_4794_; 
v___x_4793_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_extractSkolemFns_go___closed__1));
v___x_4794_ = l_Lean_Expr_isConstOf(v_e_4792_, v___x_4793_);
return v___x_4794_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0___boxed(lean_object* v_e_4795_){
_start:
{
uint8_t v_res_4796_; lean_object* v_r_4797_; 
v_res_4796_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__0(v_e_4795_);
lean_dec_ref(v_e_4795_);
v_r_4797_ = lean_box(v_res_4796_);
return v_r_4797_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1(lean_object* v_hyp_4798_, lean_object* v_cfg_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_, lean_object* v___y_4804_, lean_object* v___y_4805_, lean_object* v___y_4806_, lean_object* v___y_4807_, lean_object* v___y_4808_){
_start:
{
lean_object* v___x_4810_; 
v___x_4810_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_prenexForall(v_hyp_4798_, v_cfg_4799_, v___y_4803_, v___y_4804_, v___y_4805_, v___y_4806_, v___y_4807_, v___y_4808_);
return v___x_4810_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1___boxed(lean_object* v_hyp_4811_, lean_object* v_cfg_4812_, lean_object* v___y_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_, lean_object* v___y_4816_, lean_object* v___y_4817_, lean_object* v___y_4818_, lean_object* v___y_4819_, lean_object* v___y_4820_, lean_object* v___y_4821_, lean_object* v___y_4822_){
_start:
{
lean_object* v_res_4823_; 
v_res_4823_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1(v_hyp_4811_, v_cfg_4812_, v___y_4813_, v___y_4814_, v___y_4815_, v___y_4816_, v___y_4817_, v___y_4818_, v___y_4819_, v___y_4820_, v___y_4821_);
lean_dec(v___y_4821_);
lean_dec_ref(v___y_4820_);
lean_dec(v___y_4819_);
lean_dec_ref(v___y_4818_);
lean_dec(v___y_4817_);
lean_dec_ref(v___y_4816_);
lean_dec(v___y_4815_);
lean_dec_ref(v___y_4814_);
lean_dec(v___y_4813_);
lean_dec_ref(v_cfg_4812_);
return v_res_4823_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1(lean_object* v_cfg_4825_, lean_object* v_as_4826_, size_t v_sz_4827_, size_t v_i_4828_, lean_object* v_b_4829_, lean_object* v___y_4830_, lean_object* v___y_4831_, lean_object* v___y_4832_, lean_object* v___y_4833_, lean_object* v___y_4834_, lean_object* v___y_4835_, lean_object* v___y_4836_, lean_object* v___y_4837_, lean_object* v___y_4838_){
_start:
{
uint8_t v___x_4840_; 
v___x_4840_ = lean_usize_dec_lt(v_i_4828_, v_sz_4827_);
if (v___x_4840_ == 0)
{
lean_object* v___x_4841_; 
lean_dec_ref(v_cfg_4825_);
v___x_4841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4841_, 0, v_b_4829_);
return v___x_4841_;
}
else
{
lean_object* v_fst_4842_; lean_object* v_snd_4843_; lean_object* v___x_4845_; uint8_t v_isShared_4846_; uint8_t v_isSharedCheck_4894_; 
v_fst_4842_ = lean_ctor_get(v_b_4829_, 0);
v_snd_4843_ = lean_ctor_get(v_b_4829_, 1);
v_isSharedCheck_4894_ = !lean_is_exclusive(v_b_4829_);
if (v_isSharedCheck_4894_ == 0)
{
v___x_4845_ = v_b_4829_;
v_isShared_4846_ = v_isSharedCheck_4894_;
goto v_resetjp_4844_;
}
else
{
lean_inc(v_snd_4843_);
lean_inc(v_fst_4842_);
lean_dec(v_b_4829_);
v___x_4845_ = lean_box(0);
v_isShared_4846_ = v_isSharedCheck_4894_;
goto v_resetjp_4844_;
}
v_resetjp_4844_:
{
lean_object* v_g_4848_; lean_object* v_hyp_4849_; lean_object* v___y_4850_; lean_object* v___y_4851_; lean_object* v___y_4852_; lean_object* v___y_4853_; lean_object* v___y_4854_; lean_object* v___y_4855_; lean_object* v___y_4856_; lean_object* v___y_4857_; lean_object* v___y_4858_; lean_object* v_a_4877_; lean_object* v_type_4878_; lean_object* v___f_4879_; lean_object* v___x_4880_; 
v_a_4877_ = lean_array_uget_borrowed(v_as_4826_, v_i_4828_);
v_type_4878_ = lean_ctor_get(v_a_4877_, 1);
v___f_4879_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___closed__0));
v___x_4880_ = lean_find_expr(v___f_4879_, v_type_4878_);
if (lean_obj_tag(v___x_4880_) == 0)
{
lean_inc(v_a_4877_);
v_g_4848_ = v_snd_4843_;
v_hyp_4849_ = v_a_4877_;
v___y_4850_ = v___y_4830_;
v___y_4851_ = v___y_4831_;
v___y_4852_ = v___y_4832_;
v___y_4853_ = v___y_4833_;
v___y_4854_ = v___y_4834_;
v___y_4855_ = v___y_4835_;
v___y_4856_ = v___y_4836_;
v___y_4857_ = v___y_4837_;
v___y_4858_ = v___y_4838_;
goto v___jp_4847_;
}
else
{
lean_object* v___f_4881_; lean_object* v___x_4882_; 
lean_dec_ref_known(v___x_4880_, 1);
lean_inc_ref(v_cfg_4825_);
lean_inc(v_a_4877_);
lean_inc(v_snd_4843_);
v___f_4881_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__2___boxed), 13, 3);
lean_closure_set(v___f_4881_, 0, v_snd_4843_);
lean_closure_set(v___f_4881_, 1, v_a_4877_);
lean_closure_set(v___f_4881_, 2, v_cfg_4825_);
v___x_4882_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_snd_4843_, v___f_4881_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_, v___y_4834_, v___y_4835_, v___y_4836_, v___y_4837_, v___y_4838_);
if (lean_obj_tag(v___x_4882_) == 0)
{
lean_object* v_a_4883_; lean_object* v_fst_4884_; lean_object* v_snd_4885_; 
v_a_4883_ = lean_ctor_get(v___x_4882_, 0);
lean_inc(v_a_4883_);
lean_dec_ref_known(v___x_4882_, 1);
v_fst_4884_ = lean_ctor_get(v_a_4883_, 0);
lean_inc(v_fst_4884_);
v_snd_4885_ = lean_ctor_get(v_a_4883_, 1);
lean_inc(v_snd_4885_);
lean_dec(v_a_4883_);
v_g_4848_ = v_fst_4884_;
v_hyp_4849_ = v_snd_4885_;
v___y_4850_ = v___y_4830_;
v___y_4851_ = v___y_4831_;
v___y_4852_ = v___y_4832_;
v___y_4853_ = v___y_4833_;
v___y_4854_ = v___y_4834_;
v___y_4855_ = v___y_4835_;
v___y_4856_ = v___y_4836_;
v___y_4857_ = v___y_4837_;
v___y_4858_ = v___y_4838_;
goto v___jp_4847_;
}
else
{
lean_object* v_a_4886_; lean_object* v___x_4888_; uint8_t v_isShared_4889_; uint8_t v_isSharedCheck_4893_; 
lean_del_object(v___x_4845_);
lean_dec(v_fst_4842_);
lean_dec_ref(v_cfg_4825_);
v_a_4886_ = lean_ctor_get(v___x_4882_, 0);
v_isSharedCheck_4893_ = !lean_is_exclusive(v___x_4882_);
if (v_isSharedCheck_4893_ == 0)
{
v___x_4888_ = v___x_4882_;
v_isShared_4889_ = v_isSharedCheck_4893_;
goto v_resetjp_4887_;
}
else
{
lean_inc(v_a_4886_);
lean_dec(v___x_4882_);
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
v___jp_4847_:
{
lean_object* v___f_4859_; lean_object* v___x_4860_; 
lean_inc_ref(v_cfg_4825_);
v___f_4859_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___lam__1___boxed), 12, 2);
lean_closure_set(v___f_4859_, 0, v_hyp_4849_);
lean_closure_set(v___f_4859_, 1, v_cfg_4825_);
lean_inc(v_g_4848_);
v___x_4860_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_g_4848_, v___f_4859_, v___y_4850_, v___y_4851_, v___y_4852_, v___y_4853_, v___y_4854_, v___y_4855_, v___y_4856_, v___y_4857_, v___y_4858_);
if (lean_obj_tag(v___x_4860_) == 0)
{
lean_object* v_a_4861_; lean_object* v___x_4862_; lean_object* v___x_4864_; 
v_a_4861_ = lean_ctor_get(v___x_4860_, 0);
lean_inc(v_a_4861_);
lean_dec_ref_known(v___x_4860_, 1);
v___x_4862_ = lean_array_push(v_fst_4842_, v_a_4861_);
if (v_isShared_4846_ == 0)
{
lean_ctor_set(v___x_4845_, 1, v_g_4848_);
lean_ctor_set(v___x_4845_, 0, v___x_4862_);
v___x_4864_ = v___x_4845_;
goto v_reusejp_4863_;
}
else
{
lean_object* v_reuseFailAlloc_4868_; 
v_reuseFailAlloc_4868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4868_, 0, v___x_4862_);
lean_ctor_set(v_reuseFailAlloc_4868_, 1, v_g_4848_);
v___x_4864_ = v_reuseFailAlloc_4868_;
goto v_reusejp_4863_;
}
v_reusejp_4863_:
{
size_t v___x_4865_; size_t v___x_4866_; 
v___x_4865_ = ((size_t)1ULL);
v___x_4866_ = lean_usize_add(v_i_4828_, v___x_4865_);
v_i_4828_ = v___x_4866_;
v_b_4829_ = v___x_4864_;
goto _start;
}
}
else
{
lean_object* v_a_4869_; lean_object* v___x_4871_; uint8_t v_isShared_4872_; uint8_t v_isSharedCheck_4876_; 
lean_dec(v_g_4848_);
lean_del_object(v___x_4845_);
lean_dec(v_fst_4842_);
lean_dec_ref(v_cfg_4825_);
v_a_4869_ = lean_ctor_get(v___x_4860_, 0);
v_isSharedCheck_4876_ = !lean_is_exclusive(v___x_4860_);
if (v_isSharedCheck_4876_ == 0)
{
v___x_4871_ = v___x_4860_;
v_isShared_4872_ = v_isSharedCheck_4876_;
goto v_resetjp_4870_;
}
else
{
lean_inc(v_a_4869_);
lean_dec(v___x_4860_);
v___x_4871_ = lean_box(0);
v_isShared_4872_ = v_isSharedCheck_4876_;
goto v_resetjp_4870_;
}
v_resetjp_4870_:
{
lean_object* v___x_4874_; 
if (v_isShared_4872_ == 0)
{
v___x_4874_ = v___x_4871_;
goto v_reusejp_4873_;
}
else
{
lean_object* v_reuseFailAlloc_4875_; 
v_reuseFailAlloc_4875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4875_, 0, v_a_4869_);
v___x_4874_ = v_reuseFailAlloc_4875_;
goto v_reusejp_4873_;
}
v_reusejp_4873_:
{
return v___x_4874_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1___boxed(lean_object* v_cfg_4895_, lean_object* v_as_4896_, lean_object* v_sz_4897_, lean_object* v_i_4898_, lean_object* v_b_4899_, lean_object* v___y_4900_, lean_object* v___y_4901_, lean_object* v___y_4902_, lean_object* v___y_4903_, lean_object* v___y_4904_, lean_object* v___y_4905_, lean_object* v___y_4906_, lean_object* v___y_4907_, lean_object* v___y_4908_, lean_object* v___y_4909_){
_start:
{
size_t v_sz_boxed_4910_; size_t v_i_boxed_4911_; lean_object* v_res_4912_; 
v_sz_boxed_4910_ = lean_unbox_usize(v_sz_4897_);
lean_dec(v_sz_4897_);
v_i_boxed_4911_ = lean_unbox_usize(v_i_4898_);
lean_dec(v_i_4898_);
v_res_4912_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1(v_cfg_4895_, v_as_4896_, v_sz_boxed_4910_, v_i_boxed_4911_, v_b_4899_, v___y_4900_, v___y_4901_, v___y_4902_, v___y_4903_, v___y_4904_, v___y_4905_, v___y_4906_, v___y_4907_, v___y_4908_);
lean_dec(v___y_4908_);
lean_dec_ref(v___y_4907_);
lean_dec(v___y_4906_);
lean_dec_ref(v___y_4905_);
lean_dec(v___y_4904_);
lean_dec_ref(v___y_4903_);
lean_dec(v___y_4902_);
lean_dec_ref(v___y_4901_);
lean_dec(v___y_4900_);
lean_dec_ref(v_as_4896_);
return v_res_4912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__0(lean_object* v_fst_4913_, lean_object* v_cfg_4914_, lean_object* v_snd_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_, lean_object* v___y_4918_, lean_object* v___y_4919_, lean_object* v___y_4920_, lean_object* v___y_4921_, lean_object* v___y_4922_, lean_object* v___y_4923_, lean_object* v___y_4924_){
_start:
{
lean_object* v___x_4926_; 
v___x_4926_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_nnf(v_fst_4913_, v_cfg_4914_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_, v___y_4923_, v___y_4924_);
if (lean_obj_tag(v___x_4926_) == 0)
{
lean_object* v_a_4927_; lean_object* v___x_4928_; 
v_a_4927_ = lean_ctor_get(v___x_4926_, 0);
lean_inc(v_a_4927_);
lean_dec_ref_known(v___x_4926_, 1);
v___x_4928_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_andFlatten(v_a_4927_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_, v___y_4923_, v___y_4924_);
lean_dec(v_a_4927_);
if (lean_obj_tag(v___x_4928_) == 0)
{
lean_object* v_a_4929_; lean_object* v___x_4930_; lean_object* v___x_4931_; lean_object* v___x_4932_; size_t v_sz_4933_; size_t v___x_4934_; lean_object* v___x_4935_; 
v_a_4929_ = lean_ctor_get(v___x_4928_, 0);
lean_inc(v_a_4929_);
lean_dec_ref_known(v___x_4928_, 1);
v___x_4930_ = lean_array_get_size(v_a_4929_);
v___x_4931_ = lean_mk_empty_array_with_capacity(v___x_4930_);
v___x_4932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4932_, 0, v___x_4931_);
lean_ctor_set(v___x_4932_, 1, v_snd_4915_);
v_sz_4933_ = lean_array_size(v_a_4929_);
v___x_4934_ = ((size_t)0ULL);
lean_inc_ref(v_cfg_4914_);
v___x_4935_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_epr_spec__1(v_cfg_4914_, v_a_4929_, v_sz_4933_, v___x_4934_, v___x_4932_, v___y_4916_, v___y_4917_, v___y_4918_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_, v___y_4923_, v___y_4924_);
lean_dec(v_a_4929_);
if (lean_obj_tag(v___x_4935_) == 0)
{
lean_object* v_a_4936_; lean_object* v_fst_4937_; lean_object* v_snd_4938_; lean_object* v___x_4940_; uint8_t v_isShared_4941_; uint8_t v_isSharedCheck_4963_; 
v_a_4936_ = lean_ctor_get(v___x_4935_, 0);
lean_inc(v_a_4936_);
lean_dec_ref_known(v___x_4935_, 1);
v_fst_4937_ = lean_ctor_get(v_a_4936_, 0);
v_snd_4938_ = lean_ctor_get(v_a_4936_, 1);
v_isSharedCheck_4963_ = !lean_is_exclusive(v_a_4936_);
if (v_isSharedCheck_4963_ == 0)
{
v___x_4940_ = v_a_4936_;
v_isShared_4941_ = v_isSharedCheck_4963_;
goto v_resetjp_4939_;
}
else
{
lean_inc(v_snd_4938_);
lean_inc(v_fst_4937_);
lean_dec(v_a_4936_);
v___x_4940_ = lean_box(0);
v_isShared_4941_ = v_isSharedCheck_4963_;
goto v_resetjp_4939_;
}
v_resetjp_4939_:
{
lean_object* v___x_4943_; 
if (v_isShared_4941_ == 0)
{
lean_ctor_set(v___x_4940_, 1, v_fst_4937_);
lean_ctor_set(v___x_4940_, 0, v_snd_4938_);
v___x_4943_ = v___x_4940_;
goto v_reusejp_4942_;
}
else
{
lean_object* v_reuseFailAlloc_4962_; 
v_reuseFailAlloc_4962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4962_, 0, v_snd_4938_);
lean_ctor_set(v_reuseFailAlloc_4962_, 1, v_fst_4937_);
v___x_4943_ = v_reuseFailAlloc_4962_;
goto v_reusejp_4942_;
}
v_reusejp_4942_:
{
lean_object* v___x_4944_; lean_object* v___x_4945_; 
v___x_4944_ = lean_box(0);
v___x_4945_ = l_Lean_Meta_Tactic_BVDecide_bvDecide(v___x_4943_, v_cfg_4914_, v___y_4916_, v___y_4917_, v___y_4918_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_, v___y_4923_, v___y_4924_);
if (lean_obj_tag(v___x_4945_) == 0)
{
lean_object* v___x_4947_; uint8_t v_isShared_4948_; uint8_t v_isSharedCheck_4952_; 
v_isSharedCheck_4952_ = !lean_is_exclusive(v___x_4945_);
if (v_isSharedCheck_4952_ == 0)
{
lean_object* v_unused_4953_; 
v_unused_4953_ = lean_ctor_get(v___x_4945_, 0);
lean_dec(v_unused_4953_);
v___x_4947_ = v___x_4945_;
v_isShared_4948_ = v_isSharedCheck_4952_;
goto v_resetjp_4946_;
}
else
{
lean_dec(v___x_4945_);
v___x_4947_ = lean_box(0);
v_isShared_4948_ = v_isSharedCheck_4952_;
goto v_resetjp_4946_;
}
v_resetjp_4946_:
{
lean_object* v___x_4950_; 
if (v_isShared_4948_ == 0)
{
lean_ctor_set(v___x_4947_, 0, v___x_4944_);
v___x_4950_ = v___x_4947_;
goto v_reusejp_4949_;
}
else
{
lean_object* v_reuseFailAlloc_4951_; 
v_reuseFailAlloc_4951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4951_, 0, v___x_4944_);
v___x_4950_ = v_reuseFailAlloc_4951_;
goto v_reusejp_4949_;
}
v_reusejp_4949_:
{
return v___x_4950_;
}
}
}
else
{
lean_object* v_a_4954_; lean_object* v___x_4956_; uint8_t v_isShared_4957_; uint8_t v_isSharedCheck_4961_; 
v_a_4954_ = lean_ctor_get(v___x_4945_, 0);
v_isSharedCheck_4961_ = !lean_is_exclusive(v___x_4945_);
if (v_isSharedCheck_4961_ == 0)
{
v___x_4956_ = v___x_4945_;
v_isShared_4957_ = v_isSharedCheck_4961_;
goto v_resetjp_4955_;
}
else
{
lean_inc(v_a_4954_);
lean_dec(v___x_4945_);
v___x_4956_ = lean_box(0);
v_isShared_4957_ = v_isSharedCheck_4961_;
goto v_resetjp_4955_;
}
v_resetjp_4955_:
{
lean_object* v___x_4959_; 
if (v_isShared_4957_ == 0)
{
v___x_4959_ = v___x_4956_;
goto v_reusejp_4958_;
}
else
{
lean_object* v_reuseFailAlloc_4960_; 
v_reuseFailAlloc_4960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4960_, 0, v_a_4954_);
v___x_4959_ = v_reuseFailAlloc_4960_;
goto v_reusejp_4958_;
}
v_reusejp_4958_:
{
return v___x_4959_;
}
}
}
}
}
}
else
{
lean_object* v_a_4964_; lean_object* v___x_4966_; uint8_t v_isShared_4967_; uint8_t v_isSharedCheck_4971_; 
lean_dec_ref(v_cfg_4914_);
v_a_4964_ = lean_ctor_get(v___x_4935_, 0);
v_isSharedCheck_4971_ = !lean_is_exclusive(v___x_4935_);
if (v_isSharedCheck_4971_ == 0)
{
v___x_4966_ = v___x_4935_;
v_isShared_4967_ = v_isSharedCheck_4971_;
goto v_resetjp_4965_;
}
else
{
lean_inc(v_a_4964_);
lean_dec(v___x_4935_);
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
else
{
lean_object* v_a_4972_; lean_object* v___x_4974_; uint8_t v_isShared_4975_; uint8_t v_isSharedCheck_4979_; 
lean_dec(v_snd_4915_);
lean_dec_ref(v_cfg_4914_);
v_a_4972_ = lean_ctor_get(v___x_4928_, 0);
v_isSharedCheck_4979_ = !lean_is_exclusive(v___x_4928_);
if (v_isSharedCheck_4979_ == 0)
{
v___x_4974_ = v___x_4928_;
v_isShared_4975_ = v_isSharedCheck_4979_;
goto v_resetjp_4973_;
}
else
{
lean_inc(v_a_4972_);
lean_dec(v___x_4928_);
v___x_4974_ = lean_box(0);
v_isShared_4975_ = v_isSharedCheck_4979_;
goto v_resetjp_4973_;
}
v_resetjp_4973_:
{
lean_object* v___x_4977_; 
if (v_isShared_4975_ == 0)
{
v___x_4977_ = v___x_4974_;
goto v_reusejp_4976_;
}
else
{
lean_object* v_reuseFailAlloc_4978_; 
v_reuseFailAlloc_4978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4978_, 0, v_a_4972_);
v___x_4977_ = v_reuseFailAlloc_4978_;
goto v_reusejp_4976_;
}
v_reusejp_4976_:
{
return v___x_4977_;
}
}
}
}
else
{
lean_object* v_a_4980_; lean_object* v___x_4982_; uint8_t v_isShared_4983_; uint8_t v_isSharedCheck_4987_; 
lean_dec(v_snd_4915_);
lean_dec_ref(v_cfg_4914_);
v_a_4980_ = lean_ctor_get(v___x_4926_, 0);
v_isSharedCheck_4987_ = !lean_is_exclusive(v___x_4926_);
if (v_isSharedCheck_4987_ == 0)
{
v___x_4982_ = v___x_4926_;
v_isShared_4983_ = v_isSharedCheck_4987_;
goto v_resetjp_4981_;
}
else
{
lean_inc(v_a_4980_);
lean_dec(v___x_4926_);
v___x_4982_ = lean_box(0);
v_isShared_4983_ = v_isSharedCheck_4987_;
goto v_resetjp_4981_;
}
v_resetjp_4981_:
{
lean_object* v___x_4985_; 
if (v_isShared_4983_ == 0)
{
v___x_4985_ = v___x_4982_;
goto v_reusejp_4984_;
}
else
{
lean_object* v_reuseFailAlloc_4986_; 
v_reuseFailAlloc_4986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4986_, 0, v_a_4980_);
v___x_4985_ = v_reuseFailAlloc_4986_;
goto v_reusejp_4984_;
}
v_reusejp_4984_:
{
return v___x_4985_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__0___boxed(lean_object* v_fst_4988_, lean_object* v_cfg_4989_, lean_object* v_snd_4990_, lean_object* v___y_4991_, lean_object* v___y_4992_, lean_object* v___y_4993_, lean_object* v___y_4994_, lean_object* v___y_4995_, lean_object* v___y_4996_, lean_object* v___y_4997_, lean_object* v___y_4998_, lean_object* v___y_4999_, lean_object* v___y_5000_){
_start:
{
lean_object* v_res_5001_; 
v_res_5001_ = l_Lean_Meta_Tactic_epr___lam__0(v_fst_4988_, v_cfg_4989_, v_snd_4990_, v___y_4991_, v___y_4992_, v___y_4993_, v___y_4994_, v___y_4995_, v___y_4996_, v___y_4997_, v___y_4998_, v___y_4999_);
lean_dec(v___y_4999_);
lean_dec_ref(v___y_4998_);
lean_dec(v___y_4997_);
lean_dec_ref(v___y_4996_);
lean_dec(v___y_4995_);
lean_dec_ref(v___y_4994_);
lean_dec(v___y_4993_);
lean_dec_ref(v___y_4992_);
lean_dec(v___y_4991_);
return v_res_5001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__1(lean_object* v_g_5002_, lean_object* v_cfg_5003_, lean_object* v___y_5004_, lean_object* v___y_5005_, lean_object* v___y_5006_, lean_object* v___y_5007_, lean_object* v___y_5008_, lean_object* v___y_5009_, lean_object* v___y_5010_, lean_object* v___y_5011_, lean_object* v___y_5012_){
_start:
{
lean_object* v___x_5014_; 
v___x_5014_ = l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps(v_g_5002_, v___y_5007_, v___y_5008_, v___y_5009_, v___y_5010_, v___y_5011_, v___y_5012_);
if (lean_obj_tag(v___x_5014_) == 0)
{
lean_object* v_a_5015_; lean_object* v_fst_5016_; lean_object* v_snd_5017_; lean_object* v___f_5018_; lean_object* v___x_5019_; 
v_a_5015_ = lean_ctor_get(v___x_5014_, 0);
lean_inc(v_a_5015_);
lean_dec_ref_known(v___x_5014_, 1);
v_fst_5016_ = lean_ctor_get(v_a_5015_, 0);
lean_inc(v_fst_5016_);
v_snd_5017_ = lean_ctor_get(v_a_5015_, 1);
lean_inc_n(v_snd_5017_, 3);
lean_dec(v_a_5015_);
v___f_5018_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_epr___lam__0___boxed), 13, 3);
lean_closure_set(v___f_5018_, 0, v_fst_5016_);
lean_closure_set(v___f_5018_, 1, v_cfg_5003_);
lean_closure_set(v___f_5018_, 2, v_snd_5017_);
v___x_5019_ = l___private_Lean_Meta_Tactic_Epr_0__Lean_Meta_Tactic_Epr_addNonempty(v_snd_5017_, v___y_5007_, v___y_5008_, v___y_5009_, v___y_5010_, v___y_5011_, v___y_5012_);
if (lean_obj_tag(v___x_5019_) == 0)
{
lean_object* v___x_5020_; 
lean_dec_ref_known(v___x_5019_, 1);
v___x_5020_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__0___redArg(v_snd_5017_, v___f_5018_, v___y_5004_, v___y_5005_, v___y_5006_, v___y_5007_, v___y_5008_, v___y_5009_, v___y_5010_, v___y_5011_, v___y_5012_);
return v___x_5020_;
}
else
{
lean_dec_ref(v___f_5018_);
lean_dec(v_snd_5017_);
return v___x_5019_;
}
}
else
{
lean_object* v_a_5021_; lean_object* v___x_5023_; uint8_t v_isShared_5024_; uint8_t v_isSharedCheck_5028_; 
lean_dec_ref(v_cfg_5003_);
v_a_5021_ = lean_ctor_get(v___x_5014_, 0);
v_isSharedCheck_5028_ = !lean_is_exclusive(v___x_5014_);
if (v_isSharedCheck_5028_ == 0)
{
v___x_5023_ = v___x_5014_;
v_isShared_5024_ = v_isSharedCheck_5028_;
goto v_resetjp_5022_;
}
else
{
lean_inc(v_a_5021_);
lean_dec(v___x_5014_);
v___x_5023_ = lean_box(0);
v_isShared_5024_ = v_isSharedCheck_5028_;
goto v_resetjp_5022_;
}
v_resetjp_5022_:
{
lean_object* v___x_5026_; 
if (v_isShared_5024_ == 0)
{
v___x_5026_ = v___x_5023_;
goto v_reusejp_5025_;
}
else
{
lean_object* v_reuseFailAlloc_5027_; 
v_reuseFailAlloc_5027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5027_, 0, v_a_5021_);
v___x_5026_ = v_reuseFailAlloc_5027_;
goto v_reusejp_5025_;
}
v_reusejp_5025_:
{
return v___x_5026_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__1___boxed(lean_object* v_g_5029_, lean_object* v_cfg_5030_, lean_object* v___y_5031_, lean_object* v___y_5032_, lean_object* v___y_5033_, lean_object* v___y_5034_, lean_object* v___y_5035_, lean_object* v___y_5036_, lean_object* v___y_5037_, lean_object* v___y_5038_, lean_object* v___y_5039_, lean_object* v___y_5040_){
_start:
{
lean_object* v_res_5041_; 
v_res_5041_ = l_Lean_Meta_Tactic_epr___lam__1(v_g_5029_, v_cfg_5030_, v___y_5031_, v___y_5032_, v___y_5033_, v___y_5034_, v___y_5035_, v___y_5036_, v___y_5037_, v___y_5038_, v___y_5039_);
lean_dec(v___y_5039_);
lean_dec_ref(v___y_5038_);
lean_dec(v___y_5037_);
lean_dec_ref(v___y_5036_);
lean_dec(v___y_5035_);
lean_dec_ref(v___y_5034_);
lean_dec(v___y_5033_);
lean_dec_ref(v___y_5032_);
lean_dec(v___y_5031_);
return v_res_5041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__2(lean_object* v___x_5042_, lean_object* v___f_5043_, lean_object* v___y_5044_, lean_object* v___y_5045_, lean_object* v___y_5046_, lean_object* v___y_5047_){
_start:
{
lean_object* v___x_5049_; 
v___x_5049_ = l_Lean_Meta_Grind_mkDefaultParams(v___x_5042_, v___y_5044_, v___y_5045_, v___y_5046_, v___y_5047_);
if (lean_obj_tag(v___x_5049_) == 0)
{
lean_object* v_a_5050_; lean_object* v___x_5051_; lean_object* v___x_5052_; 
v_a_5050_ = lean_ctor_get(v___x_5049_, 0);
lean_inc(v_a_5050_);
lean_dec_ref_known(v___x_5049_, 1);
v___x_5051_ = lean_box(0);
v___x_5052_ = l_Lean_Meta_Grind_GrindM_run___redArg(v___f_5043_, v_a_5050_, v___x_5051_, v___y_5044_, v___y_5045_, v___y_5046_, v___y_5047_);
return v___x_5052_;
}
else
{
lean_object* v_a_5053_; lean_object* v___x_5055_; uint8_t v_isShared_5056_; uint8_t v_isSharedCheck_5060_; 
lean_dec_ref(v___f_5043_);
v_a_5053_ = lean_ctor_get(v___x_5049_, 0);
v_isSharedCheck_5060_ = !lean_is_exclusive(v___x_5049_);
if (v_isSharedCheck_5060_ == 0)
{
v___x_5055_ = v___x_5049_;
v_isShared_5056_ = v_isSharedCheck_5060_;
goto v_resetjp_5054_;
}
else
{
lean_inc(v_a_5053_);
lean_dec(v___x_5049_);
v___x_5055_ = lean_box(0);
v_isShared_5056_ = v_isSharedCheck_5060_;
goto v_resetjp_5054_;
}
v_resetjp_5054_:
{
lean_object* v___x_5058_; 
if (v_isShared_5056_ == 0)
{
v___x_5058_ = v___x_5055_;
goto v_reusejp_5057_;
}
else
{
lean_object* v_reuseFailAlloc_5059_; 
v_reuseFailAlloc_5059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5059_, 0, v_a_5053_);
v___x_5058_ = v_reuseFailAlloc_5059_;
goto v_reusejp_5057_;
}
v_reusejp_5057_:
{
return v___x_5058_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___lam__2___boxed(lean_object* v___x_5061_, lean_object* v___f_5062_, lean_object* v___y_5063_, lean_object* v___y_5064_, lean_object* v___y_5065_, lean_object* v___y_5066_, lean_object* v___y_5067_){
_start:
{
lean_object* v_res_5068_; 
v_res_5068_ = l_Lean_Meta_Tactic_epr___lam__2(v___x_5061_, v___f_5062_, v___y_5063_, v___y_5064_, v___y_5065_, v___y_5066_);
lean_dec(v___y_5066_);
lean_dec_ref(v___y_5065_);
lean_dec(v___y_5064_);
lean_dec_ref(v___y_5063_);
return v_res_5068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr(lean_object* v_g_5085_, lean_object* v_cfg_5086_, lean_object* v_a_5087_, lean_object* v_a_5088_, lean_object* v_a_5089_, lean_object* v_a_5090_){
_start:
{
lean_object* v___f_5092_; lean_object* v___x_5093_; lean_object* v___f_5094_; lean_object* v___x_5095_; 
lean_inc(v_g_5085_);
v___f_5092_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_epr___lam__1___boxed), 12, 2);
lean_closure_set(v___f_5092_, 0, v_g_5085_);
lean_closure_set(v___f_5092_, 1, v_cfg_5086_);
v___x_5093_ = ((lean_object*)(l_Lean_Meta_Tactic_epr___closed__0));
v___f_5094_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_epr___lam__2___boxed), 7, 2);
lean_closure_set(v___f_5094_, 0, v___x_5093_);
lean_closure_set(v___f_5094_, 1, v___f_5092_);
v___x_5095_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_epr_spec__2___redArg(v_g_5085_, v___f_5094_, v_a_5087_, v_a_5088_, v_a_5089_, v_a_5090_);
return v___x_5095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_epr___boxed(lean_object* v_g_5096_, lean_object* v_cfg_5097_, lean_object* v_a_5098_, lean_object* v_a_5099_, lean_object* v_a_5100_, lean_object* v_a_5101_, lean_object* v_a_5102_){
_start:
{
lean_object* v_res_5103_; 
v_res_5103_ = l_Lean_Meta_Tactic_epr(v_g_5096_, v_cfg_5097_, v_a_5098_, v_a_5099_, v_a_5100_, v_a_5101_);
lean_dec(v_a_5101_);
lean_dec_ref(v_a_5100_);
lean_dec(v_a_5099_);
lean_dec_ref(v_a_5098_);
return v_res_5103_;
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
