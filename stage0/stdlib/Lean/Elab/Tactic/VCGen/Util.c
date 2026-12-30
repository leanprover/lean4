// Lean compiler output
// Module: Lean.Elab.Tactic.VCGen.Util
// Imports: public import Lean.Meta.Tactic.Grind.Main public import Lean.Elab.Tactic.VCGen.Context public import Lean.Elab.Tactic.VCGen.Reduce public import Lean.Meta.Sym.AlphaShareBuilder public import Lean.Meta.Sym.InstantiateMVarsS public import Lean.Meta.Sym.Intro public import Lean.Meta.Sym.Simp.Goal public import Lean.Meta.Sym.Simp.Telescope public import Lean.Meta.Sym.Util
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Pattern_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_VCGen_reduceHead(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isDefEqS(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_BackwardRule_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_unfoldReducible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_VCGen_reduceHead_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_processHypotheses(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Meta_mkFreshBinderNameForTactic___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_intros(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_Meta_Sym_getMatch___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkConstWithFreshMVarLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescopeReducing(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_synthInstance_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
uint8_t l_Lean_Name_isImplementationDetail(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__3(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "synthInstanceOpt\?: too many arguments for `"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetDefEqFast___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetDefEqFast___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetDefEqFast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetDefEqFast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_BackwardRule_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_shareCommon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "[vcgen +debug] BackwardRule "};
static const lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = " failed to apply to:"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "\nbut succeeded after `unfoldReducible`-normalization to:"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__5;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 116, .m_capacity = 116, .m_length = 115, .m_data = "\nAn earlier step is missing a normalization. Re-run with `set_option pp.all true` to see the structural difference."};
static const lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__7;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "<rule constructed from expression>"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_processHypotheses(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_processHypotheses___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_VCGen_isProgramName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_isProgramName___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_numBindersToIntro(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_numBindersToIntro___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_introsHygienicN_collectBinders(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_VCGen_introsHygienicN___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_introsHygienicN___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_introsHygienicN___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introsHygienicN___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introsHygienicN___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introsHygienicN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introsHygienicN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introsHygienic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introsHygienic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " to goal"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__9;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "le_of_forall_le"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Order"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__5_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(101, 62, 242, 60, 214, 49, 44, 186)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__6;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "failed to apply "};
static const lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__1;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__7;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__10;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rel"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__12_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "PartialOrder"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__11_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__13_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__13_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(179, 3, 218, 237, 219, 72, 94, 177)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__13_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(41, 174, 7, 105, 99, 77, 97, 125)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__13 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__13_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introsExcessArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "cleanupVC: failed to apply "};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " to"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__4;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__6_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__8_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__10_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__11_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__12_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__12_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__13;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "left"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__14_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__15_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(12, 252, 227, 83, 88, 185, 40, 148)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__15 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__15_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__16;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "right"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__17 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__17_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__18_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__17_value),LEAN_SCALAR_PTR_LITERAL(18, 204, 165, 192, 253, 41, 237, 145)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__18 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__18_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__19;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__20_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(177, 152, 123, 219, 220, 182, 189, 250)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__20 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__20_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__21;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_cleanupVC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
uint8_t v_tag_5_; 
v_tag_5_ = 0;
struct lean_results_1 _res = {v_e_1_, v_tag_5_};
return _res;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1_, v_mctx_7_);
v_fst_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fst_9_);
v_snd_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_snd_10_);
lean_dec_ref(v___x_8_);
v___x_11_ = lean_st_ref_take(v___y_2_);
v_cache_12_ = lean_ctor_get(v___x_11_, 1);
v_zetaDeltaFVarIds_13_ = lean_ctor_get(v___x_11_, 2);
v_postponed_14_ = lean_ctor_get(v___x_11_, 3);
v_diag_15_ = lean_ctor_get(v___x_11_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_24_ == 0)
{
lean_object* v_unused_25_; 
v_unused_25_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_25_);
v___x_17_ = v___x_11_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_diag_15_);
lean_inc(v_postponed_14_);
lean_inc(v_zetaDeltaFVarIds_13_);
lean_inc(v_cache_12_);
lean_dec(v___x_11_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v_snd_10_);
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_snd_10_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_cache_12_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_zetaDeltaFVarIds_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v_postponed_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v_diag_15_);
v___x_20_ = v_reuseFailAlloc_23_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fst_9_, v_tag_22_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1___redArg(v_e_30_, v___y_32_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1___boxed(lean_object* v_e_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1(v_e_38_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
return v_res_44_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5___redArg(lean_object* v_k_45_, uint8_t v_allowLevelAssignments_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
lean_object* v___y_52_; uint8_t v___y_53_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_46_, v_k_45_, v___y_47_, v___y_48_, v___y_49_, v___y_50_);
v___y_52_ = _res.v0;
v___y_53_ = _res.v1;
}
if (v___y_53_ == 0)
{
uint8_t v_tag_54_; 
v_tag_54_ = 0;
struct lean_results_1 _res = {v___y_52_, v_tag_54_};
return _res;
}
else
{
uint8_t v_tag_55_; 
v_tag_55_ = 1;
struct lean_results_1 _res = {v___y_52_, v_tag_55_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5___redArg___boxed(lean_object* v_k_56_, lean_object* v_allowLevelAssignments_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_63_; lean_object* v_res_64_; 
v_allowLevelAssignments_boxed_63_ = lean_unbox(v_allowLevelAssignments_57_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5___redArg(v_k_56_, v_allowLevelAssignments_boxed_63_, v___y_58_, v___y_59_, v___y_60_, v___y_61_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5(lean_object* v_00_u03b1_65_, lean_object* v_k_66_, uint8_t v_allowLevelAssignments_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5___redArg(v_k_66_, v_allowLevelAssignments_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5___boxed(lean_object* v_00_u03b1_75_, lean_object* v_k_76_, lean_object* v_allowLevelAssignments_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_83_; lean_object* v_res_84_; 
v_allowLevelAssignments_boxed_83_ = lean_unbox(v_allowLevelAssignments_77_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5(v_00_u03b1_75_, v_k_76_, v_allowLevelAssignments_boxed_83_, v___y_78_, v___y_79_, v___y_80_, v___y_81_);
v_res_84_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_84_, 0, _res.v0);
}
lean_dec(v___y_81_);
lean_dec_ref(v___y_80_);
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
return v_res_84_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__3(lean_object* v_as_85_, size_t v_i_86_, size_t v_stop_87_){
_start:
{
uint8_t v___x_88_; 
v___x_88_ = lean_usize_dec_eq(v_i_86_, v_stop_87_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; uint8_t v___x_90_; 
v___x_89_ = lean_array_uget_borrowed(v_as_85_, v_i_86_);
v___x_90_ = l_Lean_Expr_hasExprMVar(v___x_89_);
if (v___x_90_ == 0)
{
size_t v___x_91_; size_t v___x_92_; 
v___x_91_ = ((size_t)1ULL);
v___x_92_ = lean_usize_add(v_i_86_, v___x_91_);
v_i_86_ = v___x_92_;
goto _start;
}
else
{
return v___x_90_;
}
}
else
{
uint8_t v___x_94_; 
v___x_94_ = 0;
return v___x_94_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__3___boxed(lean_object* v_as_95_, lean_object* v_i_96_, lean_object* v_stop_97_){
_start:
{
size_t v_i_boxed_98_; size_t v_stop_boxed_99_; uint8_t v_res_100_; lean_object* v_r_101_; 
v_i_boxed_98_ = lean_unbox_usize(v_i_96_);
lean_dec(v_i_96_);
v_stop_boxed_99_ = lean_unbox_usize(v_stop_97_);
lean_dec(v_stop_97_);
v_res_100_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__3(v_as_95_, v_i_boxed_98_, v_stop_boxed_99_);
lean_dec_ref(v_as_95_);
v_r_101_ = lean_box(v_res_100_);
return v_r_101_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__0(lean_object* v_as_104_, size_t v_sz_105_, size_t v_i_106_, lean_object* v_b_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
lean_object* v_a_114_; uint8_t v___x_119_; 
v___x_119_ = lean_usize_dec_lt(v_i_106_, v_sz_105_);
if (v___x_119_ == 0)
{
uint8_t v_tag_120_; 
v_tag_120_ = 0;
struct lean_results_1 _res = {v_b_107_, v_tag_120_};
return _res;
}
else
{
lean_object* v_snd_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_164_; 
v_snd_121_ = lean_ctor_get(v_b_107_, 1);
v_isSharedCheck_164_ = !lean_is_exclusive(v_b_107_);
if (v_isSharedCheck_164_ == 0)
{
lean_object* v_unused_165_; 
v_unused_165_ = lean_ctor_get(v_b_107_, 0);
lean_dec(v_unused_165_);
v___x_123_ = v_b_107_;
v_isShared_124_ = v_isSharedCheck_164_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_snd_121_);
lean_dec(v_b_107_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_164_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v_array_125_; lean_object* v_start_126_; lean_object* v_stop_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v_array_125_ = lean_ctor_get(v_snd_121_, 0);
v_start_126_ = lean_ctor_get(v_snd_121_, 1);
v_stop_127_ = lean_ctor_get(v_snd_121_, 2);
v___x_128_ = lean_box(0);
v___x_129_ = lean_nat_dec_lt(v_start_126_, v_stop_127_);
if (v___x_129_ == 0)
{
lean_object* v___x_131_; 
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 0, v___x_128_);
v___x_131_ = v___x_123_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_128_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v_snd_121_);
v___x_131_ = v_reuseFailAlloc_133_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
uint8_t v_tag_132_; 
v_tag_132_ = 0;
struct lean_results_1 _res = {v___x_131_, v_tag_132_};
return _res;
}
}
else
{
lean_object* v___x_135_; uint8_t v_isShared_136_; uint8_t v_isSharedCheck_160_; 
lean_inc(v_stop_127_);
lean_inc(v_start_126_);
lean_inc_ref(v_array_125_);
v_isSharedCheck_160_ = !lean_is_exclusive(v_snd_121_);
if (v_isSharedCheck_160_ == 0)
{
lean_object* v_unused_161_; lean_object* v_unused_162_; lean_object* v_unused_163_; 
v_unused_161_ = lean_ctor_get(v_snd_121_, 2);
lean_dec(v_unused_161_);
v_unused_162_ = lean_ctor_get(v_snd_121_, 1);
lean_dec(v_unused_162_);
v_unused_163_ = lean_ctor_get(v_snd_121_, 0);
lean_dec(v_unused_163_);
v___x_135_ = v_snd_121_;
v_isShared_136_ = v_isSharedCheck_160_;
goto v_resetjp_134_;
}
else
{
lean_dec(v_snd_121_);
v___x_135_ = lean_box(0);
v_isShared_136_ = v_isSharedCheck_160_;
goto v_resetjp_134_;
}
v_resetjp_134_:
{
lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_141_; 
v___x_137_ = lean_array_fget(v_array_125_, v_start_126_);
v___x_138_ = lean_unsigned_to_nat(1u);
v___x_139_ = lean_nat_add(v_start_126_, v___x_138_);
lean_dec(v_start_126_);
if (v_isShared_136_ == 0)
{
lean_ctor_set(v___x_135_, 1, v___x_139_);
v___x_141_ = v___x_135_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v_array_125_);
lean_ctor_set(v_reuseFailAlloc_159_, 1, v___x_139_);
lean_ctor_set(v_reuseFailAlloc_159_, 2, v_stop_127_);
v___x_141_ = v_reuseFailAlloc_159_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
if (lean_obj_tag(v___x_137_) == 1)
{
lean_object* v_val_142_; lean_object* v_a_143_; lean_object* v___y_144_; uint8_t v___y_145_; 
v_val_142_ = lean_ctor_get(v___x_137_, 0);
lean_inc(v_val_142_);
lean_dec_ref_known(v___x_137_, 1);
v_a_143_ = lean_array_uget_borrowed(v_as_104_, v_i_106_);
lean_inc(v_a_143_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_143_, v_val_142_, v___y_108_, v___y_109_, v___y_110_, v___y_111_);
v___y_144_ = _res.v0;
v___y_145_ = _res.v1;
}
if (v___y_145_ == 0)
{
uint8_t v___x_146_; 
v___x_146_ = lean_unbox(v___y_144_);
lean_dec(v___y_144_);
if (v___x_146_ == 0)
{
lean_object* v___x_147_; lean_object* v___x_149_; 
v___x_147_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__0___closed__0));
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v___x_141_);
lean_ctor_set(v___x_123_, 0, v___x_147_);
v___x_149_ = v___x_123_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v___x_147_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v___x_141_);
v___x_149_ = v_reuseFailAlloc_151_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
uint8_t v_tag_150_; 
v_tag_150_ = 0;
struct lean_results_1 _res = {v___x_149_, v_tag_150_};
return _res;
}
}
else
{
lean_object* v___x_153_; 
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v___x_141_);
lean_ctor_set(v___x_123_, 0, v___x_128_);
v___x_153_ = v___x_123_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v___x_128_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v___x_141_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
v_a_114_ = v___x_153_;
goto v___jp_113_;
}
}
}
else
{
uint8_t v_tag_155_; 
lean_dec_ref(v___x_141_);
lean_del_object(v___x_123_);
v_tag_155_ = 1;
struct lean_results_1 _res = {v___y_144_, v_tag_155_};
return _res;
}
}
else
{
lean_object* v___x_157_; 
lean_dec(v___x_137_);
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v___x_141_);
lean_ctor_set(v___x_123_, 0, v___x_128_);
v___x_157_ = v___x_123_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_158_; 
v_reuseFailAlloc_158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_158_, 0, v___x_128_);
lean_ctor_set(v_reuseFailAlloc_158_, 1, v___x_141_);
v___x_157_ = v_reuseFailAlloc_158_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
v_a_114_ = v___x_157_;
goto v___jp_113_;
}
}
}
}
}
}
}
v___jp_113_:
{
size_t v___x_115_; size_t v___x_116_; 
v___x_115_ = ((size_t)1ULL);
v___x_116_ = lean_usize_add(v_i_106_, v___x_115_);
v_i_106_ = v___x_116_;
v_b_107_ = v_a_114_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__0___boxed(lean_object* v_as_166_, lean_object* v_sz_167_, lean_object* v_i_168_, lean_object* v_b_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_){
_start:
{
size_t v_sz_boxed_175_; size_t v_i_boxed_176_; lean_object* v_res_177_; 
v_sz_boxed_175_ = lean_unbox_usize(v_sz_167_);
lean_dec(v_sz_167_);
v_i_boxed_176_ = lean_unbox_usize(v_i_168_);
lean_dec(v_i_168_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__0(v_as_166_, v_sz_boxed_175_, v_i_boxed_176_, v_b_169_, v___y_170_, v___y_171_, v___y_172_, v___y_173_);
v_res_177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_177_, 0, _res.v0);
}
lean_dec(v___y_173_);
lean_dec_ref(v___y_172_);
lean_dec(v___y_171_);
lean_dec_ref(v___y_170_);
lean_dec_ref(v_as_166_);
return v_res_177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4_spec__4(lean_object* v_msgData_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
lean_object* v___x_184_; lean_object* v_env_185_; uint8_t v___x_186_; lean_object* v_env_187_; lean_object* v___x_188_; lean_object* v_toCold_189_; lean_object* v_mctx_190_; lean_object* v_lctx_191_; lean_object* v_options_192_; lean_object* v___x_193_; lean_object* v___x_194_; uint8_t v_tag_195_; 
v___x_184_ = lean_st_ref_get(v___y_182_);
v_env_185_ = lean_ctor_get(v___x_184_, 0);
lean_inc_ref(v_env_185_);
lean_dec(v___x_184_);
v___x_186_ = 0;
v_env_187_ = l_Lean_Environment_setRecordingDeps(v_env_185_, v___x_186_);
v___x_188_ = lean_st_ref_get(v___y_180_);
v_toCold_189_ = lean_ctor_get(v___y_181_, 0);
v_mctx_190_ = lean_ctor_get(v___x_188_, 0);
lean_inc_ref(v_mctx_190_);
lean_dec(v___x_188_);
v_lctx_191_ = lean_ctor_get(v___y_179_, 2);
v_options_192_ = lean_ctor_get(v_toCold_189_, 2);
lean_inc_ref(v_options_192_);
lean_inc_ref(v_lctx_191_);
v___x_193_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_193_, 0, v_env_187_);
lean_ctor_set(v___x_193_, 1, v_mctx_190_);
lean_ctor_set(v___x_193_, 2, v_lctx_191_);
lean_ctor_set(v___x_193_, 3, v_options_192_);
v___x_194_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_193_);
lean_ctor_set(v___x_194_, 1, v_msgData_178_);
v_tag_195_ = 0;
struct lean_results_1 _res = {v___x_194_, v_tag_195_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4_spec__4___boxed(lean_object* v_msgData_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_){
_start:
{
lean_object* v_res_202_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4_spec__4(v_msgData_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_);
v_res_202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_202_, 0, _res.v0);
}
lean_dec(v___y_200_);
lean_dec_ref(v___y_199_);
lean_dec(v___y_198_);
lean_dec_ref(v___y_197_);
return v_res_202_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4___redArg(lean_object* v_msg_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_){
_start:
{
lean_object* v_ref_209_; lean_object* v___y_210_; uint8_t v___y_211_; lean_object* v___x_212_; uint8_t v_tag_213_; 
v_ref_209_ = lean_ctor_get(v___y_206_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4_spec__4(v_msg_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
lean_inc(v_ref_209_);
v___x_212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_212_, 0, v_ref_209_);
lean_ctor_set(v___x_212_, 1, v___y_210_);
v_tag_213_ = 1;
struct lean_results_1 _res = {v___x_212_, v_tag_213_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4___redArg___boxed(lean_object* v_msg_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
lean_object* v_res_220_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4___redArg(v_msg_214_, v___y_215_, v___y_216_, v___y_217_, v___y_218_);
v_res_220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_220_, 0, _res.v0);
}
lean_dec(v___y_218_);
lean_dec_ref(v___y_217_);
lean_dec(v___y_216_);
lean_dec_ref(v___y_215_);
return v_res_220_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__2(size_t v_sz_221_, size_t v_i_222_, lean_object* v_bs_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_){
_start:
{
uint8_t v___x_229_; 
v___x_229_ = lean_usize_dec_lt(v_i_222_, v_sz_221_);
if (v___x_229_ == 0)
{
uint8_t v_tag_230_; 
v_tag_230_ = 0;
struct lean_results_1 _res = {v_bs_223_, v_tag_230_};
return _res;
}
else
{
lean_object* v_v_231_; lean_object* v___x_232_; lean_object* v_bs_x27_233_; lean_object* v___y_234_; uint8_t v___y_235_; 
v_v_231_ = lean_array_uget(v_bs_223_, v_i_222_);
v___x_232_ = lean_unsigned_to_nat(0u);
v_bs_x27_233_ = lean_array_uset(v_bs_223_, v_i_222_, v___x_232_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1___redArg(v_v_231_, v___y_225_);
v___y_234_ = _res.v0;
v___y_235_ = _res.v1;
}
if (v___y_235_ == 0)
{
size_t v___x_236_; size_t v___x_237_; lean_object* v___x_238_; 
v___x_236_ = ((size_t)1ULL);
v___x_237_ = lean_usize_add(v_i_222_, v___x_236_);
v___x_238_ = lean_array_uset(v_bs_x27_233_, v_i_222_, v___y_234_);
v_i_222_ = v___x_237_;
v_bs_223_ = v___x_238_;
goto _start;
}
else
{
uint8_t v_tag_241_; 
lean_dec_ref(v_bs_x27_233_);
v_tag_241_ = 1;
struct lean_results_1 _res = {v___y_234_, v_tag_241_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__2___boxed(lean_object* v_sz_242_, lean_object* v_i_243_, lean_object* v_bs_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_){
_start:
{
size_t v_sz_boxed_250_; size_t v_i_boxed_251_; lean_object* v_res_252_; 
v_sz_boxed_250_ = lean_unbox_usize(v_sz_242_);
lean_dec(v_sz_242_);
v_i_boxed_251_ = lean_unbox_usize(v_i_243_);
lean_dec(v_i_243_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__2(v_sz_boxed_250_, v_i_boxed_251_, v_bs_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
v_res_252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_252_, 0, _res.v0);
}
lean_dec(v___y_248_);
lean_dec_ref(v___y_247_);
lean_dec(v___y_246_);
lean_dec_ref(v___y_245_);
return v_res_252_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__1(void){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__0));
v___x_255_ = l_Lean_stringToMessageData(v___x_254_);
return v___x_255_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__3(void){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_257_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__2));
v___x_258_ = l_Lean_stringToMessageData(v___x_257_);
return v___x_258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0(lean_object* v_cls_259_, lean_object* v_xs_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
lean_object* v___y_270_; lean_object* v___y_271_; lean_object* v___y_275_; uint8_t v___y_276_; 
lean_inc(v_cls_259_);
{
struct lean_results_1 _res = l_Lean_Meta_mkConstWithFreshMVarLevels(v_cls_259_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
v___y_275_ = _res.v0;
v___y_276_ = _res.v1;
}
if (v___y_276_ == 0)
{
lean_object* v___x_277_; 
lean_inc(v___y_275_);
v___x_277_ = lean_infer_type(v___y_275_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
if (lean_ptr_tag(v___x_277_) == 0)
{
lean_object* v_a_278_; lean_object* v___x_279_; uint8_t v___x_280_; lean_object* v___y_281_; uint8_t v___y_282_; 
v_a_278_ = lean_ctor_get(v___x_277_, 0);
lean_inc(v_a_278_);
lean_dec_ref_known(v___x_277_, 1);
v___x_279_ = lean_box(0);
v___x_280_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v_a_278_, v___x_279_, v___x_280_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
v___y_281_ = _res.v0;
v___y_282_ = _res.v1;
}
if (v___y_282_ == 0)
{
lean_object* v_fst_283_; lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_333_; 
v_fst_283_ = lean_ctor_get(v___y_281_, 0);
v_isSharedCheck_333_ = !lean_is_exclusive(v___y_281_);
if (v_isSharedCheck_333_ == 0)
{
lean_object* v_unused_334_; 
v_unused_334_ = lean_ctor_get(v___y_281_, 1);
lean_dec(v_unused_334_);
v___x_285_ = v___y_281_;
v_isShared_286_ = v_isSharedCheck_333_;
goto v_resetjp_284_;
}
else
{
lean_inc(v_fst_283_);
lean_dec(v___y_281_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_333_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
lean_object* v___y_288_; lean_object* v___y_289_; lean_object* v___y_290_; lean_object* v___y_291_; lean_object* v___x_322_; lean_object* v___x_323_; uint8_t v___x_324_; 
v___x_322_ = lean_array_get_size(v_fst_283_);
v___x_323_ = lean_array_get_size(v_xs_260_);
v___x_324_ = lean_nat_dec_lt(v___x_322_, v___x_323_);
if (v___x_324_ == 0)
{
lean_dec(v_cls_259_);
v___y_288_ = v___y_261_;
v___y_289_ = v___y_262_;
v___y_290_ = v___y_263_;
v___y_291_ = v___y_264_;
goto v___jp_287_;
}
else
{
lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___y_330_; uint8_t v___y_331_; uint8_t v_tag_332_; 
lean_del_object(v___x_285_);
lean_dec(v_fst_283_);
lean_dec(v___y_275_);
lean_dec_ref(v_xs_260_);
v___x_325_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__1, &l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__1);
v___x_326_ = l_Lean_MessageData_ofName(v_cls_259_);
v___x_327_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_325_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
v___x_328_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__3, &l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__3_once, _init_l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__3);
v___x_329_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_329_, 0, v___x_327_);
lean_ctor_set(v___x_329_, 1, v___x_328_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4___redArg(v___x_329_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
v___y_330_ = _res.v0;
v___y_331_ = _res.v1;
}
v_tag_332_ = 1;
struct lean_results_1 _res = {v___y_330_, v_tag_332_};
return _res;
}
v___jp_287_:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_296_; 
v___x_292_ = lean_unsigned_to_nat(0u);
v___x_293_ = lean_array_get_size(v_xs_260_);
v___x_294_ = l_Array_toSubarray___redArg(v_xs_260_, v___x_292_, v___x_293_);
if (v_isShared_286_ == 0)
{
lean_ctor_set(v___x_285_, 1, v___x_294_);
lean_ctor_set(v___x_285_, 0, v___x_279_);
v___x_296_ = v___x_285_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v___x_279_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v___x_294_);
v___x_296_ = v_reuseFailAlloc_321_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
size_t v_sz_297_; size_t v___x_298_; lean_object* v___y_299_; uint8_t v___y_300_; 
v_sz_297_ = lean_array_size(v_fst_283_);
v___x_298_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__0(v_fst_283_, v_sz_297_, v___x_298_, v___x_296_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
v___y_299_ = _res.v0;
v___y_300_ = _res.v1;
}
if (v___y_300_ == 0)
{
lean_object* v_fst_301_; 
v_fst_301_ = lean_ctor_get(v___y_299_, 0);
lean_inc(v_fst_301_);
lean_dec(v___y_299_);
if (!lean_is_scalar(v_fst_301_))
{
lean_object* v_val_318_; uint8_t v_tag_319_; 
lean_dec(v_fst_283_);
lean_dec(v___y_275_);
v_val_318_ = lean_ctor_get(v_fst_301_, 0);
lean_inc(v_val_318_);
lean_dec_ref_known(v_fst_301_, 1);
v_tag_319_ = 0;
struct lean_results_1 _res = {v_val_318_, v_tag_319_};
return _res;
}
else
{
lean_object* v___x_302_; lean_object* v___y_303_; uint8_t v___y_304_; 
v___x_302_ = l_Lean_mkAppN(v___y_275_, v_fst_283_);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance_x3f(v___x_302_, v___x_279_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
v___y_303_ = _res.v0;
v___y_304_ = _res.v1;
}
if (v___y_304_ == 0)
{
if (lean_obj_tag(v___y_303_) == 1)
{
lean_object* v_val_305_; lean_object* v___y_306_; uint8_t v___y_307_; 
v_val_305_ = lean_ctor_get(v___y_303_, 0);
lean_inc(v_val_305_);
lean_dec_ref_known(v___y_303_, 1);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__2(v_sz_297_, v___x_298_, v_fst_283_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
v___y_306_ = _res.v0;
v___y_307_ = _res.v1;
}
if (v___y_307_ == 0)
{
lean_object* v___y_308_; uint8_t v___y_309_; uint8_t v___x_310_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__1___redArg(v_val_305_, v___y_289_);
v___y_308_ = _res.v0;
v___y_309_ = _res.v1;
}
v___x_310_ = l_Lean_Expr_hasExprMVar(v___y_308_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_311_ = lean_array_get_size(v___y_306_);
v___x_312_ = lean_nat_dec_lt(v___x_292_, v___x_311_);
if (v___x_312_ == 0)
{
v___y_270_ = v___y_308_;
v___y_271_ = v___y_306_;
goto v___jp_269_;
}
else
{
if (v___x_312_ == 0)
{
v___y_270_ = v___y_308_;
v___y_271_ = v___y_306_;
goto v___jp_269_;
}
else
{
size_t v___x_313_; uint8_t v___x_314_; 
v___x_313_ = lean_usize_of_nat(v___x_311_);
v___x_314_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__3(v___y_306_, v___x_298_, v___x_313_);
if (v___x_314_ == 0)
{
v___y_270_ = v___y_308_;
v___y_271_ = v___y_306_;
goto v___jp_269_;
}
else
{
lean_dec(v___y_308_);
lean_dec(v___y_306_);
goto v___jp_266_;
}
}
}
}
else
{
lean_dec(v___y_308_);
lean_dec(v___y_306_);
goto v___jp_266_;
}
}
else
{
uint8_t v_tag_315_; 
lean_dec(v_val_305_);
v_tag_315_ = 1;
struct lean_results_1 _res = {v___y_306_, v_tag_315_};
return _res;
}
}
else
{
uint8_t v_tag_316_; 
lean_dec(v___y_303_);
lean_dec(v_fst_283_);
v_tag_316_ = 0;
struct lean_results_1 _res = {v___x_279_, v_tag_316_};
return _res;
}
}
else
{
uint8_t v_tag_317_; 
lean_dec(v_fst_283_);
v_tag_317_ = 1;
struct lean_results_1 _res = {v___y_303_, v_tag_317_};
return _res;
}
}
}
else
{
uint8_t v_tag_320_; 
lean_dec(v_fst_283_);
lean_dec(v___y_275_);
v_tag_320_ = 1;
struct lean_results_1 _res = {v___y_299_, v_tag_320_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_335_; 
lean_dec(v___y_275_);
lean_dec_ref(v_xs_260_);
lean_dec(v_cls_259_);
v_tag_335_ = 1;
struct lean_results_1 _res = {v___y_281_, v_tag_335_};
return _res;
}
}
else
{
lean_object* v_a_336_; uint8_t v_tag_337_; 
lean_dec(v___y_275_);
lean_dec_ref(v_xs_260_);
lean_dec(v_cls_259_);
v_a_336_ = lean_ctor_get(v___x_277_, 0);
lean_inc(v_a_336_);
lean_dec_ref_known(v___x_277_, 1);
v_tag_337_ = 1;
struct lean_results_1 _res = {v_a_336_, v_tag_337_};
return _res;
}
}
else
{
uint8_t v_tag_338_; 
lean_dec_ref(v_xs_260_);
lean_dec(v_cls_259_);
v_tag_338_ = 1;
struct lean_results_1 _res = {v___y_275_, v_tag_338_};
return _res;
}
v___jp_266_:
{
lean_object* v___x_267_; uint8_t v_tag_268_; 
v___x_267_ = lean_box(0);
v_tag_268_ = 0;
struct lean_results_1 _res = {v___x_267_, v_tag_268_};
return _res;
}
v___jp_269_:
{
lean_object* v___x_272_; lean_object* v___x_273_; uint8_t v_tag_274_; 
v___x_272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_272_, 0, v___y_271_);
lean_ctor_set(v___x_272_, 1, v___y_270_);
v___x_273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_273_, 0, v___x_272_);
v_tag_274_ = 0;
struct lean_results_1 _res = {v___x_273_, v_tag_274_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___boxed(lean_object* v_cls_339_, lean_object* v_xs_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_){
_start:
{
lean_object* v_res_346_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0(v_cls_339_, v_xs_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_);
v_res_346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_346_, 0, _res.v0);
}
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
lean_dec(v___y_342_);
lean_dec_ref(v___y_341_);
return v_res_346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f(lean_object* v_cls_347_, lean_object* v_xs_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
lean_object* v___f_354_; uint8_t v___x_355_; 
v___f_354_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___boxed), 7, 2);
lean_closure_set(v___f_354_, 0, v_cls_347_);
lean_closure_set(v___f_354_, 1, v_xs_348_);
v___x_355_ = 0;
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__5___redArg(v___f_354_, v___x_355_, v_a_349_, v_a_350_, v_a_351_, v_a_352_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___boxed(lean_object* v_cls_358_, lean_object* v_xs_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_){
_start:
{
lean_object* v_res_365_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f(v_cls_358_, v_xs_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_);
v_res_365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_365_, 0, _res.v0);
}
lean_dec(v_a_363_);
lean_dec_ref(v_a_362_);
lean_dec(v_a_361_);
lean_dec_ref(v_a_360_);
return v_res_365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4(lean_object* v_00_u03b1_366_, lean_object* v_msg_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4___redArg(v_msg_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4___boxed(lean_object* v_00_u03b1_375_, lean_object* v_msg_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
lean_object* v_res_382_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4(v_00_u03b1_375_, v_msg_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_);
v_res_382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_382_, 0, _res.v0);
}
lean_dec(v___y_380_);
lean_dec_ref(v___y_379_);
lean_dec(v___y_378_);
lean_dec_ref(v___y_377_);
return v_res_382_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1___redArg(lean_object* v_mvarId_383_, lean_object* v_x_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_){
_start:
{
lean_object* v___y_390_; uint8_t v___y_391_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_383_, v_x_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_);
v___y_390_ = _res.v0;
v___y_391_ = _res.v1;
}
if (v___y_391_ == 0)
{
uint8_t v_tag_392_; 
v_tag_392_ = 0;
struct lean_results_1 _res = {v___y_390_, v_tag_392_};
return _res;
}
else
{
uint8_t v_tag_393_; 
v_tag_393_ = 1;
struct lean_results_1 _res = {v___y_390_, v_tag_393_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1___redArg___boxed(lean_object* v_mvarId_394_, lean_object* v_x_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_){
_start:
{
lean_object* v_res_401_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1___redArg(v_mvarId_394_, v_x_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
v_res_401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_401_, 0, _res.v0);
}
lean_dec(v___y_399_);
lean_dec_ref(v___y_398_);
lean_dec(v___y_397_);
lean_dec_ref(v___y_396_);
return v_res_401_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1(lean_object* v_00_u03b1_402_, lean_object* v_mvarId_403_, lean_object* v_x_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1___redArg(v_mvarId_403_, v_x_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1___boxed(lean_object* v_00_u03b1_412_, lean_object* v_mvarId_413_, lean_object* v_x_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
lean_object* v_res_420_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1(v_00_u03b1_412_, v_mvarId_413_, v_x_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
v_res_420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_420_, 0, _res.v0);
}
lean_dec(v___y_418_);
lean_dec_ref(v___y_417_);
lean_dec(v___y_416_);
lean_dec_ref(v___y_415_);
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_x_421_, lean_object* v_x_422_, lean_object* v_x_423_, lean_object* v_x_424_){
_start:
{
lean_object* v_ks_425_; lean_object* v_vs_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_450_; 
v_ks_425_ = lean_ctor_get(v_x_421_, 0);
v_vs_426_ = lean_ctor_get(v_x_421_, 1);
v_isSharedCheck_450_ = !lean_is_exclusive(v_x_421_);
if (v_isSharedCheck_450_ == 0)
{
v___x_428_ = v_x_421_;
v_isShared_429_ = v_isSharedCheck_450_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_vs_426_);
lean_inc(v_ks_425_);
lean_dec(v_x_421_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_450_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_430_; uint8_t v___x_431_; 
v___x_430_ = lean_array_get_size(v_ks_425_);
v___x_431_ = lean_nat_dec_lt(v_x_422_, v___x_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_435_; 
lean_dec(v_x_422_);
v___x_432_ = lean_array_push(v_ks_425_, v_x_423_);
v___x_433_ = lean_array_push(v_vs_426_, v_x_424_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 1, v___x_433_);
lean_ctor_set(v___x_428_, 0, v___x_432_);
v___x_435_ = v___x_428_;
goto v_reusejp_434_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v___x_432_);
lean_ctor_set(v_reuseFailAlloc_436_, 1, v___x_433_);
v___x_435_ = v_reuseFailAlloc_436_;
goto v_reusejp_434_;
}
v_reusejp_434_:
{
return v___x_435_;
}
}
else
{
lean_object* v_k_x27_437_; uint8_t v___x_438_; 
v_k_x27_437_ = lean_array_fget_borrowed(v_ks_425_, v_x_422_);
v___x_438_ = l_Lean_instBEqMVarId_beq(v_x_423_, v_k_x27_437_);
if (v___x_438_ == 0)
{
lean_object* v___x_440_; 
if (v_isShared_429_ == 0)
{
v___x_440_ = v___x_428_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v_ks_425_);
lean_ctor_set(v_reuseFailAlloc_444_, 1, v_vs_426_);
v___x_440_ = v_reuseFailAlloc_444_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
lean_object* v___x_441_; lean_object* v___x_442_; 
v___x_441_ = lean_unsigned_to_nat(1u);
v___x_442_ = lean_nat_add(v_x_422_, v___x_441_);
lean_dec(v_x_422_);
v_x_421_ = v___x_440_;
v_x_422_ = v___x_442_;
goto _start;
}
}
else
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_448_; 
v___x_445_ = lean_array_fset(v_ks_425_, v_x_422_, v_x_423_);
v___x_446_ = lean_array_fset(v_vs_426_, v_x_422_, v_x_424_);
lean_dec(v_x_422_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 1, v___x_446_);
lean_ctor_set(v___x_428_, 0, v___x_445_);
v___x_448_ = v___x_428_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v___x_445_);
lean_ctor_set(v_reuseFailAlloc_449_, 1, v___x_446_);
v___x_448_ = v_reuseFailAlloc_449_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
return v___x_448_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_n_451_, lean_object* v_k_452_, lean_object* v_v_453_){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_454_ = lean_unsigned_to_nat(0u);
v___x_455_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_n_451_, v___x_454_, v_k_452_, v_v_453_);
return v___x_455_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg(lean_object* v_x_457_, size_t v_x_458_, size_t v_x_459_, lean_object* v_x_460_, lean_object* v_x_461_){
_start:
{
if (lean_ptr_tag(v_x_457_) == 0)
{
lean_object* v_es_462_; size_t v___x_463_; size_t v___x_464_; lean_object* v_j_465_; lean_object* v___x_466_; uint8_t v___x_467_; 
v_es_462_ = lean_ctor_get(v_x_457_, 0);
v___x_463_ = ((size_t)31ULL);
v___x_464_ = lean_usize_land(v_x_458_, v___x_463_);
v_j_465_ = lean_usize_to_nat(v___x_464_);
v___x_466_ = lean_array_get_size(v_es_462_);
v___x_467_ = lean_nat_dec_lt(v_j_465_, v___x_466_);
if (v___x_467_ == 0)
{
lean_dec(v_j_465_);
lean_dec(v_x_461_);
lean_dec(v_x_460_);
return v_x_457_;
}
else
{
lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_507_; 
lean_inc_ref(v_es_462_);
v_isSharedCheck_507_ = !lean_is_exclusive(v_x_457_);
if (v_isSharedCheck_507_ == 0)
{
lean_object* v_unused_508_; 
v_unused_508_ = lean_ctor_get(v_x_457_, 0);
lean_dec(v_unused_508_);
v___x_469_ = v_x_457_;
v_isShared_470_ = v_isSharedCheck_507_;
goto v_resetjp_468_;
}
else
{
lean_dec(v_x_457_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_507_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
lean_object* v_xs_471_; lean_object* v_v_472_; lean_object* v___x_473_; lean_object* v_xs_x27_474_; lean_object* v___y_476_; 
v_xs_471_ = lean_ensure_exclusive_array(v_es_462_);
v_v_472_ = lean_array_fget_borrowed(v_xs_471_, v_j_465_);
v___x_473_ = lean_box(0);
v_xs_x27_474_ = lean_array_fset_exclusive_no_dec(v_xs_471_, v_j_465_, v___x_473_);
switch(lean_obj_tag(v_v_472_))
{
case 0:
{
lean_object* v_key_481_; lean_object* v_val_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_492_; 
v_key_481_ = lean_ctor_get(v_v_472_, 0);
v_val_482_ = lean_ctor_get(v_v_472_, 1);
v_isSharedCheck_492_ = !lean_is_exclusive(v_v_472_);
if (v_isSharedCheck_492_ == 0)
{
v___x_484_ = v_v_472_;
v_isShared_485_ = v_isSharedCheck_492_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_val_482_);
lean_inc(v_key_481_);
lean_dec(v_v_472_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_492_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
uint8_t v___x_486_; 
v___x_486_ = l_Lean_instBEqMVarId_beq(v_x_460_, v_key_481_);
if (v___x_486_ == 0)
{
lean_object* v___x_487_; lean_object* v___x_488_; 
lean_del_object(v___x_484_);
v___x_487_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_481_, v_val_482_, v_x_460_, v_x_461_);
v___x_488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_488_, 0, v___x_487_);
v___y_476_ = v___x_488_;
goto v___jp_475_;
}
else
{
lean_object* v___x_490_; 
lean_dec(v_val_482_);
lean_dec(v_key_481_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 1, v_x_461_);
lean_ctor_set(v___x_484_, 0, v_x_460_);
v___x_490_ = v___x_484_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v_x_460_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v_x_461_);
v___x_490_ = v_reuseFailAlloc_491_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
v___y_476_ = v___x_490_;
goto v___jp_475_;
}
}
}
}
case 1:
{
lean_object* v_node_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_505_; 
v_node_493_ = lean_ctor_get(v_v_472_, 0);
v_isSharedCheck_505_ = !lean_is_exclusive(v_v_472_);
if (v_isSharedCheck_505_ == 0)
{
v___x_495_ = v_v_472_;
v_isShared_496_ = v_isSharedCheck_505_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_node_493_);
lean_dec(v_v_472_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_505_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
size_t v___x_497_; size_t v___x_498_; size_t v___x_499_; size_t v___x_500_; lean_object* v___x_501_; lean_object* v___x_503_; 
v___x_497_ = ((size_t)5ULL);
v___x_498_ = lean_usize_shift_right(v_x_458_, v___x_497_);
v___x_499_ = ((size_t)1ULL);
v___x_500_ = lean_usize_add(v_x_459_, v___x_499_);
v___x_501_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg(v_node_493_, v___x_498_, v___x_500_, v_x_460_, v_x_461_);
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 0, v___x_501_);
v___x_503_ = v___x_495_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v___x_501_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
v___y_476_ = v___x_503_;
goto v___jp_475_;
}
}
}
case 2:
{
lean_object* v___x_506_; 
v___x_506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_506_, 0, v_x_460_);
lean_ctor_set(v___x_506_, 1, v_x_461_);
v___y_476_ = v___x_506_;
goto v___jp_475_;
}
default: LEAN_UNREACHABLE();
}
v___jp_475_:
{
lean_object* v___x_477_; lean_object* v___x_479_; 
v___x_477_ = lean_array_fset(v_xs_x27_474_, v_j_465_, v___y_476_);
lean_dec(v_j_465_);
if (v_isShared_470_ == 0)
{
lean_ctor_set(v___x_469_, 0, v___x_477_);
v___x_479_ = v___x_469_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v___x_477_);
v___x_479_ = v_reuseFailAlloc_480_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
return v___x_479_;
}
}
}
}
}
else
{
lean_object* v_ks_509_; lean_object* v_vs_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_528_; 
v_ks_509_ = lean_ctor_get(v_x_457_, 0);
v_vs_510_ = lean_ctor_get(v_x_457_, 1);
v_isSharedCheck_528_ = !lean_is_exclusive(v_x_457_);
if (v_isSharedCheck_528_ == 0)
{
v___x_512_ = v_x_457_;
v_isShared_513_ = v_isSharedCheck_528_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_vs_510_);
lean_inc(v_ks_509_);
lean_dec(v_x_457_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_528_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_515_; 
if (v_isShared_513_ == 0)
{
v___x_515_ = v___x_512_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_ks_509_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v_vs_510_);
v___x_515_ = v_reuseFailAlloc_527_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
lean_object* v_newNode_516_; size_t v___x_517_; uint8_t v___x_518_; 
v_newNode_516_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3___redArg(v___x_515_, v_x_460_, v_x_461_);
v___x_517_ = ((size_t)7ULL);
v___x_518_ = lean_usize_dec_le(v___x_517_, v_x_459_);
if (v___x_518_ == 0)
{
lean_object* v___x_519_; lean_object* v___x_520_; uint8_t v___x_521_; 
v___x_519_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_516_);
v___x_520_ = lean_unsigned_to_nat(4u);
v___x_521_ = lean_nat_dec_lt(v___x_519_, v___x_520_);
lean_dec(v___x_519_);
if (v___x_521_ == 0)
{
lean_object* v_ks_522_; lean_object* v_vs_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v_ks_522_ = lean_ctor_get(v_newNode_516_, 0);
lean_inc_ref(v_ks_522_);
v_vs_523_ = lean_ctor_get(v_newNode_516_, 1);
lean_inc_ref(v_vs_523_);
lean_dec_ref(v_newNode_516_);
v___x_524_ = lean_unsigned_to_nat(0u);
v___x_525_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_526_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4___redArg(v_x_459_, v_ks_522_, v_vs_523_, v___x_524_, v___x_525_);
lean_dec_ref(v_vs_523_);
lean_dec_ref(v_ks_522_);
return v___x_526_;
}
else
{
return v_newNode_516_;
}
}
else
{
return v_newNode_516_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4___redArg(size_t v_depth_529_, lean_object* v_keys_530_, lean_object* v_vals_531_, lean_object* v_i_532_, lean_object* v_entries_533_){
_start:
{
lean_object* v___x_534_; uint8_t v___x_535_; 
v___x_534_ = lean_array_get_size(v_keys_530_);
v___x_535_ = lean_nat_dec_lt(v_i_532_, v___x_534_);
if (v___x_535_ == 0)
{
lean_dec(v_i_532_);
return v_entries_533_;
}
else
{
lean_object* v_k_536_; lean_object* v_v_537_; uint64_t v___x_538_; size_t v_h_539_; size_t v___x_540_; lean_object* v___x_541_; size_t v___x_542_; size_t v___x_543_; size_t v___x_544_; size_t v_h_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v_k_536_ = lean_array_fget_borrowed(v_keys_530_, v_i_532_);
v_v_537_ = lean_array_fget_borrowed(v_vals_531_, v_i_532_);
v___x_538_ = l_Lean_instHashableMVarId_hash(v_k_536_);
v_h_539_ = lean_uint64_to_usize(v___x_538_);
v___x_540_ = ((size_t)5ULL);
v___x_541_ = lean_unsigned_to_nat(1u);
v___x_542_ = ((size_t)1ULL);
v___x_543_ = lean_usize_sub(v_depth_529_, v___x_542_);
v___x_544_ = lean_usize_mul(v___x_540_, v___x_543_);
v_h_545_ = lean_usize_shift_right(v_h_539_, v___x_544_);
v___x_546_ = lean_nat_add(v_i_532_, v___x_541_);
lean_dec(v_i_532_);
lean_inc(v_v_537_);
lean_inc(v_k_536_);
v___x_547_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg(v_entries_533_, v_h_545_, v_depth_529_, v_k_536_, v_v_537_);
v_i_532_ = v___x_546_;
v_entries_533_ = v___x_547_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_depth_549_, lean_object* v_keys_550_, lean_object* v_vals_551_, lean_object* v_i_552_, lean_object* v_entries_553_){
_start:
{
size_t v_depth_boxed_554_; lean_object* v_res_555_; 
v_depth_boxed_554_ = lean_unbox_usize(v_depth_549_);
lean_dec(v_depth_549_);
v_res_555_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_boxed_554_, v_keys_550_, v_vals_551_, v_i_552_, v_entries_553_);
lean_dec_ref(v_vals_551_);
lean_dec_ref(v_keys_550_);
return v_res_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_556_, lean_object* v_x_557_, lean_object* v_x_558_, lean_object* v_x_559_, lean_object* v_x_560_){
_start:
{
size_t v_x_913__boxed_561_; size_t v_x_914__boxed_562_; lean_object* v_res_563_; 
v_x_913__boxed_561_ = lean_unbox_usize(v_x_557_);
lean_dec(v_x_557_);
v_x_914__boxed_562_ = lean_unbox_usize(v_x_558_);
lean_dec(v_x_558_);
v_res_563_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg(v_x_556_, v_x_913__boxed_561_, v_x_914__boxed_562_, v_x_559_, v_x_560_);
return v_res_563_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0___redArg(lean_object* v_x_564_, lean_object* v_x_565_, lean_object* v_x_566_){
_start:
{
uint64_t v___x_567_; size_t v___x_568_; size_t v___x_569_; lean_object* v___x_570_; 
v___x_567_ = l_Lean_instHashableMVarId_hash(v_x_565_);
v___x_568_ = lean_uint64_to_usize(v___x_567_);
v___x_569_ = ((size_t)1ULL);
v___x_570_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg(v_x_564_, v___x_568_, v___x_569_, v_x_565_, v_x_566_);
return v___x_570_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0___redArg(lean_object* v_mvarId_571_, lean_object* v_val_572_, lean_object* v___y_573_){
_start:
{
lean_object* v___x_575_; lean_object* v_mctx_576_; lean_object* v_cache_577_; lean_object* v_zetaDeltaFVarIds_578_; lean_object* v_postponed_579_; lean_object* v_diag_580_; lean_object* v___x_582_; uint8_t v_isShared_583_; uint8_t v_isSharedCheck_609_; 
v___x_575_ = lean_st_ref_take(v___y_573_);
v_mctx_576_ = lean_ctor_get(v___x_575_, 0);
v_cache_577_ = lean_ctor_get(v___x_575_, 1);
v_zetaDeltaFVarIds_578_ = lean_ctor_get(v___x_575_, 2);
v_postponed_579_ = lean_ctor_get(v___x_575_, 3);
v_diag_580_ = lean_ctor_get(v___x_575_, 4);
v_isSharedCheck_609_ = !lean_is_exclusive(v___x_575_);
if (v_isSharedCheck_609_ == 0)
{
v___x_582_ = v___x_575_;
v_isShared_583_ = v_isSharedCheck_609_;
goto v_resetjp_581_;
}
else
{
lean_inc(v_diag_580_);
lean_inc(v_postponed_579_);
lean_inc(v_zetaDeltaFVarIds_578_);
lean_inc(v_cache_577_);
lean_inc(v_mctx_576_);
lean_dec(v___x_575_);
v___x_582_ = lean_box(0);
v_isShared_583_ = v_isSharedCheck_609_;
goto v_resetjp_581_;
}
v_resetjp_581_:
{
lean_object* v_depth_584_; lean_object* v_levelAssignDepth_585_; lean_object* v_lmvarCounter_586_; lean_object* v_mvarCounter_587_; lean_object* v_lDecls_588_; lean_object* v_decls_589_; lean_object* v_userNames_590_; lean_object* v_lAssignment_591_; lean_object* v_eAssignment_592_; lean_object* v_dAssignment_593_; lean_object* v_instanceTypedMVars_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_608_; 
v_depth_584_ = lean_ctor_get(v_mctx_576_, 0);
v_levelAssignDepth_585_ = lean_ctor_get(v_mctx_576_, 1);
v_lmvarCounter_586_ = lean_ctor_get(v_mctx_576_, 2);
v_mvarCounter_587_ = lean_ctor_get(v_mctx_576_, 3);
v_lDecls_588_ = lean_ctor_get(v_mctx_576_, 4);
v_decls_589_ = lean_ctor_get(v_mctx_576_, 5);
v_userNames_590_ = lean_ctor_get(v_mctx_576_, 6);
v_lAssignment_591_ = lean_ctor_get(v_mctx_576_, 7);
v_eAssignment_592_ = lean_ctor_get(v_mctx_576_, 8);
v_dAssignment_593_ = lean_ctor_get(v_mctx_576_, 9);
v_instanceTypedMVars_594_ = lean_ctor_get(v_mctx_576_, 10);
v_isSharedCheck_608_ = !lean_is_exclusive(v_mctx_576_);
if (v_isSharedCheck_608_ == 0)
{
v___x_596_ = v_mctx_576_;
v_isShared_597_ = v_isSharedCheck_608_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_instanceTypedMVars_594_);
lean_inc(v_dAssignment_593_);
lean_inc(v_eAssignment_592_);
lean_inc(v_lAssignment_591_);
lean_inc(v_userNames_590_);
lean_inc(v_decls_589_);
lean_inc(v_lDecls_588_);
lean_inc(v_mvarCounter_587_);
lean_inc(v_lmvarCounter_586_);
lean_inc(v_levelAssignDepth_585_);
lean_inc(v_depth_584_);
lean_dec(v_mctx_576_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_608_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_601_; 
v___x_598_ = lean_box(0);
v___x_599_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0___redArg(v_eAssignment_592_, v_mvarId_571_, v_val_572_);
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 8, v___x_599_);
v___x_601_ = v___x_596_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_depth_584_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v_levelAssignDepth_585_);
lean_ctor_set(v_reuseFailAlloc_607_, 2, v_lmvarCounter_586_);
lean_ctor_set(v_reuseFailAlloc_607_, 3, v_mvarCounter_587_);
lean_ctor_set(v_reuseFailAlloc_607_, 4, v_lDecls_588_);
lean_ctor_set(v_reuseFailAlloc_607_, 5, v_decls_589_);
lean_ctor_set(v_reuseFailAlloc_607_, 6, v_userNames_590_);
lean_ctor_set(v_reuseFailAlloc_607_, 7, v_lAssignment_591_);
lean_ctor_set(v_reuseFailAlloc_607_, 8, v___x_599_);
lean_ctor_set(v_reuseFailAlloc_607_, 9, v_dAssignment_593_);
lean_ctor_set(v_reuseFailAlloc_607_, 10, v_instanceTypedMVars_594_);
v___x_601_ = v_reuseFailAlloc_607_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
lean_object* v___x_603_; 
if (v_isShared_583_ == 0)
{
lean_ctor_set(v___x_582_, 0, v___x_601_);
v___x_603_ = v___x_582_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_606_; 
v_reuseFailAlloc_606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_606_, 0, v___x_601_);
lean_ctor_set(v_reuseFailAlloc_606_, 1, v_cache_577_);
lean_ctor_set(v_reuseFailAlloc_606_, 2, v_zetaDeltaFVarIds_578_);
lean_ctor_set(v_reuseFailAlloc_606_, 3, v_postponed_579_);
lean_ctor_set(v_reuseFailAlloc_606_, 4, v_diag_580_);
v___x_603_ = v_reuseFailAlloc_606_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
lean_object* v___x_604_; uint8_t v_tag_605_; 
v___x_604_ = lean_st_ref_put(v___y_573_, v___x_603_);
v_tag_605_ = 0;
struct lean_results_1 _res = {v___x_598_, v_tag_605_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0___redArg___boxed(lean_object* v_mvarId_610_, lean_object* v_val_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
lean_object* v_res_614_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0___redArg(v_mvarId_610_, v_val_611_, v___y_612_);
v_res_614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_614_, 0, _res.v0);
}
lean_dec(v___y_612_);
return v_res_614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetDefEqFast___lam__0(lean_object* v_goal_615_, lean_object* v_targetNew_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
lean_object* v___y_622_; uint8_t v___y_623_; 
lean_inc(v_goal_615_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_goal_615_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
v___y_622_ = _res.v0;
v___y_623_ = _res.v1;
}
if (v___y_623_ == 0)
{
lean_object* v___y_624_; uint8_t v___y_625_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_targetNew_616_, v___y_622_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
v___y_624_ = _res.v0;
v___y_625_ = _res.v1;
}
if (v___y_625_ == 0)
{
lean_object* v___y_626_; uint8_t v___y_627_; lean_object* v___x_628_; uint8_t v_tag_629_; 
lean_inc(v___y_624_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0___redArg(v_goal_615_, v___y_624_, v___y_618_);
v___y_626_ = _res.v0;
v___y_627_ = _res.v1;
}
lean_dec(v___y_626_);
v___x_628_ = l_Lean_Expr_mvarId_x21(v___y_624_);
lean_dec(v___y_624_);
v_tag_629_ = 0;
struct lean_results_1 _res = {v___x_628_, v_tag_629_};
return _res;
}
else
{
uint8_t v_tag_630_; 
lean_dec(v_goal_615_);
v_tag_630_ = 1;
struct lean_results_1 _res = {v___y_624_, v_tag_630_};
return _res;
}
}
else
{
uint8_t v_tag_631_; 
lean_dec_ref(v_targetNew_616_);
lean_dec(v_goal_615_);
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_622_, v_tag_631_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetDefEqFast___lam__0___boxed(lean_object* v_goal_632_, lean_object* v_targetNew_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_){
_start:
{
lean_object* v_res_639_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEqFast___lam__0(v_goal_632_, v_targetNew_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_);
v_res_639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_639_, 0, _res.v0);
}
lean_dec(v___y_637_);
lean_dec_ref(v___y_636_);
lean_dec(v___y_635_);
lean_dec_ref(v___y_634_);
return v_res_639_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetDefEqFast(lean_object* v_goal_640_, lean_object* v_targetNew_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_){
_start:
{
lean_object* v___f_647_; 
lean_inc(v_goal_640_);
v___f_647_ = lean_alloc_closure((void*)(l_Lean_MVarId_replaceTargetDefEqFast___lam__0___boxed), 7, 2);
lean_closure_set(v___f_647_, 0, v_goal_640_);
lean_closure_set(v___f_647_, 1, v_targetNew_641_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetDefEqFast_spec__1___redArg(v_goal_640_, v___f_647_, v_a_642_, v_a_643_, v_a_644_, v_a_645_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetDefEqFast___boxed(lean_object* v_goal_650_, lean_object* v_targetNew_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_){
_start:
{
lean_object* v_res_657_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEqFast(v_goal_650_, v_targetNew_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_);
v_res_657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_657_, 0, _res.v0);
}
lean_dec(v_a_655_);
lean_dec_ref(v_a_654_);
lean_dec(v_a_653_);
lean_dec_ref(v_a_652_);
return v_res_657_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0(lean_object* v_mvarId_658_, lean_object* v_val_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0___redArg(v_mvarId_658_, v_val_659_, v___y_661_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0___boxed(lean_object* v_mvarId_667_, lean_object* v_val_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_){
_start:
{
lean_object* v_res_674_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0(v_mvarId_667_, v_val_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_);
v_res_674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_674_, 0, _res.v0);
}
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
lean_dec(v___y_670_);
lean_dec_ref(v___y_669_);
return v_res_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0(lean_object* v_00_u03b2_675_, lean_object* v_x_676_, lean_object* v_x_677_, lean_object* v_x_678_){
_start:
{
lean_object* v___x_679_; 
v___x_679_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0___redArg(v_x_676_, v_x_677_, v_x_678_);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_680_, lean_object* v_x_681_, size_t v_x_682_, size_t v_x_683_, lean_object* v_x_684_, lean_object* v_x_685_){
_start:
{
lean_object* v___x_686_; 
v___x_686_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___redArg(v_x_681_, v_x_682_, v_x_683_, v_x_684_, v_x_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_687_, lean_object* v_x_688_, lean_object* v_x_689_, lean_object* v_x_690_, lean_object* v_x_691_, lean_object* v_x_692_){
_start:
{
size_t v_x_1210__boxed_693_; size_t v_x_1211__boxed_694_; lean_object* v_res_695_; 
v_x_1210__boxed_693_ = lean_unbox_usize(v_x_689_);
lean_dec(v_x_689_);
v_x_1211__boxed_694_ = lean_unbox_usize(v_x_690_);
lean_dec(v_x_690_);
v_res_695_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2(v_00_u03b2_687_, v_x_688_, v_x_1210__boxed_693_, v_x_1211__boxed_694_, v_x_691_, v_x_692_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_696_, lean_object* v_n_697_, lean_object* v_k_698_, lean_object* v_v_699_){
_start:
{
lean_object* v___x_700_; 
v___x_700_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3___redArg(v_n_697_, v_k_698_, v_v_699_);
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_701_, size_t v_depth_702_, lean_object* v_keys_703_, lean_object* v_vals_704_, lean_object* v_heq_705_, lean_object* v_i_706_, lean_object* v_entries_707_){
_start:
{
lean_object* v___x_708_; 
v___x_708_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_702_, v_keys_703_, v_vals_704_, v_i_706_, v_entries_707_);
return v___x_708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_00_u03b2_709_, lean_object* v_depth_710_, lean_object* v_keys_711_, lean_object* v_vals_712_, lean_object* v_heq_713_, lean_object* v_i_714_, lean_object* v_entries_715_){
_start:
{
size_t v_depth_boxed_716_; lean_object* v_res_717_; 
v_depth_boxed_716_ = lean_unbox_usize(v_depth_710_);
lean_dec(v_depth_710_);
v_res_717_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__4(v_00_u03b2_709_, v_depth_boxed_716_, v_keys_711_, v_vals_712_, v_heq_713_, v_i_714_, v_entries_715_);
lean_dec_ref(v_vals_712_);
lean_dec_ref(v_keys_711_);
return v_res_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_718_, lean_object* v_x_719_, lean_object* v_x_720_, lean_object* v_x_721_, lean_object* v_x_722_){
_start:
{
lean_object* v___x_723_; 
v___x_723_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_x_719_, v_x_720_, v_x_721_, v_x_722_);
return v___x_723_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_BackwardRule_shareCommon(lean_object* v_rule_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_){
_start:
{
lean_object* v_expr_732_; lean_object* v_pattern_733_; lean_object* v_resultPos_734_; lean_object* v___x_736_; uint8_t v_isShared_737_; uint8_t v_isSharedCheck_745_; 
v_expr_732_ = lean_ctor_get(v_rule_724_, 0);
v_pattern_733_ = lean_ctor_get(v_rule_724_, 1);
v_resultPos_734_ = lean_ctor_get(v_rule_724_, 2);
v_isSharedCheck_745_ = !lean_is_exclusive(v_rule_724_);
if (v_isSharedCheck_745_ == 0)
{
v___x_736_ = v_rule_724_;
v_isShared_737_ = v_isSharedCheck_745_;
goto v_resetjp_735_;
}
else
{
lean_inc(v_resultPos_734_);
lean_inc(v_pattern_733_);
lean_inc(v_expr_732_);
lean_dec(v_rule_724_);
v___x_736_ = lean_box(0);
v_isShared_737_ = v_isSharedCheck_745_;
goto v_resetjp_735_;
}
v_resetjp_735_:
{
lean_object* v___y_738_; uint8_t v___y_739_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Pattern_shareCommon(v_pattern_733_, v_a_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_);
v___y_738_ = _res.v0;
v___y_739_ = _res.v1;
}
if (v___y_739_ == 0)
{
lean_object* v___x_741_; 
if (v_isShared_737_ == 0)
{
lean_ctor_set(v___x_736_, 1, v___y_738_);
v___x_741_ = v___x_736_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v_expr_732_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v___y_738_);
lean_ctor_set(v_reuseFailAlloc_743_, 2, v_resultPos_734_);
v___x_741_ = v_reuseFailAlloc_743_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
uint8_t v_tag_742_; 
v_tag_742_ = 0;
struct lean_results_1 _res = {v___x_741_, v_tag_742_};
return _res;
}
}
else
{
uint8_t v_tag_744_; 
lean_del_object(v___x_736_);
lean_dec(v_resultPos_734_);
lean_dec_ref(v_expr_732_);
v_tag_744_ = 1;
struct lean_results_1 _res = {v___y_738_, v_tag_744_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_shareCommon___boxed(lean_object* v_rule_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_){
_start:
{
lean_object* v_res_754_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_BackwardRule_shareCommon(v_rule_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_);
v_res_754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_754_, 0, _res.v0);
}
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
lean_dec(v_a_748_);
lean_dec_ref(v_a_747_);
return v_res_754_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg___lam__0(lean_object* v___y_755_, lean_object* v_mctx_756_, lean_object* v_cache_757_, lean_object* v_a_x3f_758_){
_start:
{
lean_object* v___x_760_; lean_object* v_zetaDeltaFVarIds_761_; lean_object* v_postponed_762_; lean_object* v_diag_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_773_; 
v___x_760_ = lean_st_ref_take(v___y_755_);
v_zetaDeltaFVarIds_761_ = lean_ctor_get(v___x_760_, 2);
v_postponed_762_ = lean_ctor_get(v___x_760_, 3);
v_diag_763_ = lean_ctor_get(v___x_760_, 4);
v_isSharedCheck_773_ = !lean_is_exclusive(v___x_760_);
if (v_isSharedCheck_773_ == 0)
{
lean_object* v_unused_774_; lean_object* v_unused_775_; 
v_unused_774_ = lean_ctor_get(v___x_760_, 1);
lean_dec(v_unused_774_);
v_unused_775_ = lean_ctor_get(v___x_760_, 0);
lean_dec(v_unused_775_);
v___x_765_ = v___x_760_;
v_isShared_766_ = v_isSharedCheck_773_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_diag_763_);
lean_inc(v_postponed_762_);
lean_inc(v_zetaDeltaFVarIds_761_);
lean_dec(v___x_760_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_773_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_767_; lean_object* v___x_769_; 
v___x_767_ = lean_box(0);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 1, v_cache_757_);
lean_ctor_set(v___x_765_, 0, v_mctx_756_);
v___x_769_ = v___x_765_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_mctx_756_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v_cache_757_);
lean_ctor_set(v_reuseFailAlloc_772_, 2, v_zetaDeltaFVarIds_761_);
lean_ctor_set(v_reuseFailAlloc_772_, 3, v_postponed_762_);
lean_ctor_set(v_reuseFailAlloc_772_, 4, v_diag_763_);
v___x_769_ = v_reuseFailAlloc_772_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
lean_object* v___x_770_; uint8_t v_tag_771_; 
v___x_770_ = lean_st_ref_put(v___y_755_, v___x_769_);
v_tag_771_ = 0;
struct lean_results_1 _res = {v___x_767_, v_tag_771_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg___lam__0___boxed(lean_object* v___y_776_, lean_object* v_mctx_777_, lean_object* v_cache_778_, lean_object* v_a_x3f_779_, lean_object* v___y_780_){
_start:
{
lean_object* v_res_781_; 
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg___lam__0(v___y_776_, v_mctx_777_, v_cache_778_, v_a_x3f_779_);
v_res_781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_781_, 0, _res.v0);
}
lean_dec(v_a_x3f_779_);
lean_dec(v___y_776_);
return v_res_781_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg(lean_object* v_x_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_){
_start:
{
lean_object* v___x_795_; lean_object* v_mctx_796_; lean_object* v___x_797_; lean_object* v_cache_798_; lean_object* v___x_799_; 
v___x_795_ = lean_st_ref_get(v___y_791_);
v_mctx_796_ = lean_ctor_get(v___x_795_, 0);
lean_inc_ref(v_mctx_796_);
lean_dec(v___x_795_);
v___x_797_ = lean_st_ref_get(v___y_791_);
v_cache_798_ = lean_ctor_get(v___x_797_, 1);
lean_inc_ref(v_cache_798_);
lean_dec(v___x_797_);
lean_inc(v___y_793_);
lean_inc_ref(v___y_792_);
lean_inc(v___y_791_);
lean_inc_ref(v___y_790_);
lean_inc(v___y_789_);
lean_inc_ref(v___y_788_);
lean_inc(v___y_787_);
lean_inc_ref(v___y_786_);
lean_inc(v___y_785_);
lean_inc(v___y_784_);
lean_inc_ref(v___y_783_);
v___x_799_ = lean_apply_12(v_x_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, lean_box(0));
if (lean_ptr_tag(v___x_799_) == 0)
{
lean_object* v_a_800_; lean_object* v___x_802_; uint8_t v_isShared_803_; uint8_t v_isSharedCheck_810_; 
v_a_800_ = lean_ctor_get(v___x_799_, 0);
v_isSharedCheck_810_ = !lean_is_exclusive(v___x_799_);
if (v_isSharedCheck_810_ == 0)
{
v___x_802_ = v___x_799_;
v_isShared_803_ = v_isSharedCheck_810_;
goto v_resetjp_801_;
}
else
{
lean_inc(v_a_800_);
lean_dec(v___x_799_);
v___x_802_ = lean_box(0);
v_isShared_803_ = v_isSharedCheck_810_;
goto v_resetjp_801_;
}
v_resetjp_801_:
{
lean_object* v___x_805_; 
lean_inc(v_a_800_);
if (v_isShared_803_ == 0)
{
lean_ctor_set_tag(v___x_802_, 1);
v___x_805_ = v___x_802_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v_a_800_);
v___x_805_ = v_reuseFailAlloc_809_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
lean_object* v___y_806_; uint8_t v___y_807_; uint8_t v_tag_808_; 
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg___lam__0(v___y_791_, v_mctx_796_, v_cache_798_, v___x_805_);
v___y_806_ = _res.v0;
v___y_807_ = _res.v1;
}
lean_dec_ref(v___x_805_);
lean_dec(v___y_806_);
v_tag_808_ = 0;
struct lean_results_1 _res = {v_a_800_, v_tag_808_};
return _res;
}
}
}
else
{
lean_object* v_a_811_; lean_object* v___x_812_; lean_object* v___y_813_; uint8_t v___y_814_; uint8_t v_tag_815_; 
v_a_811_ = lean_ctor_get(v___x_799_, 0);
lean_inc(v_a_811_);
lean_dec_ref_known(v___x_799_, 1);
v___x_812_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg___lam__0(v___y_791_, v_mctx_796_, v_cache_798_, v___x_812_);
v___y_813_ = _res.v0;
v___y_814_ = _res.v1;
}
lean_dec(v___y_813_);
v_tag_815_ = 1;
struct lean_results_1 _res = {v_a_811_, v_tag_815_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg___boxed(lean_object* v_x_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
lean_object* v_res_829_; 
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg(v_x_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_);
v_res_829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_829_, 0, _res.v0);
}
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec(v___y_819_);
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
return v_res_829_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0(lean_object* v_00_u03b1_830_, lean_object* v_x_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_){
_start:
{
return l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg(v_x_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_, v___y_842_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___boxed(lean_object* v_00_u03b1_846_, lean_object* v_x_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_){
_start:
{
lean_object* v_res_860_; 
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0(v_00_u03b1_846_, v_x_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v_res_860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_860_, 0, _res.v0);
}
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec(v___y_856_);
lean_dec_ref(v___y_855_);
lean_dec(v___y_854_);
lean_dec_ref(v___y_853_);
lean_dec(v___y_852_);
lean_dec_ref(v___y_851_);
lean_dec(v___y_850_);
lean_dec(v___y_849_);
lean_dec_ref(v___y_848_);
return v_res_860_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___lam__0(lean_object* v_a_861_, lean_object* v___x_862_, lean_object* v_rule_863_, uint8_t v___x_864_, uint8_t v_debug_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_){
_start:
{
lean_object* v___y_878_; uint8_t v___y_879_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_861_, v___x_862_, v___y_873_, v___y_874_, v___y_875_, v___y_876_);
v___y_878_ = _res.v0;
v___y_879_ = _res.v1;
}
if (v___y_879_ == 0)
{
lean_object* v___x_880_; lean_object* v___y_881_; uint8_t v___y_882_; 
v___x_880_ = l_Lean_Expr_mvarId_x21(v___y_878_);
lean_dec(v___y_878_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_BackwardRule_apply(v___x_880_, v_rule_863_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_);
v___y_881_ = _res.v0;
v___y_882_ = _res.v1;
}
if (v___y_882_ == 0)
{
if (!lean_is_scalar(v___y_881_))
{
uint8_t v_tag_885_; lean_object* v___x_886_; 
lean_dec_ref_known(v___y_881_, 1);
v_tag_885_ = 0;
v___x_886_ = lean_box(v_debug_865_);
struct lean_results_1 _res = {v___x_886_, v_tag_885_};
return _res;
}
else
{
uint8_t v_tag_883_; lean_object* v___x_884_; 
v_tag_883_ = 0;
v___x_884_ = lean_box(v___x_864_);
struct lean_results_1 _res = {v___x_884_, v_tag_883_};
return _res;
}
}
else
{
uint8_t v_tag_887_; 
v_tag_887_ = 1;
struct lean_results_1 _res = {v___y_881_, v_tag_887_};
return _res;
}
}
else
{
uint8_t v_tag_888_; 
lean_dec_ref(v_rule_863_);
v_tag_888_ = 1;
struct lean_results_1 _res = {v___y_878_, v_tag_888_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___lam__0___boxed(lean_object** _args){
lean_object* v_a_889_ = _args[0];
lean_object* v___x_890_ = _args[1];
lean_object* v_rule_891_ = _args[2];
lean_object* v___x_892_ = _args[3];
lean_object* v_debug_893_ = _args[4];
lean_object* v___y_894_ = _args[5];
lean_object* v___y_895_ = _args[6];
lean_object* v___y_896_ = _args[7];
lean_object* v___y_897_ = _args[8];
lean_object* v___y_898_ = _args[9];
lean_object* v___y_899_ = _args[10];
lean_object* v___y_900_ = _args[11];
lean_object* v___y_901_ = _args[12];
lean_object* v___y_902_ = _args[13];
lean_object* v___y_903_ = _args[14];
lean_object* v___y_904_ = _args[15];
lean_object* v___y_905_ = _args[16];
_start:
{
uint8_t v___x_26030__boxed_906_; uint8_t v_debug_boxed_907_; lean_object* v_res_908_; 
v___x_26030__boxed_906_ = lean_unbox(v___x_892_);
v_debug_boxed_907_ = lean_unbox(v_debug_893_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___lam__0(v_a_889_, v___x_890_, v_rule_891_, v___x_26030__boxed_906_, v_debug_boxed_907_, v___y_894_, v___y_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_);
v_res_908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_908_, 0, _res.v0);
}
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec(v___y_898_);
lean_dec_ref(v___y_897_);
lean_dec(v___y_896_);
lean_dec(v___y_895_);
lean_dec_ref(v___y_894_);
return v_res_908_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1___redArg(lean_object* v_msg_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
lean_object* v_ref_915_; lean_object* v___y_916_; uint8_t v___y_917_; lean_object* v___x_918_; uint8_t v_tag_919_; 
v_ref_915_ = lean_ctor_get(v___y_912_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f_spec__4_spec__4(v_msg_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___y_916_ = _res.v0;
v___y_917_ = _res.v1;
}
lean_inc(v_ref_915_);
v___x_918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_918_, 0, v_ref_915_);
lean_ctor_set(v___x_918_, 1, v___y_916_);
v_tag_919_ = 1;
struct lean_results_1 _res = {v___x_918_, v_tag_919_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1___redArg___boxed(lean_object* v_msg_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_){
_start:
{
lean_object* v_res_926_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1___redArg(v_msg_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
lean_dec(v___y_924_);
lean_dec_ref(v___y_923_);
lean_dec(v___y_922_);
lean_dec_ref(v___y_921_);
return v_res_926_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__1(void){
_start:
{
lean_object* v___x_928_; lean_object* v___x_929_; 
v___x_928_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__0));
v___x_929_ = l_Lean_stringToMessageData(v___x_928_);
return v___x_929_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__3(void){
_start:
{
lean_object* v___x_931_; lean_object* v___x_932_; 
v___x_931_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__2));
v___x_932_ = l_Lean_stringToMessageData(v___x_931_);
return v___x_932_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__5(void){
_start:
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__4));
v___x_935_ = l_Lean_stringToMessageData(v___x_934_);
return v___x_935_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__7(void){
_start:
{
lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_937_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__6));
v___x_938_ = l_Lean_stringToMessageData(v___x_937_);
return v___x_938_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__9(void){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; 
v___x_940_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__8));
v___x_941_ = l_Lean_stringToMessageData(v___x_940_);
return v___x_941_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked(lean_object* v_rule_942_, lean_object* v_goal_943_, lean_object* v_ruleDesc_x3f_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_){
_start:
{
lean_object* v___y_957_; uint8_t v___y_958_; 
lean_inc_ref(v_rule_942_);
lean_inc(v_goal_943_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_BackwardRule_apply(v_goal_943_, v_rule_942_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_);
v___y_957_ = _res.v0;
v___y_958_ = _res.v1;
}
if (v___y_958_ == 0)
{
if (!lean_is_scalar(v___y_957_))
{
lean_dec(v_ruleDesc_x3f_944_);
lean_dec(v_goal_943_);
lean_dec_ref(v_rule_942_);
struct lean_results_1 _res = {v___y_957_, v___y_958_};
return _res;
}
else
{
uint8_t v_debug_959_; 
v_debug_959_ = lean_ctor_get_uint8(v_a_945_, sizeof(void*)*9 + 2);
if (v_debug_959_ == 0)
{
lean_dec(v_ruleDesc_x3f_944_);
lean_dec(v_goal_943_);
lean_dec_ref(v_rule_942_);
struct lean_results_1 _res = {v___y_957_, v___y_958_};
return _res;
}
else
{
lean_object* v___y_960_; uint8_t v___y_961_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_943_, v_a_952_, v_a_953_, v_a_954_, v_a_955_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
if (v___y_961_ == 0)
{
lean_object* v___y_962_; uint8_t v___y_963_; 
lean_inc(v___y_960_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v___y_960_, v_a_952_, v_a_953_, v_a_954_, v_a_955_);
v___y_962_ = _res.v0;
v___y_963_ = _res.v1;
}
if (v___y_963_ == 0)
{
uint8_t v___x_964_; 
v___x_964_ = lean_expr_eqv(v___y_962_, v___y_960_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___f_968_; lean_object* v___y_969_; uint8_t v___y_970_; 
v___x_965_ = lean_box(0);
v___x_966_ = lean_box(v___x_964_);
v___x_967_ = lean_box(v_debug_959_);
lean_inc_ref(v_rule_942_);
lean_inc(v___y_962_);
v___f_968_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___lam__0___boxed), 17, 5);
lean_closure_set(v___f_968_, 0, v___y_962_);
lean_closure_set(v___f_968_, 1, v___x_965_);
lean_closure_set(v___f_968_, 2, v_rule_942_);
lean_closure_set(v___f_968_, 3, v___x_966_);
lean_closure_set(v___f_968_, 4, v___x_967_);
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__0___redArg(v___f_968_, v_a_945_, v_a_946_, v_a_947_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_);
v___y_969_ = _res.v0;
v___y_970_ = _res.v1;
}
if (v___y_970_ == 0)
{
lean_object* v___y_972_; uint8_t v___x_988_; 
v___x_988_ = lean_unbox(v___y_969_);
lean_dec(v___y_969_);
if (v___x_988_ == 0)
{
uint8_t v_tag_989_; 
lean_dec(v___y_962_);
lean_dec(v___y_960_);
lean_dec(v_ruleDesc_x3f_944_);
lean_dec_ref(v_rule_942_);
v_tag_989_ = 0;
struct lean_results_1 _res = {v___y_957_, v_tag_989_};
return _res;
}
else
{
if (!lean_is_scalar(v_ruleDesc_x3f_944_))
{
lean_object* v_val_998_; 
lean_dec_ref(v_rule_942_);
v_val_998_ = lean_ctor_get(v_ruleDesc_x3f_944_, 0);
lean_inc(v_val_998_);
lean_dec_ref_known(v_ruleDesc_x3f_944_, 1);
v___y_972_ = v_val_998_;
goto v___jp_971_;
}
else
{
lean_object* v_expr_990_; lean_object* v___x_991_; 
v_expr_990_ = lean_ctor_get(v_rule_942_, 0);
lean_inc_ref(v_expr_990_);
lean_dec_ref(v_rule_942_);
v___x_991_ = l_Lean_Expr_getAppFn(v_expr_990_);
lean_dec_ref(v_expr_990_);
if (lean_ptr_tag(v___x_991_) == 4)
{
lean_object* v_declName_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v_declName_992_ = lean_ctor_get(v___x_991_, 0);
lean_inc(v_declName_992_);
lean_dec_ref_known(v___x_991_, 2);
v___x_993_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__3, &l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__3_once, _init_l_Lean_Elab_Tactic_VCGen_synthInstanceOpt_x3f___lam__0___closed__3);
v___x_994_ = l_Lean_MessageData_ofConstName(v_declName_992_, v___x_964_);
v___x_995_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_995_, 0, v___x_993_);
lean_ctor_set(v___x_995_, 1, v___x_994_);
v___x_996_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_996_, 0, v___x_995_);
lean_ctor_set(v___x_996_, 1, v___x_993_);
v___y_972_ = v___x_996_;
goto v___jp_971_;
}
else
{
lean_object* v___x_997_; 
lean_dec_ref(v___x_991_);
v___x_997_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__9, &l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__9_once, _init_l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__9);
v___y_972_ = v___x_997_;
goto v___jp_971_;
}
}
}
v___jp_971_:
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___y_985_; uint8_t v___y_986_; uint8_t v_tag_987_; 
v___x_973_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__1, &l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__1_once, _init_l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__1);
v___x_974_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_974_, 0, v___x_973_);
lean_ctor_set(v___x_974_, 1, v___y_972_);
v___x_975_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__3, &l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__3_once, _init_l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__3);
v___x_976_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_974_);
lean_ctor_set(v___x_976_, 1, v___x_975_);
v___x_977_ = l_Lean_indentExpr(v___y_960_);
v___x_978_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_978_, 0, v___x_976_);
lean_ctor_set(v___x_978_, 1, v___x_977_);
v___x_979_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__5, &l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__5_once, _init_l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__5);
v___x_980_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_980_, 0, v___x_978_);
lean_ctor_set(v___x_980_, 1, v___x_979_);
v___x_981_ = l_Lean_indentExpr(v___y_962_);
v___x_982_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_982_, 0, v___x_980_);
lean_ctor_set(v___x_982_, 1, v___x_981_);
v___x_983_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__7, &l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__7_once, _init_l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___closed__7);
v___x_984_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_984_, 0, v___x_982_);
lean_ctor_set(v___x_984_, 1, v___x_983_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1___redArg(v___x_984_, v_a_952_, v_a_953_, v_a_954_, v_a_955_);
v___y_985_ = _res.v0;
v___y_986_ = _res.v1;
}
v_tag_987_ = 1;
struct lean_results_1 _res = {v___y_985_, v_tag_987_};
return _res;
}
}
else
{
uint8_t v_tag_999_; 
lean_dec(v___y_962_);
lean_dec(v___y_960_);
lean_dec(v_ruleDesc_x3f_944_);
lean_dec_ref(v_rule_942_);
v_tag_999_ = 1;
struct lean_results_1 _res = {v___y_969_, v_tag_999_};
return _res;
}
}
else
{
uint8_t v_tag_1000_; 
lean_dec(v___y_962_);
lean_dec(v___y_960_);
lean_dec(v_ruleDesc_x3f_944_);
lean_dec_ref(v_rule_942_);
v_tag_1000_ = 0;
struct lean_results_1 _res = {v___y_957_, v_tag_1000_};
return _res;
}
}
else
{
uint8_t v_tag_1001_; 
lean_dec(v___y_960_);
lean_dec(v_ruleDesc_x3f_944_);
lean_dec_ref(v_rule_942_);
v_tag_1001_ = 1;
struct lean_results_1 _res = {v___y_962_, v_tag_1001_};
return _res;
}
}
else
{
uint8_t v_tag_1002_; 
lean_dec(v_ruleDesc_x3f_944_);
lean_dec_ref(v_rule_942_);
v_tag_1002_ = 1;
struct lean_results_1 _res = {v___y_960_, v_tag_1002_};
return _res;
}
}
}
}
else
{
lean_dec(v_ruleDesc_x3f_944_);
lean_dec(v_goal_943_);
lean_dec_ref(v_rule_942_);
struct lean_results_1 _res = {v___y_957_, v___y_958_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked___boxed(lean_object* v_rule_1003_, lean_object* v_goal_1004_, lean_object* v_ruleDesc_x3f_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_){
_start:
{
lean_object* v_res_1018_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked(v_rule_1003_, v_goal_1004_, v_ruleDesc_x3f_1005_, v_a_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_);
v_res_1018_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1018_, 0, _res.v0);
}
lean_dec(v_a_1016_);
lean_dec_ref(v_a_1015_);
lean_dec(v_a_1014_);
lean_dec_ref(v_a_1013_);
lean_dec(v_a_1012_);
lean_dec_ref(v_a_1011_);
lean_dec(v_a_1010_);
lean_dec_ref(v_a_1009_);
lean_dec(v_a_1008_);
lean_dec(v_a_1007_);
lean_dec_ref(v_a_1006_);
return v_res_1018_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1(lean_object* v_00_u03b1_1019_, lean_object* v_msg_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1___redArg(v_msg_1020_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1___boxed(lean_object* v_00_u03b1_1035_, lean_object* v_msg_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v_res_1049_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1(v_00_u03b1_1035_, v_msg_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
v_res_1049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1049_, 0, _res.v0);
}
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
lean_dec(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
return v_res_1049_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg(lean_object* v_goal_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_){
_start:
{
uint8_t v_internalize_1062_; 
v_internalize_1062_ = lean_ctor_get_uint8(v_a_1051_, sizeof(void*)*9 + 3);
if (v_internalize_1062_ == 0)
{
uint8_t v_tag_1063_; 
v_tag_1063_ = 0;
struct lean_results_1 _res = {v_goal_1050_, v_tag_1063_};
return _res;
}
else
{
lean_object* v___x_1064_; 
v___x_1064_ = lean_box(0);
return l_Lean_Meta_Grind_processHypotheses(v_goal_1050_, v___x_1064_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg___boxed(lean_object* v_goal_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_){
_start:
{
lean_object* v_res_1079_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg(v_goal_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_);
v_res_1079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1079_, 0, _res.v0);
}
lean_dec(v_a_1077_);
lean_dec_ref(v_a_1076_);
lean_dec(v_a_1075_);
lean_dec_ref(v_a_1074_);
lean_dec(v_a_1073_);
lean_dec_ref(v_a_1072_);
lean_dec(v_a_1071_);
lean_dec_ref(v_a_1070_);
lean_dec(v_a_1069_);
lean_dec_ref(v_a_1068_);
return v_res_1079_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_processHypotheses(lean_object* v_goal_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_){
_start:
{
return l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg(v_goal_1080_, v_a_1081_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_processHypotheses___boxed(lean_object* v_goal_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_){
_start:
{
lean_object* v_res_1108_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_processHypotheses(v_goal_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_, v_a_1106_);
v_res_1108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1108_, 0, _res.v0);
}
lean_dec(v_a_1106_);
lean_dec_ref(v_a_1105_);
lean_dec(v_a_1104_);
lean_dec_ref(v_a_1103_);
lean_dec(v_a_1102_);
lean_dec_ref(v_a_1101_);
lean_dec(v_a_1100_);
lean_dec_ref(v_a_1099_);
lean_dec(v_a_1098_);
lean_dec(v_a_1097_);
lean_dec_ref(v_a_1096_);
return v_res_1108_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_VCGen_isProgramName(lean_object* v_n_1109_){
_start:
{
uint8_t v___x_1110_; 
v___x_1110_ = l_Lean_Name_hasMacroScopes(v_n_1109_);
if (v___x_1110_ == 0)
{
uint8_t v___x_1111_; 
v___x_1111_ = l_Lean_Name_isImplementationDetail(v_n_1109_);
if (v___x_1111_ == 0)
{
uint8_t v___x_1112_; 
v___x_1112_ = 1;
return v___x_1112_;
}
else
{
return v___x_1110_;
}
}
else
{
uint8_t v___x_1113_; 
v___x_1113_ = 0;
return v___x_1113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_isProgramName___boxed(lean_object* v_n_1114_){
_start:
{
uint8_t v_res_1115_; lean_object* v_r_1116_; 
v_res_1115_ = l_Lean_Elab_Tactic_VCGen_isProgramName(v_n_1114_);
lean_dec(v_n_1114_);
v_r_1116_ = lean_box(v_res_1115_);
return v_r_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_numBindersToIntro(lean_object* v_x_1117_){
_start:
{
switch(lean_ptr_tag(v_x_1117_))
{
case 7:
{
lean_object* v_body_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; 
v_body_1118_ = lean_ctor_get(v_x_1117_, 2);
v___x_1119_ = l_Lean_Elab_Tactic_VCGen_numBindersToIntro(v_body_1118_);
v___x_1120_ = lean_unsigned_to_nat(1u);
v___x_1121_ = lean_nat_add(v___x_1119_, v___x_1120_);
lean_dec(v___x_1119_);
return v___x_1121_;
}
case 8:
{
lean_object* v_body_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; 
v_body_1122_ = lean_ctor_get(v_x_1117_, 3);
v___x_1123_ = l_Lean_Elab_Tactic_VCGen_numBindersToIntro(v_body_1122_);
v___x_1124_ = lean_unsigned_to_nat(1u);
v___x_1125_ = lean_nat_add(v___x_1123_, v___x_1124_);
lean_dec(v___x_1123_);
return v___x_1125_;
}
default: 
{
lean_object* v___x_1126_; 
v___x_1126_ = lean_unsigned_to_nat(0u);
return v___x_1126_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_numBindersToIntro___boxed(lean_object* v_x_1127_){
_start:
{
lean_object* v_res_1128_; 
v_res_1128_ = l_Lean_Elab_Tactic_VCGen_numBindersToIntro(v_x_1127_);
lean_dec_ref(v_x_1127_);
return v_res_1128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_introsHygienicN_collectBinders(lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_){
_start:
{
lean_object* v_zero_1132_; uint8_t v_isZero_1133_; 
v_zero_1132_ = lean_unsigned_to_nat(0u);
v_isZero_1133_ = lean_nat_dec_eq(v_a_1129_, v_zero_1132_);
if (v_isZero_1133_ == 1)
{
lean_dec_ref(v_a_1130_);
lean_dec(v_a_1129_);
return v_a_1131_;
}
else
{
lean_object* v_one_1134_; lean_object* v_n_1135_; 
v_one_1134_ = lean_unsigned_to_nat(1u);
v_n_1135_ = lean_nat_sub(v_a_1129_, v_one_1134_);
lean_dec(v_a_1129_);
switch(lean_ptr_tag(v_a_1130_))
{
case 7:
{
lean_object* v_binderName_1136_; lean_object* v_body_1137_; lean_object* v___x_1138_; 
v_binderName_1136_ = lean_ctor_get(v_a_1130_, 0);
lean_inc(v_binderName_1136_);
v_body_1137_ = lean_ctor_get(v_a_1130_, 2);
lean_inc_ref(v_body_1137_);
lean_dec_ref_known(v_a_1130_, 3);
v___x_1138_ = lean_array_push(v_a_1131_, v_binderName_1136_);
v_a_1129_ = v_n_1135_;
v_a_1130_ = v_body_1137_;
v_a_1131_ = v___x_1138_;
goto _start;
}
case 8:
{
lean_object* v_declName_1140_; lean_object* v_body_1141_; lean_object* v___x_1142_; 
v_declName_1140_ = lean_ctor_get(v_a_1130_, 0);
lean_inc(v_declName_1140_);
v_body_1141_ = lean_ctor_get(v_a_1130_, 3);
lean_inc_ref(v_body_1141_);
lean_dec_ref_known(v_a_1130_, 4);
v___x_1142_ = lean_array_push(v_a_1131_, v_declName_1140_);
v_a_1129_ = v_n_1135_;
v_a_1130_ = v_body_1141_;
v_a_1131_ = v___x_1142_;
goto _start;
}
default: 
{
lean_dec(v_n_1135_);
lean_dec_ref(v_a_1130_);
return v_a_1131_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg___lam__0(lean_object* v_x_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_){
_start:
{
lean_object* v___x_1157_; 
lean_inc(v___y_1151_);
lean_inc_ref(v___y_1150_);
lean_inc(v___y_1149_);
lean_inc_ref(v___y_1148_);
lean_inc(v___y_1147_);
lean_inc(v___y_1146_);
lean_inc_ref(v___y_1145_);
v___x_1157_ = lean_apply_12(v_x_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1157_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1157_);
lean_dec_ref(v___x_1157_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg___lam__0___boxed(lean_object* v_x_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_){
_start:
{
lean_object* v_res_1171_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg___lam__0(v_x_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_);
v_res_1171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1171_, 0, _res.v0);
}
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
lean_dec(v___y_1163_);
lean_dec_ref(v___y_1162_);
lean_dec(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
return v_res_1171_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg(lean_object* v_mvarId_1172_, lean_object* v_x_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_){
_start:
{
lean_object* v___f_1186_; lean_object* v___y_1187_; uint8_t v___y_1188_; 
lean_inc(v___y_1180_);
lean_inc_ref(v___y_1179_);
lean_inc(v___y_1178_);
lean_inc_ref(v___y_1177_);
lean_inc(v___y_1176_);
lean_inc(v___y_1175_);
lean_inc_ref(v___y_1174_);
v___f_1186_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg___lam__0___boxed), 13, 8);
lean_closure_set(v___f_1186_, 0, v_x_1173_);
lean_closure_set(v___f_1186_, 1, v___y_1174_);
lean_closure_set(v___f_1186_, 2, v___y_1175_);
lean_closure_set(v___f_1186_, 3, v___y_1176_);
lean_closure_set(v___f_1186_, 4, v___y_1177_);
lean_closure_set(v___f_1186_, 5, v___y_1178_);
lean_closure_set(v___f_1186_, 6, v___y_1179_);
lean_closure_set(v___f_1186_, 7, v___y_1180_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1172_, v___f_1186_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
v___y_1187_ = _res.v0;
v___y_1188_ = _res.v1;
}
if (v___y_1188_ == 0)
{
struct lean_results_1 _res = {v___y_1187_, v___y_1188_};
return _res;
}
else
{
uint8_t v_tag_1189_; 
v_tag_1189_ = 1;
struct lean_results_1 _res = {v___y_1187_, v_tag_1189_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg___boxed(lean_object* v_mvarId_1190_, lean_object* v_x_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_){
_start:
{
lean_object* v_res_1204_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg(v_mvarId_1190_, v_x_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_);
v_res_1204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1204_, 0, _res.v0);
}
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
lean_dec(v___y_1198_);
lean_dec_ref(v___y_1197_);
lean_dec(v___y_1196_);
lean_dec_ref(v___y_1195_);
lean_dec(v___y_1194_);
lean_dec(v___y_1193_);
lean_dec_ref(v___y_1192_);
return v_res_1204_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1(lean_object* v_00_u03b1_1205_, lean_object* v_mvarId_1206_, lean_object* v_x_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg(v_mvarId_1206_, v_x_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___boxed(lean_object* v_00_u03b1_1222_, lean_object* v_mvarId_1223_, lean_object* v_x_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_){
_start:
{
lean_object* v_res_1237_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1(v_00_u03b1_1222_, v_mvarId_1223_, v_x_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
v_res_1237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1237_, 0, _res.v0);
}
lean_dec(v___y_1235_);
lean_dec_ref(v___y_1234_);
lean_dec(v___y_1233_);
lean_dec_ref(v___y_1232_);
lean_dec(v___y_1231_);
lean_dec_ref(v___y_1230_);
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec(v___y_1227_);
lean_dec(v___y_1226_);
lean_dec_ref(v___y_1225_);
return v_res_1237_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0___redArg(lean_object* v_as_1238_, size_t v_sz_1239_, size_t v_i_1240_, lean_object* v_b_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_){
_start:
{
uint8_t v___x_1246_; 
v___x_1246_ = lean_usize_dec_lt(v_i_1240_, v_sz_1239_);
if (v___x_1246_ == 0)
{
uint8_t v_tag_1247_; 
v_tag_1247_ = 0;
struct lean_results_1 _res = {v_b_1241_, v_tag_1247_};
return _res;
}
else
{
lean_object* v_a_1248_; lean_object* v___y_1249_; uint8_t v___y_1250_; 
v_a_1248_ = lean_array_uget_borrowed(v_as_1238_, v_i_1240_);
lean_inc(v_a_1248_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshBinderNameForTactic___redArg(v_a_1248_, v___y_1242_, v___y_1243_, v___y_1244_);
v___y_1249_ = _res.v0;
v___y_1250_ = _res.v1;
}
if (v___y_1250_ == 0)
{
lean_object* v___x_1251_; size_t v___x_1252_; size_t v___x_1253_; 
v___x_1251_ = lean_array_push(v_b_1241_, v___y_1249_);
v___x_1252_ = ((size_t)1ULL);
v___x_1253_ = lean_usize_add(v_i_1240_, v___x_1252_);
v_i_1240_ = v___x_1253_;
v_b_1241_ = v___x_1251_;
goto _start;
}
else
{
uint8_t v_tag_1256_; 
lean_dec_ref(v_b_1241_);
v_tag_1256_ = 1;
struct lean_results_1 _res = {v___y_1249_, v_tag_1256_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0___redArg___boxed(lean_object* v_as_1257_, lean_object* v_sz_1258_, lean_object* v_i_1259_, lean_object* v_b_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_){
_start:
{
size_t v_sz_boxed_1265_; size_t v_i_boxed_1266_; lean_object* v_res_1267_; 
v_sz_boxed_1265_ = lean_unbox_usize(v_sz_1258_);
lean_dec(v_sz_1258_);
v_i_boxed_1266_ = lean_unbox_usize(v_i_1259_);
lean_dec(v_i_1259_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0___redArg(v_as_1257_, v_sz_boxed_1265_, v_i_boxed_1266_, v_b_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v_res_1267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1267_, 0, _res.v0);
}
lean_dec(v___y_1263_);
lean_dec_ref(v___y_1262_);
lean_dec_ref(v___y_1261_);
lean_dec_ref(v_as_1257_);
return v_res_1267_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introsHygienicN___lam__0(lean_object* v_goal_1270_, lean_object* v_n_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v___y_1284_; uint8_t v___y_1285_; 
lean_inc(v_goal_1270_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_1270_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v___y_1284_ = _res.v0;
v___y_1285_ = _res.v1;
}
if (v___y_1285_ == 0)
{
lean_object* v___x_1286_; lean_object* v_names_1287_; lean_object* v_binderNames_1288_; lean_object* v___x_1289_; uint8_t v___x_1290_; 
v___x_1286_ = lean_unsigned_to_nat(0u);
v_names_1287_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_introsHygienicN___lam__0___closed__0));
v_binderNames_1288_ = l___private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_introsHygienicN_collectBinders(v_n_1271_, v___y_1284_, v_names_1287_);
v___x_1289_ = lean_array_get_size(v_binderNames_1288_);
v___x_1290_ = lean_nat_dec_eq(v___x_1289_, v___x_1286_);
if (v___x_1290_ == 0)
{
uint8_t v___x_1291_; size_t v_sz_1292_; size_t v___x_1293_; lean_object* v___y_1294_; uint8_t v___y_1295_; 
v___x_1291_ = 1;
v_sz_1292_ = lean_array_size(v_binderNames_1288_);
v___x_1293_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0___redArg(v_binderNames_1288_, v_sz_1292_, v___x_1293_, v_names_1287_, v___y_1279_, v___y_1281_, v___y_1282_);
v___y_1294_ = _res.v0;
v___y_1295_ = _res.v1;
}
lean_dec_ref(v_binderNames_1288_);
if (v___y_1295_ == 0)
{
lean_object* v___y_1296_; uint8_t v___y_1297_; 
lean_inc(v_goal_1270_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_intros(v_goal_1270_, v___y_1294_, v___x_1291_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
if (v___y_1297_ == 0)
{
if (lean_obj_tag(v___y_1296_) == 1)
{
lean_object* v_mvarId_1298_; uint8_t v_tag_1299_; 
lean_dec(v_goal_1270_);
v_mvarId_1298_ = lean_ctor_get(v___y_1296_, 1);
lean_inc(v_mvarId_1298_);
lean_dec_ref_known(v___y_1296_, 2);
v_tag_1299_ = 0;
struct lean_results_1 _res = {v_mvarId_1298_, v_tag_1299_};
return _res;
}
else
{
uint8_t v_tag_1300_; 
lean_dec(v___y_1296_);
v_tag_1300_ = 0;
struct lean_results_1 _res = {v_goal_1270_, v_tag_1300_};
return _res;
}
}
else
{
uint8_t v_tag_1301_; 
lean_dec(v_goal_1270_);
v_tag_1301_ = 1;
struct lean_results_1 _res = {v___y_1296_, v_tag_1301_};
return _res;
}
}
else
{
uint8_t v_tag_1302_; 
lean_dec(v_goal_1270_);
v_tag_1302_ = 1;
struct lean_results_1 _res = {v___y_1294_, v_tag_1302_};
return _res;
}
}
else
{
uint8_t v_tag_1303_; 
lean_dec_ref(v_binderNames_1288_);
v_tag_1303_ = 0;
struct lean_results_1 _res = {v_goal_1270_, v_tag_1303_};
return _res;
}
}
else
{
uint8_t v_tag_1304_; 
lean_dec(v_n_1271_);
lean_dec(v_goal_1270_);
v_tag_1304_ = 1;
struct lean_results_1 _res = {v___y_1284_, v_tag_1304_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introsHygienicN___lam__0___boxed(lean_object* v_goal_1305_, lean_object* v_n_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_){
_start:
{
lean_object* v_res_1319_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_introsHygienicN___lam__0(v_goal_1305_, v_n_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_);
v_res_1319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1319_, 0, _res.v0);
}
lean_dec(v___y_1317_);
lean_dec_ref(v___y_1316_);
lean_dec(v___y_1315_);
lean_dec_ref(v___y_1314_);
lean_dec(v___y_1313_);
lean_dec_ref(v___y_1312_);
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
lean_dec(v___y_1309_);
lean_dec(v___y_1308_);
lean_dec_ref(v___y_1307_);
return v_res_1319_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introsHygienicN(lean_object* v_goal_1320_, lean_object* v_n_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_){
_start:
{
lean_object* v___f_1334_; 
lean_inc(v_goal_1320_);
v___f_1334_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_introsHygienicN___lam__0___boxed), 14, 2);
lean_closure_set(v___f_1334_, 0, v_goal_1320_);
lean_closure_set(v___f_1334_, 1, v_n_1321_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg(v_goal_1320_, v___f_1334_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introsHygienicN___boxed(lean_object* v_goal_1337_, lean_object* v_n_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_){
_start:
{
lean_object* v_res_1351_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_introsHygienicN(v_goal_1337_, v_n_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
v_res_1351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1351_, 0, _res.v0);
}
lean_dec(v_a_1349_);
lean_dec_ref(v_a_1348_);
lean_dec(v_a_1347_);
lean_dec_ref(v_a_1346_);
lean_dec(v_a_1345_);
lean_dec_ref(v_a_1344_);
lean_dec(v_a_1343_);
lean_dec_ref(v_a_1342_);
lean_dec(v_a_1341_);
lean_dec(v_a_1340_);
lean_dec_ref(v_a_1339_);
return v_res_1351_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0(lean_object* v_as_1352_, size_t v_sz_1353_, size_t v_i_1354_, lean_object* v_b_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0___redArg(v_as_1352_, v_sz_1353_, v_i_1354_, v_b_1355_, v___y_1363_, v___y_1365_, v___y_1366_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0___boxed(lean_object* v_as_1370_, lean_object* v_sz_1371_, lean_object* v_i_1372_, lean_object* v_b_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_){
_start:
{
size_t v_sz_boxed_1386_; size_t v_i_boxed_1387_; lean_object* v_res_1388_; 
v_sz_boxed_1386_ = lean_unbox_usize(v_sz_1371_);
lean_dec(v_sz_1371_);
v_i_boxed_1387_ = lean_unbox_usize(v_i_1372_);
lean_dec(v_i_1372_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__0(v_as_1370_, v_sz_boxed_1386_, v_i_boxed_1387_, v_b_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_);
v_res_1388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1388_, 0, _res.v0);
}
lean_dec(v___y_1384_);
lean_dec_ref(v___y_1383_);
lean_dec(v___y_1382_);
lean_dec_ref(v___y_1381_);
lean_dec(v___y_1380_);
lean_dec_ref(v___y_1379_);
lean_dec(v___y_1378_);
lean_dec_ref(v___y_1377_);
lean_dec(v___y_1376_);
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
lean_dec_ref(v_as_1370_);
return v_res_1388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__0(lean_object* v_x_1389_, uint8_t v_bi_1390_, lean_object* v_t_1391_, lean_object* v_b_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_){
_start:
{
lean_object* v___y_1401_; lean_object* v___x_1405_; uint8_t v_debug_1406_; 
v___x_1405_ = lean_st_ref_get(v___y_1394_);
v_debug_1406_ = lean_ctor_get_uint8(v___x_1405_, sizeof(void*)*13);
lean_dec(v___x_1405_);
if (v_debug_1406_ == 0)
{
v___y_1401_ = v___y_1394_;
goto v___jp_1400_;
}
else
{
lean_object* v___y_1407_; uint8_t v___y_1408_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_1391_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_);
v___y_1407_ = _res.v0;
v___y_1408_ = _res.v1;
}
if (v___y_1408_ == 0)
{
lean_object* v___y_1409_; uint8_t v___y_1410_; 
lean_dec(v___y_1407_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_);
v___y_1409_ = _res.v0;
v___y_1410_ = _res.v1;
}
if (v___y_1410_ == 0)
{
lean_dec(v___y_1409_);
v___y_1401_ = v___y_1394_;
goto v___jp_1400_;
}
else
{
uint8_t v_tag_1411_; 
lean_dec_ref(v_b_1392_);
lean_dec_ref(v_t_1391_);
lean_dec(v_x_1389_);
v_tag_1411_ = 1;
struct lean_results_1 _res = {v___y_1409_, v_tag_1411_};
return _res;
}
}
else
{
uint8_t v_tag_1412_; 
lean_dec_ref(v_b_1392_);
lean_dec_ref(v_t_1391_);
lean_dec(v_x_1389_);
v_tag_1412_ = 1;
struct lean_results_1 _res = {v___y_1407_, v_tag_1412_};
return _res;
}
}
v___jp_1400_:
{
lean_object* v___x_1402_; 
v___x_1402_ = l_Lean_Expr_forallE___override(v_x_1389_, v_t_1391_, v_b_1392_, v_bi_1390_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1402_, v___y_1401_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__0___boxed(lean_object* v_x_1413_, lean_object* v_bi_1414_, lean_object* v_t_1415_, lean_object* v_b_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_){
_start:
{
uint8_t v_bi_boxed_1424_; lean_object* v_res_1425_; 
v_bi_boxed_1424_ = lean_unbox(v_bi_1414_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__0(v_x_1413_, v_bi_boxed_1424_, v_t_1415_, v_b_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_);
v_res_1425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1425_, 0, _res.v0);
}
lean_dec(v___y_1422_);
lean_dec_ref(v___y_1421_);
lean_dec(v___y_1420_);
lean_dec_ref(v___y_1419_);
lean_dec(v___y_1418_);
lean_dec_ref(v___y_1417_);
return v_res_1425_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__1(lean_object* v_x_1426_, lean_object* v_t_1427_, lean_object* v_v_1428_, lean_object* v_b_1429_, uint8_t v_nondep_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_){
_start:
{
lean_object* v___y_1439_; lean_object* v___x_1443_; uint8_t v_debug_1444_; 
v___x_1443_ = lean_st_ref_get(v___y_1432_);
v_debug_1444_ = lean_ctor_get_uint8(v___x_1443_, sizeof(void*)*13);
lean_dec(v___x_1443_);
if (v_debug_1444_ == 0)
{
v___y_1439_ = v___y_1432_;
goto v___jp_1438_;
}
else
{
lean_object* v___y_1445_; uint8_t v___y_1446_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_1427_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
v___y_1445_ = _res.v0;
v___y_1446_ = _res.v1;
}
if (v___y_1446_ == 0)
{
lean_object* v___y_1447_; uint8_t v___y_1448_; 
lean_dec(v___y_1445_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_v_1428_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
v___y_1447_ = _res.v0;
v___y_1448_ = _res.v1;
}
if (v___y_1448_ == 0)
{
lean_object* v___y_1449_; uint8_t v___y_1450_; 
lean_dec(v___y_1447_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_1429_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
v___y_1449_ = _res.v0;
v___y_1450_ = _res.v1;
}
if (v___y_1450_ == 0)
{
lean_dec(v___y_1449_);
v___y_1439_ = v___y_1432_;
goto v___jp_1438_;
}
else
{
uint8_t v_tag_1451_; 
lean_dec_ref(v_b_1429_);
lean_dec_ref(v_v_1428_);
lean_dec_ref(v_t_1427_);
lean_dec(v_x_1426_);
v_tag_1451_ = 1;
struct lean_results_1 _res = {v___y_1449_, v_tag_1451_};
return _res;
}
}
else
{
uint8_t v_tag_1452_; 
lean_dec_ref(v_b_1429_);
lean_dec_ref(v_v_1428_);
lean_dec_ref(v_t_1427_);
lean_dec(v_x_1426_);
v_tag_1452_ = 1;
struct lean_results_1 _res = {v___y_1447_, v_tag_1452_};
return _res;
}
}
else
{
uint8_t v_tag_1453_; 
lean_dec_ref(v_b_1429_);
lean_dec_ref(v_v_1428_);
lean_dec_ref(v_t_1427_);
lean_dec(v_x_1426_);
v_tag_1453_ = 1;
struct lean_results_1 _res = {v___y_1445_, v_tag_1453_};
return _res;
}
}
v___jp_1438_:
{
lean_object* v___x_1440_; 
v___x_1440_ = l_Lean_Expr_letE___override(v_x_1426_, v_t_1427_, v_v_1428_, v_b_1429_, v_nondep_1430_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1440_, v___y_1439_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__1___boxed(lean_object* v_x_1454_, lean_object* v_t_1455_, lean_object* v_v_1456_, lean_object* v_b_1457_, lean_object* v_nondep_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_){
_start:
{
uint8_t v_nondep_boxed_1466_; lean_object* v_res_1467_; 
v_nondep_boxed_1466_ = lean_unbox(v_nondep_1458_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__1(v_x_1454_, v_t_1455_, v_v_1456_, v_b_1457_, v_nondep_boxed_1466_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_);
v_res_1467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1467_, 0, _res.v0);
}
lean_dec(v___y_1464_);
lean_dec_ref(v___y_1463_);
lean_dec(v___y_1462_);
lean_dec_ref(v___y_1461_);
lean_dec(v___y_1460_);
lean_dec_ref(v___y_1459_);
return v_res_1467_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go(lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_){
_start:
{
switch(lean_ptr_tag(v_a_1468_))
{
case 7:
{
lean_object* v_binderName_1476_; lean_object* v_binderType_1477_; lean_object* v_body_1478_; uint8_t v_binderInfo_1479_; lean_object* v___y_1480_; uint8_t v___y_1481_; 
v_binderName_1476_ = lean_ctor_get(v_a_1468_, 0);
v_binderType_1477_ = lean_ctor_get(v_a_1468_, 1);
v_body_1478_ = lean_ctor_get(v_a_1468_, 2);
v_binderInfo_1479_ = lean_ctor_get_uint8(v_a_1468_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1477_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v_binderType_1477_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
v___y_1480_ = _res.v0;
v___y_1481_ = _res.v1;
}
if (v___y_1481_ == 0)
{
lean_object* v___y_1482_; uint8_t v___y_1483_; 
lean_inc_ref(v_body_1478_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go(v_body_1478_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
v___y_1482_ = _res.v0;
v___y_1483_ = _res.v1;
}
if (v___y_1483_ == 0)
{
size_t v___x_1484_; size_t v___x_1485_; uint8_t v___x_1486_; 
v___x_1484_ = lean_ptr_addr(v_binderType_1477_);
v___x_1485_ = lean_ptr_addr(v___y_1480_);
v___x_1486_ = lean_usize_dec_eq(v___x_1484_, v___x_1485_);
if (v___x_1486_ == 0)
{
lean_inc(v_binderName_1476_);
lean_dec_ref_known(v_a_1468_, 3);
return l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__0(v_binderName_1476_, v_binderInfo_1479_, v___y_1480_, v___y_1482_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
}
else
{
size_t v___x_1489_; size_t v___x_1490_; uint8_t v___x_1491_; 
v___x_1489_ = lean_ptr_addr(v_body_1478_);
v___x_1490_ = lean_ptr_addr(v___y_1482_);
v___x_1491_ = lean_usize_dec_eq(v___x_1489_, v___x_1490_);
if (v___x_1491_ == 0)
{
lean_inc(v_binderName_1476_);
lean_dec_ref_known(v_a_1468_, 3);
return l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__0(v_binderName_1476_, v_binderInfo_1479_, v___y_1480_, v___y_1482_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
}
else
{
uint8_t v_tag_1494_; 
lean_dec(v___y_1482_);
lean_dec(v___y_1480_);
v_tag_1494_ = 0;
struct lean_results_1 _res = {v_a_1468_, v_tag_1494_};
return _res;
}
}
}
else
{
lean_dec(v___y_1480_);
lean_dec_ref_known(v_a_1468_, 3);
struct lean_results_1 _res = {v___y_1482_, v___y_1483_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_1468_, 3);
struct lean_results_1 _res = {v___y_1480_, v___y_1481_};
return _res;
}
}
case 8:
{
lean_object* v_declName_1495_; lean_object* v_type_1496_; lean_object* v_value_1497_; lean_object* v_body_1498_; uint8_t v_nondep_1499_; lean_object* v___y_1500_; uint8_t v___y_1501_; 
v_declName_1495_ = lean_ctor_get(v_a_1468_, 0);
v_type_1496_ = lean_ctor_get(v_a_1468_, 1);
v_value_1497_ = lean_ctor_get(v_a_1468_, 2);
v_body_1498_ = lean_ctor_get(v_a_1468_, 3);
v_nondep_1499_ = lean_ctor_get_uint8(v_a_1468_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1496_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v_type_1496_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
v___y_1500_ = _res.v0;
v___y_1501_ = _res.v1;
}
if (v___y_1501_ == 0)
{
lean_object* v___y_1502_; uint8_t v___y_1503_; 
lean_inc_ref(v_body_1498_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go(v_body_1498_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
v___y_1502_ = _res.v0;
v___y_1503_ = _res.v1;
}
if (v___y_1503_ == 0)
{
size_t v___x_1504_; size_t v___x_1505_; uint8_t v___x_1506_; 
v___x_1504_ = lean_ptr_addr(v_type_1496_);
v___x_1505_ = lean_ptr_addr(v___y_1500_);
v___x_1506_ = lean_usize_dec_eq(v___x_1504_, v___x_1505_);
if (v___x_1506_ == 0)
{
lean_inc_ref(v_value_1497_);
lean_inc(v_declName_1495_);
lean_dec_ref_known(v_a_1468_, 4);
return l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__1(v_declName_1495_, v___y_1500_, v_value_1497_, v___y_1502_, v_nondep_1499_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
}
else
{
size_t v___x_1509_; size_t v___x_1510_; uint8_t v___x_1511_; 
v___x_1509_ = lean_ptr_addr(v_value_1497_);
v___x_1510_ = lean_ptr_addr(v_value_1497_);
v___x_1511_ = lean_usize_dec_eq(v___x_1509_, v___x_1510_);
if (v___x_1511_ == 0)
{
lean_inc_ref(v_value_1497_);
lean_inc(v_declName_1495_);
lean_dec_ref_known(v_a_1468_, 4);
return l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__1(v_declName_1495_, v___y_1500_, v_value_1497_, v___y_1502_, v_nondep_1499_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
}
else
{
size_t v___x_1514_; size_t v___x_1515_; uint8_t v___x_1516_; 
v___x_1514_ = lean_ptr_addr(v_body_1498_);
v___x_1515_ = lean_ptr_addr(v___y_1502_);
v___x_1516_ = lean_usize_dec_eq(v___x_1514_, v___x_1515_);
if (v___x_1516_ == 0)
{
lean_inc_ref(v_value_1497_);
lean_inc(v_declName_1495_);
lean_dec_ref_known(v_a_1468_, 4);
return l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go_spec__1(v_declName_1495_, v___y_1500_, v_value_1497_, v___y_1502_, v_nondep_1499_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
}
else
{
uint8_t v_tag_1519_; 
lean_dec(v___y_1502_);
lean_dec(v___y_1500_);
v_tag_1519_ = 0;
struct lean_results_1 _res = {v_a_1468_, v_tag_1519_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1500_);
lean_dec_ref_known(v_a_1468_, 4);
struct lean_results_1 _res = {v___y_1502_, v___y_1503_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_1468_, 4);
struct lean_results_1 _res = {v___y_1500_, v___y_1501_};
return _res;
}
}
default: 
{
uint8_t v_tag_1520_; 
v_tag_1520_ = 0;
struct lean_results_1 _res = {v_a_1468_, v_tag_1520_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go___boxed(lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_){
_start:
{
lean_object* v_res_1529_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go(v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
v_res_1529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1529_, 0, _res.v0);
}
lean_dec(v_a_1527_);
lean_dec_ref(v_a_1526_);
lean_dec(v_a_1525_);
lean_dec_ref(v_a_1524_);
lean_dec(v_a_1523_);
lean_dec_ref(v_a_1522_);
return v_res_1529_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains___redArg(lean_object* v_goal_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_){
_start:
{
lean_object* v___y_1538_; uint8_t v___y_1539_; 
lean_inc(v_goal_1530_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_1530_, v_a_1533_, v_a_1534_, v_a_1535_, v_a_1536_);
v___y_1538_ = _res.v0;
v___y_1539_ = _res.v1;
}
if (v___y_1539_ == 0)
{
lean_object* v___y_1540_; uint8_t v___y_1541_; 
lean_inc(v___y_1538_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Util_0__Lean_Elab_Tactic_VCGen_instantiateBinderDomains_go(v___y_1538_, v_a_1531_, v_a_1532_, v_a_1533_, v_a_1534_, v_a_1535_, v_a_1536_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
if (v___y_1541_ == 0)
{
size_t v___x_1542_; size_t v___x_1543_; uint8_t v___x_1544_; 
v___x_1542_ = lean_ptr_addr(v___y_1540_);
v___x_1543_ = lean_ptr_addr(v___y_1538_);
lean_dec(v___y_1538_);
v___x_1544_ = lean_usize_dec_eq(v___x_1542_, v___x_1543_);
if (v___x_1544_ == 0)
{
return l_Lean_MVarId_replaceTargetDefEqFast(v_goal_1530_, v___y_1540_, v_a_1533_, v_a_1534_, v_a_1535_, v_a_1536_);
}
else
{
uint8_t v_tag_1547_; 
lean_dec(v___y_1540_);
v_tag_1547_ = 0;
struct lean_results_1 _res = {v_goal_1530_, v_tag_1547_};
return _res;
}
}
else
{
uint8_t v_tag_1548_; 
lean_dec(v___y_1538_);
lean_dec(v_goal_1530_);
v_tag_1548_ = 1;
struct lean_results_1 _res = {v___y_1540_, v_tag_1548_};
return _res;
}
}
else
{
uint8_t v_tag_1549_; 
lean_dec(v_goal_1530_);
v_tag_1549_ = 1;
struct lean_results_1 _res = {v___y_1538_, v_tag_1549_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains___redArg___boxed(lean_object* v_goal_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_){
_start:
{
lean_object* v_res_1558_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains___redArg(v_goal_1550_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_);
v_res_1558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1558_, 0, _res.v0);
}
lean_dec(v_a_1556_);
lean_dec_ref(v_a_1555_);
lean_dec(v_a_1554_);
lean_dec_ref(v_a_1553_);
lean_dec(v_a_1552_);
lean_dec_ref(v_a_1551_);
return v_res_1558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains(lean_object* v_goal_1559_, lean_object* v_a_1560_, lean_object* v_a_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_){
_start:
{
return l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains___redArg(v_goal_1559_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_, v_a_1570_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains___boxed(lean_object* v_goal_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_){
_start:
{
lean_object* v_res_1587_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains(v_goal_1574_, v_a_1575_, v_a_1576_, v_a_1577_, v_a_1578_, v_a_1579_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
v_res_1587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1587_, 0, _res.v0);
}
lean_dec(v_a_1585_);
lean_dec_ref(v_a_1584_);
lean_dec(v_a_1583_);
lean_dec_ref(v_a_1582_);
lean_dec(v_a_1581_);
lean_dec_ref(v_a_1580_);
lean_dec(v_a_1579_);
lean_dec_ref(v_a_1578_);
lean_dec(v_a_1577_);
lean_dec(v_a_1576_);
lean_dec_ref(v_a_1575_);
return v_res_1587_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introsHygienic(lean_object* v_goal_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_){
_start:
{
lean_object* v___y_1601_; uint8_t v___y_1602_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_instantiateBinderDomains___redArg(v_goal_1588_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_, v_a_1598_, v_a_1599_);
v___y_1601_ = _res.v0;
v___y_1602_ = _res.v1;
}
if (v___y_1602_ == 0)
{
lean_object* v___y_1603_; uint8_t v___y_1604_; 
lean_inc(v___y_1601_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___y_1601_, v_a_1596_, v_a_1597_, v_a_1598_, v_a_1599_);
v___y_1603_ = _res.v0;
v___y_1604_ = _res.v1;
}
if (v___y_1604_ == 0)
{
lean_object* v___x_1605_; 
v___x_1605_ = l_Lean_Elab_Tactic_VCGen_numBindersToIntro(v___y_1603_);
lean_dec(v___y_1603_);
return l_Lean_Elab_Tactic_VCGen_introsHygienicN(v___y_1601_, v___x_1605_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_, v_a_1598_, v_a_1599_);
}
else
{
uint8_t v_tag_1608_; 
lean_dec(v___y_1601_);
v_tag_1608_ = 1;
struct lean_results_1 _res = {v___y_1603_, v_tag_1608_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1601_, v___y_1602_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introsHygienic___boxed(lean_object* v_goal_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_){
_start:
{
lean_object* v_res_1622_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_introsHygienic(v_goal_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_);
v_res_1622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1622_, 0, _res.v0);
}
lean_dec(v_a_1620_);
lean_dec_ref(v_a_1619_);
lean_dec(v_a_1618_);
lean_dec_ref(v_a_1617_);
lean_dec(v_a_1616_);
lean_dec_ref(v_a_1615_);
lean_dec(v_a_1614_);
lean_dec_ref(v_a_1613_);
lean_dec(v_a_1612_);
lean_dec(v_a_1611_);
lean_dec_ref(v_a_1610_);
return v_res_1622_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__9(void){
_start:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1624_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__8));
v___x_1625_ = l_Lean_stringToMessageData(v___x_1624_);
return v___x_1625_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__6(void){
_start:
{
uint8_t v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1633_ = 0;
v___x_1634_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__5));
v___x_1635_ = l_Lean_MessageData_ofConstName(v___x_1634_, v___x_1633_);
return v___x_1635_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1637_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__0));
v___x_1638_ = l_Lean_stringToMessageData(v___x_1637_);
return v___x_1638_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__7(void){
_start:
{
lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1639_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__6, &l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__6);
v___x_1640_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__1, &l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__1);
v___x_1641_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1641_, 0, v___x_1640_);
lean_ctor_set(v___x_1641_, 1, v___x_1639_);
return v___x_1641_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__10(void){
_start:
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
v___x_1642_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__9, &l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__9_once, _init_l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__9);
v___x_1643_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__7, &l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__7);
v___x_1644_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1644_, 0, v___x_1643_);
lean_ctor_set(v___x_1644_, 1, v___x_1642_);
return v___x_1644_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0(lean_object* v_goal_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_){
_start:
{
lean_object* v___y_1668_; uint8_t v___y_1669_; 
lean_inc(v_goal_1652_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_1652_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_);
v___y_1668_ = _res.v0;
v___y_1669_ = _res.v1;
}
if (v___y_1669_ == 0)
{
lean_object* v___y_1671_; lean_object* v___y_1672_; lean_object* v___y_1673_; lean_object* v___y_1674_; lean_object* v___x_1680_; uint8_t v___x_1681_; 
v___x_1680_ = l_Lean_Expr_cleanupAnnotations(v___y_1668_);
v___x_1681_ = l_Lean_Expr_isApp(v___x_1680_);
if (v___x_1681_ == 0)
{
lean_dec_ref(v___x_1680_);
lean_dec(v___y_1668_);
lean_dec(v_goal_1652_);
goto v___jp_1665_;
}
else
{
lean_object* v___x_1682_; uint8_t v___x_1683_; 
v___x_1682_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1680_);
lean_dec_ref(v___x_1680_);
v___x_1683_ = l_Lean_Expr_isApp(v___x_1682_);
if (v___x_1683_ == 0)
{
lean_dec_ref(v___x_1682_);
lean_dec(v___y_1668_);
lean_dec(v_goal_1652_);
goto v___jp_1665_;
}
else
{
lean_object* v___x_1684_; uint8_t v___x_1685_; 
v___x_1684_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1682_);
lean_dec_ref(v___x_1682_);
v___x_1685_ = l_Lean_Expr_isApp(v___x_1684_);
if (v___x_1685_ == 0)
{
lean_dec_ref(v___x_1684_);
lean_dec(v___y_1668_);
lean_dec(v_goal_1652_);
goto v___jp_1665_;
}
else
{
lean_object* v___x_1686_; uint8_t v___x_1687_; 
v___x_1686_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1684_);
lean_dec_ref(v___x_1684_);
v___x_1687_ = l_Lean_Expr_isApp(v___x_1686_);
if (v___x_1687_ == 0)
{
lean_dec_ref(v___x_1686_);
lean_dec(v___y_1668_);
lean_dec(v_goal_1652_);
goto v___jp_1665_;
}
else
{
lean_object* v___x_1688_; lean_object* v___x_1689_; uint8_t v___x_1690_; 
v___x_1688_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1686_);
v___x_1689_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__13));
v___x_1690_ = l_Lean_Expr_isConstOf(v___x_1688_, v___x_1689_);
lean_dec_ref(v___x_1688_);
if (v___x_1690_ == 0)
{
lean_dec_ref(v___x_1686_);
lean_dec(v___y_1668_);
lean_dec(v_goal_1652_);
goto v___jp_1665_;
}
else
{
lean_object* v_arg_1691_; uint8_t v___x_1692_; 
v_arg_1691_ = lean_ctor_get(v___x_1686_, 1);
lean_inc_ref(v_arg_1691_);
lean_dec_ref(v___x_1686_);
v___x_1692_ = l_Lean_Expr_isForall(v_arg_1691_);
lean_dec_ref(v_arg_1691_);
if (v___x_1692_ == 0)
{
lean_object* v___x_1693_; uint8_t v_tag_1694_; 
lean_dec(v___y_1668_);
lean_dec(v_goal_1652_);
v___x_1693_ = lean_box(0);
v_tag_1694_ = 0;
struct lean_results_1 _res = {v___x_1693_, v_tag_1694_};
return _res;
}
else
{
lean_object* v_backwardRules_1695_; lean_object* v_rintros_1696_; lean_object* v_stateArgIntro_1697_; lean_object* v___x_1698_; lean_object* v___y_1699_; uint8_t v___y_1700_; 
v_backwardRules_1695_ = lean_ctor_get(v___y_1653_, 0);
v_rintros_1696_ = lean_ctor_get(v___y_1653_, 2);
v_stateArgIntro_1697_ = lean_ctor_get(v_backwardRules_1695_, 1);
v___x_1698_ = lean_box(0);
lean_inc_ref(v_stateArgIntro_1697_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked(v_stateArgIntro_1697_, v_goal_1652_, v___x_1698_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_);
v___y_1699_ = _res.v0;
v___y_1700_ = _res.v1;
}
if (v___y_1700_ == 0)
{
if (lean_obj_tag(v___y_1699_) == 1)
{
lean_object* v_mvarIds_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1729_; 
v_mvarIds_1701_ = lean_ctor_get(v___y_1699_, 0);
v_isSharedCheck_1729_ = !lean_is_exclusive(v___y_1699_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1703_ = v___y_1699_;
v_isShared_1704_ = v_isSharedCheck_1729_;
goto v_resetjp_1702_;
}
else
{
lean_inc(v_mvarIds_1701_);
lean_dec(v___y_1699_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1729_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
if (lean_obj_tag(v_mvarIds_1701_) == 1)
{
lean_object* v_tail_1705_; 
v_tail_1705_ = lean_ctor_get(v_mvarIds_1701_, 1);
if (lean_obj_tag(v_tail_1705_) == 0)
{
lean_object* v_head_1706_; lean_object* v___x_1707_; lean_object* v_mctx_1708_; lean_object* v___y_1709_; uint8_t v___y_1710_; 
lean_dec(v___y_1668_);
v_head_1706_ = lean_ctor_get(v_mvarIds_1701_, 0);
lean_inc_n(v_head_1706_, 2);
lean_dec_ref_known(v_mvarIds_1701_, 2);
v___x_1707_ = lean_st_ref_get(v___y_1661_);
v_mctx_1708_ = lean_ctor_get(v___x_1707_, 0);
lean_inc_ref(v_mctx_1708_);
lean_dec(v___x_1707_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_head_1706_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_);
v___y_1709_ = _res.v0;
v___y_1710_ = _res.v1;
}
if (v___y_1710_ == 0)
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; uint8_t v___x_1714_; 
v___x_1711_ = l_Lean_Meta_Sym_getMatch___redArg(v_mctx_1708_, v_rintros_1696_, v___y_1709_);
lean_dec(v___y_1709_);
lean_dec_ref(v_mctx_1708_);
v___x_1712_ = lean_array_get_size(v___x_1711_);
lean_dec_ref(v___x_1711_);
v___x_1713_ = lean_unsigned_to_nat(0u);
v___x_1714_ = lean_nat_dec_eq(v___x_1712_, v___x_1713_);
if (v___x_1714_ == 0)
{
lean_object* v___x_1716_; 
if (v_isShared_1704_ == 0)
{
lean_ctor_set(v___x_1703_, 0, v_head_1706_);
v___x_1716_ = v___x_1703_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v_head_1706_);
v___x_1716_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
uint8_t v_tag_1717_; 
v_tag_1717_ = 0;
struct lean_results_1 _res = {v___x_1716_, v_tag_1717_};
return _res;
}
}
else
{
lean_object* v___y_1719_; uint8_t v___y_1720_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_introsHygienic(v_head_1706_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_);
v___y_1719_ = _res.v0;
v___y_1720_ = _res.v1;
}
if (v___y_1720_ == 0)
{
lean_object* v___y_1721_; uint8_t v___y_1722_; 
lean_inc(v___y_1719_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_introsExcessArgs(v___y_1719_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_);
v___y_1721_ = _res.v0;
v___y_1722_ = _res.v1;
}
if (v___y_1722_ == 0)
{
if (!lean_is_scalar(v___y_1721_))
{
lean_dec(v___y_1719_);
lean_del_object(v___x_1703_);
struct lean_results_1 _res = {v___y_1721_, v___y_1722_};
return _res;
}
else
{
lean_object* v___x_1724_; 
if (v_isShared_1704_ == 0)
{
lean_ctor_set(v___x_1703_, 0, v___y_1719_);
v___x_1724_ = v___x_1703_;
goto v_reusejp_1723_;
}
else
{
lean_object* v_reuseFailAlloc_1726_; 
v_reuseFailAlloc_1726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1726_, 0, v___y_1719_);
v___x_1724_ = v_reuseFailAlloc_1726_;
goto v_reusejp_1723_;
}
v_reusejp_1723_:
{
uint8_t v_tag_1725_; 
v_tag_1725_ = 0;
struct lean_results_1 _res = {v___x_1724_, v_tag_1725_};
return _res;
}
}
}
else
{
lean_dec(v___y_1719_);
lean_del_object(v___x_1703_);
struct lean_results_1 _res = {v___y_1721_, v___y_1722_};
return _res;
}
}
else
{
uint8_t v_tag_1727_; 
lean_del_object(v___x_1703_);
v_tag_1727_ = 1;
struct lean_results_1 _res = {v___y_1719_, v_tag_1727_};
return _res;
}
}
}
else
{
uint8_t v_tag_1728_; 
lean_dec_ref(v_mctx_1708_);
lean_dec(v_head_1706_);
lean_del_object(v___x_1703_);
v_tag_1728_ = 1;
struct lean_results_1 _res = {v___y_1709_, v_tag_1728_};
return _res;
}
}
else
{
lean_dec_ref_known(v_mvarIds_1701_, 2);
lean_del_object(v___x_1703_);
v___y_1671_ = v___y_1660_;
v___y_1672_ = v___y_1661_;
v___y_1673_ = v___y_1662_;
v___y_1674_ = v___y_1663_;
goto v___jp_1670_;
}
}
else
{
lean_del_object(v___x_1703_);
lean_dec(v_mvarIds_1701_);
v___y_1671_ = v___y_1660_;
v___y_1672_ = v___y_1661_;
v___y_1673_ = v___y_1662_;
v___y_1674_ = v___y_1663_;
goto v___jp_1670_;
}
}
}
else
{
lean_dec(v___y_1699_);
v___y_1671_ = v___y_1660_;
v___y_1672_ = v___y_1661_;
v___y_1673_ = v___y_1662_;
v___y_1674_ = v___y_1663_;
goto v___jp_1670_;
}
}
else
{
uint8_t v_tag_1730_; 
lean_dec(v___y_1668_);
v_tag_1730_ = 1;
struct lean_results_1 _res = {v___y_1699_, v_tag_1730_};
return _res;
}
}
}
}
}
}
}
v___jp_1670_:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1675_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__10, &l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___closed__10);
v___x_1676_ = l_Lean_indentExpr(v___y_1668_);
v___x_1677_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1675_);
lean_ctor_set(v___x_1677_, 1, v___x_1676_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1___redArg(v___x_1677_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_);
}
}
else
{
uint8_t v_tag_1731_; 
lean_dec(v_goal_1652_);
v_tag_1731_ = 1;
struct lean_results_1 _res = {v___y_1668_, v_tag_1731_};
return _res;
}
v___jp_1665_:
{
lean_object* v___x_1666_; uint8_t v_tag_1667_; 
v___x_1666_ = lean_box(0);
v_tag_1667_ = 0;
struct lean_results_1 _res = {v___x_1666_, v_tag_1667_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___boxed(lean_object* v_goal_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_){
_start:
{
lean_object* v_res_1745_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0(v_goal_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_);
v_res_1745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1745_, 0, _res.v0);
}
lean_dec(v___y_1743_);
lean_dec_ref(v___y_1742_);
lean_dec(v___y_1741_);
lean_dec_ref(v___y_1740_);
lean_dec(v___y_1739_);
lean_dec_ref(v___y_1738_);
lean_dec(v___y_1737_);
lean_dec_ref(v___y_1736_);
lean_dec(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
return v_res_1745_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introsExcessArgs(lean_object* v_goal_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_){
_start:
{
lean_object* v___f_1759_; 
lean_inc(v_goal_1746_);
v___f_1759_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_introsExcessArgs___lam__0___boxed), 13, 1);
lean_closure_set(v___f_1759_, 0, v_goal_1746_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg(v_goal_1746_, v___f_1759_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introsExcessArgs___boxed(lean_object* v_goal_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_, lean_object* v_a_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_){
_start:
{
lean_object* v_res_1775_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_introsExcessArgs(v_goal_1762_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_, v_a_1773_);
v_res_1775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1775_, 0, _res.v0);
}
lean_dec(v_a_1773_);
lean_dec_ref(v_a_1772_);
lean_dec(v_a_1771_);
lean_dec_ref(v_a_1770_);
lean_dec(v_a_1769_);
lean_dec_ref(v_a_1768_);
lean_dec(v_a_1767_);
lean_dec_ref(v_a_1766_);
lean_dec(v_a_1765_);
lean_dec(v_a_1764_);
lean_dec_ref(v_a_1763_);
return v_res_1775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___redArg(lean_object* v_mvarId_1776_, lean_object* v_val_1777_, lean_object* v___y_1778_){
_start:
{
lean_object* v___x_1780_; lean_object* v_mctx_1781_; lean_object* v_cache_1782_; lean_object* v_zetaDeltaFVarIds_1783_; lean_object* v_postponed_1784_; lean_object* v_diag_1785_; lean_object* v___x_1787_; uint8_t v_isShared_1788_; uint8_t v_isSharedCheck_1814_; 
v___x_1780_ = lean_st_ref_take(v___y_1778_);
v_mctx_1781_ = lean_ctor_get(v___x_1780_, 0);
v_cache_1782_ = lean_ctor_get(v___x_1780_, 1);
v_zetaDeltaFVarIds_1783_ = lean_ctor_get(v___x_1780_, 2);
v_postponed_1784_ = lean_ctor_get(v___x_1780_, 3);
v_diag_1785_ = lean_ctor_get(v___x_1780_, 4);
v_isSharedCheck_1814_ = !lean_is_exclusive(v___x_1780_);
if (v_isSharedCheck_1814_ == 0)
{
v___x_1787_ = v___x_1780_;
v_isShared_1788_ = v_isSharedCheck_1814_;
goto v_resetjp_1786_;
}
else
{
lean_inc(v_diag_1785_);
lean_inc(v_postponed_1784_);
lean_inc(v_zetaDeltaFVarIds_1783_);
lean_inc(v_cache_1782_);
lean_inc(v_mctx_1781_);
lean_dec(v___x_1780_);
v___x_1787_ = lean_box(0);
v_isShared_1788_ = v_isSharedCheck_1814_;
goto v_resetjp_1786_;
}
v_resetjp_1786_:
{
lean_object* v_depth_1789_; lean_object* v_levelAssignDepth_1790_; lean_object* v_lmvarCounter_1791_; lean_object* v_mvarCounter_1792_; lean_object* v_lDecls_1793_; lean_object* v_decls_1794_; lean_object* v_userNames_1795_; lean_object* v_lAssignment_1796_; lean_object* v_eAssignment_1797_; lean_object* v_dAssignment_1798_; lean_object* v_instanceTypedMVars_1799_; lean_object* v___x_1801_; uint8_t v_isShared_1802_; uint8_t v_isSharedCheck_1813_; 
v_depth_1789_ = lean_ctor_get(v_mctx_1781_, 0);
v_levelAssignDepth_1790_ = lean_ctor_get(v_mctx_1781_, 1);
v_lmvarCounter_1791_ = lean_ctor_get(v_mctx_1781_, 2);
v_mvarCounter_1792_ = lean_ctor_get(v_mctx_1781_, 3);
v_lDecls_1793_ = lean_ctor_get(v_mctx_1781_, 4);
v_decls_1794_ = lean_ctor_get(v_mctx_1781_, 5);
v_userNames_1795_ = lean_ctor_get(v_mctx_1781_, 6);
v_lAssignment_1796_ = lean_ctor_get(v_mctx_1781_, 7);
v_eAssignment_1797_ = lean_ctor_get(v_mctx_1781_, 8);
v_dAssignment_1798_ = lean_ctor_get(v_mctx_1781_, 9);
v_instanceTypedMVars_1799_ = lean_ctor_get(v_mctx_1781_, 10);
v_isSharedCheck_1813_ = !lean_is_exclusive(v_mctx_1781_);
if (v_isSharedCheck_1813_ == 0)
{
v___x_1801_ = v_mctx_1781_;
v_isShared_1802_ = v_isSharedCheck_1813_;
goto v_resetjp_1800_;
}
else
{
lean_inc(v_instanceTypedMVars_1799_);
lean_inc(v_dAssignment_1798_);
lean_inc(v_eAssignment_1797_);
lean_inc(v_lAssignment_1796_);
lean_inc(v_userNames_1795_);
lean_inc(v_decls_1794_);
lean_inc(v_lDecls_1793_);
lean_inc(v_mvarCounter_1792_);
lean_inc(v_lmvarCounter_1791_);
lean_inc(v_levelAssignDepth_1790_);
lean_inc(v_depth_1789_);
lean_dec(v_mctx_1781_);
v___x_1801_ = lean_box(0);
v_isShared_1802_ = v_isSharedCheck_1813_;
goto v_resetjp_1800_;
}
v_resetjp_1800_:
{
lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1806_; 
v___x_1803_ = lean_box(0);
v___x_1804_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetDefEqFast_spec__0_spec__0___redArg(v_eAssignment_1797_, v_mvarId_1776_, v_val_1777_);
if (v_isShared_1802_ == 0)
{
lean_ctor_set(v___x_1801_, 8, v___x_1804_);
v___x_1806_ = v___x_1801_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1812_; 
v_reuseFailAlloc_1812_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1812_, 0, v_depth_1789_);
lean_ctor_set(v_reuseFailAlloc_1812_, 1, v_levelAssignDepth_1790_);
lean_ctor_set(v_reuseFailAlloc_1812_, 2, v_lmvarCounter_1791_);
lean_ctor_set(v_reuseFailAlloc_1812_, 3, v_mvarCounter_1792_);
lean_ctor_set(v_reuseFailAlloc_1812_, 4, v_lDecls_1793_);
lean_ctor_set(v_reuseFailAlloc_1812_, 5, v_decls_1794_);
lean_ctor_set(v_reuseFailAlloc_1812_, 6, v_userNames_1795_);
lean_ctor_set(v_reuseFailAlloc_1812_, 7, v_lAssignment_1796_);
lean_ctor_set(v_reuseFailAlloc_1812_, 8, v___x_1804_);
lean_ctor_set(v_reuseFailAlloc_1812_, 9, v_dAssignment_1798_);
lean_ctor_set(v_reuseFailAlloc_1812_, 10, v_instanceTypedMVars_1799_);
v___x_1806_ = v_reuseFailAlloc_1812_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
lean_object* v___x_1808_; 
if (v_isShared_1788_ == 0)
{
lean_ctor_set(v___x_1787_, 0, v___x_1806_);
v___x_1808_ = v___x_1787_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1811_; 
v_reuseFailAlloc_1811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1811_, 0, v___x_1806_);
lean_ctor_set(v_reuseFailAlloc_1811_, 1, v_cache_1782_);
lean_ctor_set(v_reuseFailAlloc_1811_, 2, v_zetaDeltaFVarIds_1783_);
lean_ctor_set(v_reuseFailAlloc_1811_, 3, v_postponed_1784_);
lean_ctor_set(v_reuseFailAlloc_1811_, 4, v_diag_1785_);
v___x_1808_ = v_reuseFailAlloc_1811_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
lean_object* v___x_1809_; uint8_t v_tag_1810_; 
v___x_1809_ = lean_st_ref_put(v___y_1778_, v___x_1808_);
v_tag_1810_ = 0;
struct lean_results_1 _res = {v___x_1803_, v_tag_1810_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___redArg___boxed(lean_object* v_mvarId_1815_, lean_object* v_val_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_){
_start:
{
lean_object* v_res_1819_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___redArg(v_mvarId_1815_, v_val_1816_, v___y_1817_);
v_res_1819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1819_, 0, _res.v0);
}
lean_dec(v___y_1817_);
return v_res_1819_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1821_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__0));
v___x_1822_ = l_Lean_stringToMessageData(v___x_1821_);
return v___x_1822_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__4(void){
_start:
{
lean_object* v___x_1825_; lean_object* v___x_1826_; 
v___x_1825_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__3));
v___x_1826_ = l_Lean_stringToMessageData(v___x_1825_);
return v___x_1826_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__13(void){
_start:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; 
v___x_1840_ = lean_box(0);
v___x_1841_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__8));
v___x_1842_ = l_Lean_mkConst(v___x_1841_, v___x_1840_);
return v___x_1842_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__16(void){
_start:
{
lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; 
v___x_1847_ = lean_box(0);
v___x_1848_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__15));
v___x_1849_ = l_Lean_mkConst(v___x_1848_, v___x_1847_);
return v___x_1849_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__19(void){
_start:
{
lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; 
v___x_1854_ = lean_box(0);
v___x_1855_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__18));
v___x_1856_ = l_Lean_mkConst(v___x_1855_, v___x_1854_);
return v___x_1856_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__21(void){
_start:
{
lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; 
v___x_1860_ = lean_box(0);
v___x_1861_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__20));
v___x_1862_ = l_Lean_mkConst(v___x_1861_, v___x_1860_);
return v___x_1862_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0(lean_object* v_goal_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_){
_start:
{
lean_object* v___y_1877_; uint8_t v___y_1878_; lean_object* v___y_1879_; lean_object* v___y_1880_; lean_object* v___y_1881_; lean_object* v___y_1882_; lean_object* v___y_1883_; lean_object* v_g_1896_; lean_object* v_fst_1900_; lean_object* v_snd_1901_; lean_object* v___y_2008_; uint8_t v___y_2009_; 
lean_inc(v_goal_1863_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_1863_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_2008_ = _res.v0;
v___y_2009_ = _res.v1;
}
if (v___y_2009_ == 0)
{
lean_object* v___y_2010_; uint8_t v___y_2011_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS(v___y_2008_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_2010_ = _res.v0;
v___y_2011_ = _res.v1;
}
if (v___y_2011_ == 0)
{
lean_object* v___y_2012_; uint8_t v___y_2013_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_reduceHead_x3f(v___y_2010_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_2012_ = _res.v0;
v___y_2013_ = _res.v1;
}
if (v___y_2013_ == 0)
{
if (!lean_is_scalar(v___y_2012_))
{
lean_object* v_val_2014_; lean_object* v___y_2015_; uint8_t v___y_2016_; 
lean_dec(v___y_2010_);
v_val_2014_ = lean_ctor_get(v___y_2012_, 0);
lean_inc_n(v_val_2014_, 2);
lean_dec_ref_known(v___y_2012_, 1);
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEqFast(v_goal_1863_, v_val_2014_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_2015_ = _res.v0;
v___y_2016_ = _res.v1;
}
if (v___y_2016_ == 0)
{
v_fst_1900_ = v___y_2015_;
v_snd_1901_ = v_val_2014_;
goto v___jp_1899_;
}
else
{
uint8_t v_tag_2017_; 
lean_dec(v_val_2014_);
v_tag_2017_ = 1;
struct lean_results_1 _res = {v___y_2015_, v_tag_2017_};
return _res;
}
}
else
{
v_fst_1900_ = v_goal_1863_;
v_snd_1901_ = v___y_2010_;
goto v___jp_1899_;
}
}
else
{
uint8_t v_tag_2018_; 
lean_dec(v___y_2010_);
lean_dec(v_goal_1863_);
v_tag_2018_ = 1;
struct lean_results_1 _res = {v___y_2012_, v_tag_2018_};
return _res;
}
}
else
{
uint8_t v_tag_2019_; 
lean_dec(v_goal_1863_);
v_tag_2019_ = 1;
struct lean_results_1 _res = {v___y_2010_, v_tag_2019_};
return _res;
}
}
else
{
uint8_t v_tag_2020_; 
lean_dec(v_goal_1863_);
v_tag_2020_ = 1;
struct lean_results_1 _res = {v___y_2008_, v_tag_2020_};
return _res;
}
v___jp_1876_:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; 
v___x_1884_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__1, &l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__1);
v___x_1885_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__2));
lean_inc_ref(v___y_1879_);
v___x_1886_ = l_Lean_Name_mkStr2(v___y_1879_, v___x_1885_);
v___x_1887_ = l_Lean_MessageData_ofConstName(v___x_1886_, v___y_1878_);
v___x_1888_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1888_, 0, v___x_1884_);
lean_ctor_set(v___x_1888_, 1, v___x_1887_);
v___x_1889_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__4, &l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__4_once, _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__4);
v___x_1890_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1888_);
lean_ctor_set(v___x_1890_, 1, v___x_1889_);
v___x_1891_ = l_Lean_indentExpr(v___y_1877_);
v___x_1892_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1892_, 0, v___x_1890_);
lean_ctor_set(v___x_1892_, 1, v___x_1891_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked_spec__1___redArg(v___x_1892_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_);
}
v___jp_1895_:
{
lean_object* v___x_1897_; uint8_t v_tag_1898_; 
v___x_1897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1897_, 0, v_g_1896_);
v_tag_1898_ = 0;
struct lean_results_1 _res = {v___x_1897_, v_tag_1898_};
return _res;
}
v___jp_1899_:
{
lean_object* v___x_1902_; uint8_t v___x_1903_; 
v___x_1902_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__6));
v___x_1903_ = l_Lean_Expr_isAppOf(v_snd_1901_, v___x_1902_);
if (v___x_1903_ == 0)
{
lean_object* v___x_1904_; lean_object* v___x_1905_; uint8_t v___x_1906_; 
v___x_1904_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__7));
v___x_1905_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__8));
v___x_1906_ = l_Lean_Expr_isAppOf(v_snd_1901_, v___x_1905_);
if (v___x_1906_ == 0)
{
lean_object* v___x_1907_; lean_object* v___x_1908_; uint8_t v___x_1909_; 
v___x_1907_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__10));
v___x_1908_ = lean_unsigned_to_nat(3u);
v___x_1909_ = l_Lean_Expr_isAppOfArity(v_snd_1901_, v___x_1907_, v___x_1908_);
if (v___x_1909_ == 0)
{
lean_object* v___x_1910_; uint8_t v_tag_1911_; 
lean_dec_ref(v_snd_1901_);
v___x_1910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1910_, 0, v_fst_1900_);
v_tag_1911_ = 0;
struct lean_results_1 _res = {v___x_1910_, v_tag_1911_};
return _res;
}
else
{
lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___y_1917_; uint8_t v___y_1918_; 
v___x_1912_ = l_Lean_Expr_appFn_x21(v_snd_1901_);
v___x_1913_ = l_Lean_Expr_appFn_x21(v___x_1912_);
v___x_1914_ = l_Lean_Expr_appArg_x21(v___x_1913_);
lean_dec_ref(v___x_1913_);
v___x_1915_ = l_Lean_Expr_appArg_x21(v___x_1912_);
lean_dec_ref(v___x_1912_);
v___x_1916_ = l_Lean_Expr_appArg_x21(v_snd_1901_);
lean_dec_ref(v_snd_1901_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_reduceHead(v___x_1915_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1917_ = _res.v0;
v___y_1918_ = _res.v1;
}
if (v___y_1918_ == 0)
{
lean_object* v___y_1919_; uint8_t v___y_1920_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_reduceHead(v___x_1916_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1919_ = _res.v0;
v___y_1920_ = _res.v1;
}
if (v___y_1920_ == 0)
{
lean_object* v___y_1921_; uint8_t v___y_1922_; 
lean_inc_ref(v___x_1914_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_1914_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1921_ = _res.v0;
v___y_1922_ = _res.v1;
}
if (v___y_1922_ == 0)
{
lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___y_1927_; uint8_t v___y_1928_; 
v___x_1923_ = lean_box(0);
v___x_1924_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1924_, 0, v___y_1921_);
lean_ctor_set(v___x_1924_, 1, v___x_1923_);
v___x_1925_ = l_Lean_mkConst(v___x_1907_, v___x_1924_);
lean_inc(v___y_1919_);
lean_inc(v___y_1917_);
lean_inc_ref(v___x_1914_);
v___x_1926_ = l_Lean_mkApp3(v___x_1925_, v___x_1914_, v___y_1917_, v___y_1919_);
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEqFast(v_fst_1900_, v___x_1926_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1927_ = _res.v0;
v___y_1928_ = _res.v1;
}
if (v___y_1928_ == 0)
{
lean_object* v___x_1929_; lean_object* v___y_1930_; uint8_t v___y_1931_; 
v___x_1929_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_introsHygienicN___lam__0___closed__0));
lean_inc(v___y_1917_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isDefEqS(v___y_1917_, v___y_1919_, v___x_1909_, v___x_1909_, v___x_1929_, v___x_1929_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1930_ = _res.v0;
v___y_1931_ = _res.v1;
}
if (v___y_1931_ == 0)
{
uint8_t v___x_1932_; 
v___x_1932_ = lean_unbox(v___y_1930_);
lean_dec(v___y_1930_);
if (v___x_1932_ == 0)
{
lean_object* v___x_1933_; uint8_t v_tag_1934_; 
lean_dec(v___y_1917_);
lean_dec_ref(v___x_1914_);
v___x_1933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1933_, 0, v___y_1927_);
v_tag_1934_ = 0;
struct lean_results_1 _res = {v___x_1933_, v_tag_1934_};
return _res;
}
else
{
lean_object* v___y_1935_; uint8_t v___y_1936_; 
lean_inc_ref(v___x_1914_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_1914_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1935_ = _res.v0;
v___y_1936_ = _res.v1;
}
if (v___y_1936_ == 0)
{
lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___y_1941_; uint8_t v___y_1942_; 
v___x_1937_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__12));
v___x_1938_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1938_, 0, v___y_1935_);
lean_ctor_set(v___x_1938_, 1, v___x_1923_);
v___x_1939_ = l_Lean_mkConst(v___x_1937_, v___x_1938_);
v___x_1940_ = l_Lean_mkAppB(v___x_1939_, v___x_1914_, v___y_1917_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___redArg(v___y_1927_, v___x_1940_, v___y_1872_);
v___y_1941_ = _res.v0;
v___y_1942_ = _res.v1;
}
if (v___y_1942_ == 0)
{
lean_object* v___x_1943_; uint8_t v_tag_1944_; 
lean_dec(v___y_1941_);
v___x_1943_ = lean_box(0);
v_tag_1944_ = 0;
struct lean_results_1 _res = {v___x_1943_, v_tag_1944_};
return _res;
}
else
{
uint8_t v_tag_1945_; 
v_tag_1945_ = 1;
struct lean_results_1 _res = {v___y_1941_, v_tag_1945_};
return _res;
}
}
else
{
uint8_t v_tag_1946_; 
lean_dec(v___y_1927_);
lean_dec(v___y_1917_);
lean_dec_ref(v___x_1914_);
v_tag_1946_ = 1;
struct lean_results_1 _res = {v___y_1935_, v_tag_1946_};
return _res;
}
}
}
else
{
uint8_t v_tag_1947_; 
lean_dec(v___y_1927_);
lean_dec(v___y_1917_);
lean_dec_ref(v___x_1914_);
v_tag_1947_ = 1;
struct lean_results_1 _res = {v___y_1930_, v_tag_1947_};
return _res;
}
}
else
{
uint8_t v_tag_1948_; 
lean_dec(v___y_1919_);
lean_dec(v___y_1917_);
lean_dec_ref(v___x_1914_);
v_tag_1948_ = 1;
struct lean_results_1 _res = {v___y_1927_, v_tag_1948_};
return _res;
}
}
else
{
uint8_t v_tag_1949_; 
lean_dec(v___y_1919_);
lean_dec(v___y_1917_);
lean_dec_ref(v___x_1914_);
lean_dec(v_fst_1900_);
v_tag_1949_ = 1;
struct lean_results_1 _res = {v___y_1921_, v_tag_1949_};
return _res;
}
}
else
{
uint8_t v_tag_1950_; 
lean_dec(v___y_1917_);
lean_dec_ref(v___x_1914_);
lean_dec(v_fst_1900_);
v_tag_1950_ = 1;
struct lean_results_1 _res = {v___y_1919_, v_tag_1950_};
return _res;
}
}
else
{
uint8_t v_tag_1951_; 
lean_dec_ref(v___x_1916_);
lean_dec_ref(v___x_1914_);
lean_dec(v_fst_1900_);
v_tag_1951_ = 1;
struct lean_results_1 _res = {v___y_1917_, v_tag_1951_};
return _res;
}
}
}
else
{
lean_object* v_backwardRules_1952_; lean_object* v_andIntro_1953_; lean_object* v___x_1954_; lean_object* v___y_1955_; uint8_t v___y_1956_; 
v_backwardRules_1952_ = lean_ctor_get(v___y_1864_, 0);
v_andIntro_1953_ = lean_ctor_get(v_backwardRules_1952_, 8);
v___x_1954_ = lean_box(0);
lean_inc_ref(v_andIntro_1953_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked(v_andIntro_1953_, v_fst_1900_, v___x_1954_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1955_ = _res.v0;
v___y_1956_ = _res.v1;
}
if (v___y_1956_ == 0)
{
if (lean_obj_tag(v___y_1955_) == 1)
{
lean_object* v_mvarIds_1957_; 
v_mvarIds_1957_ = lean_ctor_get(v___y_1955_, 0);
lean_inc(v_mvarIds_1957_);
lean_dec_ref_known(v___y_1955_, 1);
if (lean_obj_tag(v_mvarIds_1957_) == 1)
{
lean_object* v_tail_1958_; 
v_tail_1958_ = lean_ctor_get(v_mvarIds_1957_, 1);
lean_inc(v_tail_1958_);
if (lean_obj_tag(v_tail_1958_) == 1)
{
lean_object* v_tail_1959_; 
v_tail_1959_ = lean_ctor_get(v_tail_1958_, 1);
if (lean_obj_tag(v_tail_1959_) == 0)
{
lean_object* v_head_1960_; lean_object* v_head_1961_; lean_object* v___y_1962_; uint8_t v___y_1963_; 
lean_dec_ref(v_snd_1901_);
v_head_1960_ = lean_ctor_get(v_mvarIds_1957_, 0);
lean_inc(v_head_1960_);
lean_dec_ref_known(v_mvarIds_1957_, 2);
v_head_1961_ = lean_ctor_get(v_tail_1958_, 0);
lean_inc(v_head_1961_);
lean_dec_ref_known(v_tail_1958_, 2);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_cleanupVC(v_head_1960_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1962_ = _res.v0;
v___y_1963_ = _res.v1;
}
if (v___y_1963_ == 0)
{
lean_object* v___y_1964_; uint8_t v___y_1965_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_cleanupVC(v_head_1961_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1964_ = _res.v0;
v___y_1965_ = _res.v1;
}
if (v___y_1965_ == 0)
{
if (!lean_is_scalar(v___y_1962_))
{
if (!lean_is_scalar(v___y_1964_))
{
lean_object* v_val_1968_; lean_object* v_val_1969_; lean_object* v___x_1971_; uint8_t v_isShared_1972_; uint8_t v_isSharedCheck_2000_; 
v_val_1968_ = lean_ctor_get(v___y_1962_, 0);
lean_inc(v_val_1968_);
lean_dec_ref_known(v___y_1962_, 1);
v_val_1969_ = lean_ctor_get(v___y_1964_, 0);
v_isSharedCheck_2000_ = !lean_is_exclusive(v___y_1964_);
if (v_isSharedCheck_2000_ == 0)
{
v___x_1971_ = v___y_1964_;
v_isShared_1972_ = v_isSharedCheck_2000_;
goto v_resetjp_1970_;
}
else
{
lean_inc(v_val_1969_);
lean_dec(v___y_1964_);
v___x_1971_ = lean_box(0);
v_isShared_1972_ = v_isSharedCheck_2000_;
goto v_resetjp_1970_;
}
v_resetjp_1970_:
{
lean_object* v___y_1973_; uint8_t v___y_1974_; 
lean_inc(v_val_1968_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_val_1968_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1973_ = _res.v0;
v___y_1974_ = _res.v1;
}
if (v___y_1974_ == 0)
{
lean_object* v___y_1975_; uint8_t v___y_1976_; 
lean_inc(v_val_1969_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_val_1969_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1975_ = _res.v0;
v___y_1976_ = _res.v1;
}
if (v___y_1976_ == 0)
{
lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___y_1980_; uint8_t v___y_1981_; 
v___x_1977_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__13, &l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__13_once, _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__13);
lean_inc(v___y_1975_);
lean_inc(v___y_1973_);
v___x_1978_ = l_Lean_mkAppB(v___x_1977_, v___y_1973_, v___y_1975_);
v___x_1979_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_1978_, v___x_1979_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v___y_1980_ = _res.v0;
v___y_1981_ = _res.v1;
}
if (v___y_1981_ == 0)
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___y_1984_; uint8_t v___y_1985_; 
v___x_1982_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__16, &l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__16);
lean_inc(v___y_1980_);
lean_inc(v___y_1975_);
lean_inc(v___y_1973_);
v___x_1983_ = l_Lean_mkApp3(v___x_1982_, v___y_1973_, v___y_1975_, v___y_1980_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___redArg(v_val_1968_, v___x_1983_, v___y_1872_);
v___y_1984_ = _res.v0;
v___y_1985_ = _res.v1;
}
if (v___y_1985_ == 0)
{
lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___y_1988_; uint8_t v___y_1989_; 
lean_dec(v___y_1984_);
v___x_1986_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__19, &l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__19_once, _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__19);
lean_inc(v___y_1980_);
v___x_1987_ = l_Lean_mkApp3(v___x_1986_, v___y_1973_, v___y_1975_, v___y_1980_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___redArg(v_val_1969_, v___x_1987_, v___y_1872_);
v___y_1988_ = _res.v0;
v___y_1989_ = _res.v1;
}
if (v___y_1989_ == 0)
{
lean_object* v___x_1990_; lean_object* v___x_1992_; 
lean_dec(v___y_1988_);
v___x_1990_ = l_Lean_Expr_mvarId_x21(v___y_1980_);
lean_dec(v___y_1980_);
if (v_isShared_1972_ == 0)
{
lean_ctor_set(v___x_1971_, 0, v___x_1990_);
v___x_1992_ = v___x_1971_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v___x_1990_);
v___x_1992_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1991_;
}
v_reusejp_1991_:
{
uint8_t v_tag_1993_; 
v_tag_1993_ = 0;
struct lean_results_1 _res = {v___x_1992_, v_tag_1993_};
return _res;
}
}
else
{
uint8_t v_tag_1995_; 
lean_dec(v___y_1980_);
lean_del_object(v___x_1971_);
v_tag_1995_ = 1;
struct lean_results_1 _res = {v___y_1988_, v_tag_1995_};
return _res;
}
}
else
{
uint8_t v_tag_1996_; 
lean_dec(v___y_1980_);
lean_dec(v___y_1975_);
lean_dec(v___y_1973_);
lean_del_object(v___x_1971_);
lean_dec(v_val_1969_);
v_tag_1996_ = 1;
struct lean_results_1 _res = {v___y_1984_, v_tag_1996_};
return _res;
}
}
else
{
uint8_t v_tag_1997_; 
lean_dec(v___y_1975_);
lean_dec(v___y_1973_);
lean_del_object(v___x_1971_);
lean_dec(v_val_1969_);
lean_dec(v_val_1968_);
v_tag_1997_ = 1;
struct lean_results_1 _res = {v___y_1980_, v_tag_1997_};
return _res;
}
}
else
{
uint8_t v_tag_1998_; 
lean_dec(v___y_1973_);
lean_del_object(v___x_1971_);
lean_dec(v_val_1969_);
lean_dec(v_val_1968_);
v_tag_1998_ = 1;
struct lean_results_1 _res = {v___y_1975_, v_tag_1998_};
return _res;
}
}
else
{
uint8_t v_tag_1999_; 
lean_del_object(v___x_1971_);
lean_dec(v_val_1969_);
lean_dec(v_val_1968_);
v_tag_1999_ = 1;
struct lean_results_1 _res = {v___y_1973_, v_tag_1999_};
return _res;
}
}
}
else
{
lean_object* v_val_1967_; 
v_val_1967_ = lean_ctor_get(v___y_1962_, 0);
lean_inc(v_val_1967_);
lean_dec_ref_known(v___y_1962_, 1);
v_g_1896_ = v_val_1967_;
goto v___jp_1895_;
}
}
else
{
if (!lean_is_scalar(v___y_1964_))
{
lean_object* v_val_1966_; 
v_val_1966_ = lean_ctor_get(v___y_1964_, 0);
lean_inc(v_val_1966_);
lean_dec_ref_known(v___y_1964_, 1);
v_g_1896_ = v_val_1966_;
goto v___jp_1895_;
}
else
{
struct lean_results_1 _res = {v___y_1964_, v___y_1965_};
return _res;
}
}
}
else
{
lean_dec(v___y_1962_);
struct lean_results_1 _res = {v___y_1964_, v___y_1965_};
return _res;
}
}
else
{
lean_dec(v_head_1961_);
struct lean_results_1 _res = {v___y_1962_, v___y_1963_};
return _res;
}
}
else
{
lean_dec_ref_known(v_tail_1958_, 2);
lean_dec_ref_known(v_mvarIds_1957_, 2);
v___y_1877_ = v_snd_1901_;
v___y_1878_ = v___x_1903_;
v___y_1879_ = v___x_1904_;
v___y_1880_ = v___y_1871_;
v___y_1881_ = v___y_1872_;
v___y_1882_ = v___y_1873_;
v___y_1883_ = v___y_1874_;
goto v___jp_1876_;
}
}
else
{
lean_dec(v_tail_1958_);
lean_dec_ref_known(v_mvarIds_1957_, 2);
v___y_1877_ = v_snd_1901_;
v___y_1878_ = v___x_1903_;
v___y_1879_ = v___x_1904_;
v___y_1880_ = v___y_1871_;
v___y_1881_ = v___y_1872_;
v___y_1882_ = v___y_1873_;
v___y_1883_ = v___y_1874_;
goto v___jp_1876_;
}
}
else
{
lean_dec(v_mvarIds_1957_);
v___y_1877_ = v_snd_1901_;
v___y_1878_ = v___x_1903_;
v___y_1879_ = v___x_1904_;
v___y_1880_ = v___y_1871_;
v___y_1881_ = v___y_1872_;
v___y_1882_ = v___y_1873_;
v___y_1883_ = v___y_1874_;
goto v___jp_1876_;
}
}
else
{
lean_dec(v___y_1955_);
v___y_1877_ = v_snd_1901_;
v___y_1878_ = v___x_1903_;
v___y_1879_ = v___x_1904_;
v___y_1880_ = v___y_1871_;
v___y_1881_ = v___y_1872_;
v___y_1882_ = v___y_1873_;
v___y_1883_ = v___y_1874_;
goto v___jp_1876_;
}
}
else
{
uint8_t v_tag_2001_; 
lean_dec_ref(v_snd_1901_);
v_tag_2001_ = 1;
struct lean_results_1 _res = {v___y_1955_, v_tag_2001_};
return _res;
}
}
}
else
{
lean_object* v___x_2002_; lean_object* v___y_2003_; uint8_t v___y_2004_; 
lean_dec_ref(v_snd_1901_);
v___x_2002_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__21, &l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__21_once, _init_l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___closed__21);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___redArg(v_fst_1900_, v___x_2002_, v___y_1872_);
v___y_2003_ = _res.v0;
v___y_2004_ = _res.v1;
}
if (v___y_2004_ == 0)
{
lean_object* v___x_2005_; uint8_t v_tag_2006_; 
lean_dec(v___y_2003_);
v___x_2005_ = lean_box(0);
v_tag_2006_ = 0;
struct lean_results_1 _res = {v___x_2005_, v_tag_2006_};
return _res;
}
else
{
uint8_t v_tag_2007_; 
v_tag_2007_ = 1;
struct lean_results_1 _res = {v___y_2003_, v_tag_2007_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___boxed(lean_object* v_goal_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_){
_start:
{
lean_object* v_res_2034_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0(v_goal_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_);
v_res_2034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2034_, 0, _res.v0);
}
lean_dec(v___y_2032_);
lean_dec_ref(v___y_2031_);
lean_dec(v___y_2030_);
lean_dec_ref(v___y_2029_);
lean_dec(v___y_2028_);
lean_dec_ref(v___y_2027_);
lean_dec(v___y_2026_);
lean_dec_ref(v___y_2025_);
lean_dec(v___y_2024_);
lean_dec(v___y_2023_);
lean_dec_ref(v___y_2022_);
return v_res_2034_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_cleanupVC(lean_object* v_goal_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_){
_start:
{
lean_object* v___f_2048_; 
lean_inc(v_goal_2035_);
v___f_2048_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_cleanupVC___lam__0___boxed), 13, 1);
lean_closure_set(v___f_2048_, 0, v_goal_2035_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_introsHygienicN_spec__1___redArg(v_goal_2035_, v___f_2048_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC___boxed(lean_object* v_goal_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_){
_start:
{
lean_object* v_res_2064_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_cleanupVC(v_goal_2051_, v_a_2052_, v_a_2053_, v_a_2054_, v_a_2055_, v_a_2056_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_);
v_res_2064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2064_, 0, _res.v0);
}
lean_dec(v_a_2062_);
lean_dec_ref(v_a_2061_);
lean_dec(v_a_2060_);
lean_dec_ref(v_a_2059_);
lean_dec(v_a_2058_);
lean_dec_ref(v_a_2057_);
lean_dec(v_a_2056_);
lean_dec_ref(v_a_2055_);
lean_dec(v_a_2054_);
lean_dec(v_a_2053_);
lean_dec_ref(v_a_2052_);
return v_res_2064_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0(lean_object* v_mvarId_2065_, lean_object* v_val_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___redArg(v_mvarId_2065_, v_val_2066_, v___y_2075_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0___boxed(lean_object* v_mvarId_2081_, lean_object* v_val_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_){
_start:
{
lean_object* v_res_2095_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_cleanupVC_spec__0(v_mvarId_2081_, v_val_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_, v___y_2093_);
v_res_2095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2095_, 0, _res.v0);
}
lean_dec(v___y_2093_);
lean_dec_ref(v___y_2092_);
lean_dec(v___y_2091_);
lean_dec_ref(v___y_2090_);
lean_dec(v___y_2089_);
lean_dec_ref(v___y_2088_);
lean_dec(v___y_2087_);
lean_dec_ref(v___y_2086_);
lean_dec(v___y_2085_);
lean_dec(v___y_2084_);
lean_dec_ref(v___y_2083_);
return v_res_2095_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Context(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Reduce(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Intro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Goal(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Telescope(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Context(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Goal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Telescope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_VCGen_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_VCGen_Context(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_VCGen_Reduce(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Intro(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Goal(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Telescope(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_VCGen_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_VCGen_Context(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_VCGen_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Goal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Telescope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_VCGen_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_VCGen_Util(builtin);
}
#ifdef __cplusplus
}
#endif
