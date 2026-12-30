// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Normalize.Basic
// Imports: public import Lean.Meta.Tactic.BVDecide.Attr public import Std.Tactic.BVDecide.Syntax public import Lean.Meta.Sym.ExprPtr public import Lean.Meta.Sym.SymM public import Lean.Meta.Sym.Simp.SimpM public import Lean.Meta.Sym.AlphaShareBuilder import Lean.Meta.Sym.InferType import Lean.Meta.Sym.InstantiateMVarsS public import Lean.Meta.Sym.DSimp.DSimpM import Lean.Meta.Sym.DSimp.Result public import Lean.Meta.Tactic.Grind.Types public import Lean.Meta.Tactic.Grind.BVDecide.Types public import Lean.Meta.Tactic.BVDecide.TacticContext public import Lean.Meta.Tactic.BVDecide.Normalize.Hyp public import Lean.Meta.Tactic.BVDecide.EPR.Basic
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
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Name_hash___override___boxed(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Meta_Sym_DSimp_dsimp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_DSimp_DSimpM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_DSimp_Result_getResultExpr(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_closeGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_assignFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadExceptOfEIO___redArg();
lean_object* l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(lean_object*);
lean_object* l_Lean_instMonadAlwaysExceptReaderT___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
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
extern lean_object* l_Lean_Core_instMonadTraceCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadTraceOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instAddMessageContextMetaM;
lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_addTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_SimpM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlReaderT___redArg();
lean_object* l_instMonadControlStateRefT_x27___redArg();
lean_object* l_ReaderT_pure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfPure___redArg(lean_object*);
lean_object* l_instMonadControlTOfMonadControl___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfMonadControl___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_GoalM_runCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_withContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_instExceptToTraceResultBool___redArg___lam__0___boxed(lean_object*);
uint8_t l_Lean_Elab_Tactic_BVDecide_BVDecideConfig_needsIncremental(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_KVMap_instValueBool;
lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Option_get___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withDoneResult___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withDoneResult___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withDoneResult(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_hypTarget_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_hypTarget_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarIdTarget_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarIdTarget_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_grindTarget_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_grindTarget_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_simpleEnum_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_simpleEnum_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_enumWithDefault_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_enumWithDefault_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_getEnumInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_getEnumInfo___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_solve_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_solve_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_push_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_push_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_restrictedTypes(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_restrictedTypes___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_adjustConfig(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_adjustConfig___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_rewrite_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_rewrite_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_rewrite_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_rewrite_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ac_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ac_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ac_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ac_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_rewrite_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_rewrite_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_rewrite_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_rewrite_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_reduction_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_reduction_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_reduction_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_reduction_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_get(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_get___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_set(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_set___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_get(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_get___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_set(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_set___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mp"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(183, 66, 254, 161, 210, 133, 94, 78)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__2;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_hash___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__2;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__3;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__4;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__5;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__6;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__7;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__8;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__9;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__12 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__12_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__13;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__14;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__15;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__16;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__17;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__18;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__19;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__20;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__22 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__22_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__23 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__23_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__24 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__24_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__22_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__23_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__24_value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__26 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__26_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__26_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__27 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__27_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__29;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__30;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__31;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__32;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__33;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__34;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Learned hypothesis: "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__36 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__36_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "  ==>  "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__2___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__11___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Running pass: "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__2;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__3;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__4;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__5;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__6;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__7;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__8;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__9;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__10;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__11;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instExceptToTraceResultBool___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__12 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__12_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___boxed(lean_object**);
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Fixpoint iteration solved the goal"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__1_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "bv_decide"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Pipeline reached a fixpoint"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Rerunning pipeline"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withDoneResult___redArg___lam__0(lean_object* v_toPure_1_, lean_object* v_x_2_){
_start:
{
if (lean_ptr_tag(v_x_2_) == 0)
{
uint8_t v_contextDependent_3_; lean_object* v___x_5_; uint8_t v_isShared_6_; uint8_t v_isSharedCheck_12_; 
v_contextDependent_3_ = lean_ctor_get_uint8(v_x_2_, 1);
v_isSharedCheck_12_ = !lean_is_exclusive(v_x_2_);
if (v_isSharedCheck_12_ == 0)
{
v___x_5_ = v_x_2_;
v_isShared_6_ = v_isSharedCheck_12_;
goto v_resetjp_4_;
}
else
{
lean_dec(v_x_2_);
v___x_5_ = lean_box(0);
v_isShared_6_ = v_isSharedCheck_12_;
goto v_resetjp_4_;
}
v_resetjp_4_:
{
uint8_t v___x_7_; lean_object* v___x_9_; 
v___x_7_ = 1;
if (v_isShared_6_ == 0)
{
v___x_9_ = v___x_5_;
goto v_reusejp_8_;
}
else
{
lean_object* v_reuseFailAlloc_11_; 
v_reuseFailAlloc_11_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_11_, 1, v_contextDependent_3_);
v___x_9_ = v_reuseFailAlloc_11_;
goto v_reusejp_8_;
}
v_reusejp_8_:
{
lean_object* v___x_10_; 
lean_ctor_set_uint8(v___x_9_, 0, v___x_7_);
v___x_10_ = lean_apply_2(v_toPure_1_, lean_box(0), v___x_9_);
return v___x_10_;
}
}
}
else
{
lean_object* v_e_x27_13_; lean_object* v_proof_14_; uint8_t v_contextDependent_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v_e_x27_13_ = lean_ctor_get(v_x_2_, 0);
v_proof_14_ = lean_ctor_get(v_x_2_, 1);
v_contextDependent_15_ = lean_ctor_get_uint8(v_x_2_, sizeof(void*)*2 + 1);
v_isSharedCheck_24_ = !lean_is_exclusive(v_x_2_);
if (v_isSharedCheck_24_ == 0)
{
v___x_17_ = v_x_2_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_proof_14_);
lean_inc(v_e_x27_13_);
lean_dec(v_x_2_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
uint8_t v___x_19_; lean_object* v___x_21_; 
v___x_19_ = 1;
if (v_isShared_18_ == 0)
{
v___x_21_ = v___x_17_;
goto v_reusejp_20_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_e_x27_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_proof_14_);
lean_ctor_set_uint8(v_reuseFailAlloc_23_, sizeof(void*)*2 + 1, v_contextDependent_15_);
v___x_21_ = v_reuseFailAlloc_23_;
goto v_reusejp_20_;
}
v_reusejp_20_:
{
lean_object* v___x_22_; 
lean_ctor_set_uint8(v___x_21_, sizeof(void*)*2, v___x_19_);
v___x_22_ = lean_apply_2(v_toPure_1_, lean_box(0), v___x_21_);
return v___x_22_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withDoneResult___redArg(lean_object* v_inst_25_, lean_object* v_x_26_){
_start:
{
lean_object* v_toApplicative_27_; lean_object* v_toBind_28_; lean_object* v_toPure_29_; lean_object* v___f_30_; lean_object* v___x_31_; 
v_toApplicative_27_ = lean_ctor_get(v_inst_25_, 0);
lean_inc_ref(v_toApplicative_27_);
v_toBind_28_ = lean_ctor_get(v_inst_25_, 1);
lean_inc(v_toBind_28_);
lean_dec_ref(v_inst_25_);
v_toPure_29_ = lean_ctor_get(v_toApplicative_27_, 1);
lean_inc(v_toPure_29_);
lean_dec_ref(v_toApplicative_27_);
v___f_30_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withDoneResult___redArg___lam__0), 2, 1);
lean_closure_set(v___f_30_, 0, v_toPure_29_);
v___x_31_ = lean_apply_4(v_toBind_28_, lean_box(0), lean_box(0), v_x_26_, v___f_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withDoneResult(lean_object* v_m_32_, lean_object* v_inst_33_, lean_object* v_x_34_){
_start:
{
lean_object* v_toApplicative_35_; lean_object* v_toBind_36_; lean_object* v_toPure_37_; lean_object* v___f_38_; lean_object* v___x_39_; 
v_toApplicative_35_ = lean_ctor_get(v_inst_33_, 0);
lean_inc_ref(v_toApplicative_35_);
v_toBind_36_ = lean_ctor_get(v_inst_33_, 1);
lean_inc(v_toBind_36_);
lean_dec_ref(v_inst_33_);
v_toPure_37_ = lean_ctor_get(v_toApplicative_35_, 1);
lean_inc(v_toPure_37_);
lean_dec_ref(v_toApplicative_35_);
v___f_38_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withDoneResult___redArg___lam__0), 2, 1);
lean_closure_set(v___f_38_, 0, v_toPure_37_);
v___x_39_ = lean_apply_4(v_toBind_36_, lean_box(0), lean_box(0), v_x_34_, v___f_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorIdx___impl(lean_object* v_x_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = lean_obj_tag_nat(v_x_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorIdx___impl___boxed(lean_object* v_x_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorIdx___impl(v_x_42_);
lean_dec_ref(v_x_42_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim___redArg(lean_object* v_t_44_, lean_object* v_k_45_){
_start:
{
switch(lean_ptr_tag(v_t_44_))
{
case 0:
{
lean_object* v_mvar_46_; lean_object* v_hyps_47_; lean_object* v___x_48_; 
v_mvar_46_ = lean_ctor_get(v_t_44_, 0);
lean_inc(v_mvar_46_);
v_hyps_47_ = lean_ctor_get(v_t_44_, 1);
lean_inc_ref(v_hyps_47_);
lean_dec_ref_known(v_t_44_, 2);
v___x_48_ = lean_apply_2(v_k_45_, v_mvar_46_, v_hyps_47_);
return v___x_48_;
}
case 1:
{
lean_object* v_mvar_49_; lean_object* v___x_50_; 
v_mvar_49_ = lean_ctor_get(v_t_44_, 0);
lean_inc(v_mvar_49_);
lean_dec_ref_known(v_t_44_, 1);
v___x_50_ = lean_apply_1(v_k_45_, v_mvar_49_);
return v___x_50_;
}
case 2:
{
lean_object* v_goal_51_; lean_object* v___x_52_; 
v_goal_51_ = lean_ctor_get(v_t_44_, 0);
lean_inc_ref(v_goal_51_);
lean_dec_ref_known(v_t_44_, 1);
v___x_52_ = lean_apply_1(v_k_45_, v_goal_51_);
return v___x_52_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim(lean_object* v_motive_53_, lean_object* v_ctorIdx_54_, lean_object* v_t_55_, lean_object* v_h_56_, lean_object* v_k_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim___redArg(v_t_55_, v_k_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim___boxed(lean_object* v_motive_59_, lean_object* v_ctorIdx_60_, lean_object* v_t_61_, lean_object* v_h_62_, lean_object* v_k_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim(v_motive_59_, v_ctorIdx_60_, v_t_61_, v_h_62_, v_k_63_);
lean_dec(v_ctorIdx_60_);
return v_res_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_hypTarget_elim___redArg(lean_object* v_t_65_, lean_object* v_hypTarget_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim___redArg(v_t_65_, v_hypTarget_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_hypTarget_elim(lean_object* v_motive_68_, lean_object* v_t_69_, lean_object* v_h_70_, lean_object* v_hypTarget_71_){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim___redArg(v_t_69_, v_hypTarget_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarIdTarget_elim___redArg(lean_object* v_t_73_, lean_object* v_mvarIdTarget_74_){
_start:
{
lean_object* v___x_75_; 
v___x_75_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim___redArg(v_t_73_, v_mvarIdTarget_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarIdTarget_elim(lean_object* v_motive_76_, lean_object* v_t_77_, lean_object* v_h_78_, lean_object* v_mvarIdTarget_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim___redArg(v_t_77_, v_mvarIdTarget_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_grindTarget_elim___redArg(lean_object* v_t_81_, lean_object* v_grindTarget_82_){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim___redArg(v_t_81_, v_grindTarget_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_grindTarget_elim(lean_object* v_motive_84_, lean_object* v_t_85_, lean_object* v_h_86_, lean_object* v_grindTarget_87_){
_start:
{
lean_object* v___x_88_; 
v___x_88_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_ctorElim___redArg(v_t_85_, v_grindTarget_87_);
return v___x_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(lean_object* v_x_96_){
_start:
{
if (lean_ptr_tag(v_x_96_) == 2)
{
lean_object* v_goal_97_; lean_object* v_mvarId_98_; 
v_goal_97_ = lean_ctor_get(v_x_96_, 0);
v_mvarId_98_ = lean_ctor_get(v_goal_97_, 1);
lean_inc(v_mvarId_98_);
return v_mvarId_98_;
}
else
{
lean_object* v_mvar_99_; 
v_mvar_99_ = lean_ctor_get(v_x_96_, 0);
lean_inc(v_mvar_99_);
return v_mvar_99_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId___boxed(lean_object* v_x_100_){
_start:
{
lean_object* v_res_101_; 
v_res_101_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_x_100_);
lean_dec_ref(v_x_100_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorIdx___impl(lean_object* v_x_102_){
_start:
{
lean_object* v___x_103_; 
v___x_103_ = lean_obj_tag_nat(v_x_102_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorIdx___impl___boxed(lean_object* v_x_104_){
_start:
{
lean_object* v_res_105_; 
v_res_105_ = l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorIdx___impl(v_x_104_);
lean_dec_ref(v_x_104_);
return v_res_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim___redArg(lean_object* v_t_106_, lean_object* v_k_107_){
_start:
{
lean_object* v_info_108_; lean_object* v_ctors_109_; lean_object* v___x_110_; 
v_info_108_ = lean_ctor_get(v_t_106_, 0);
lean_inc_ref(v_info_108_);
v_ctors_109_ = lean_ctor_get(v_t_106_, 1);
lean_inc_ref(v_ctors_109_);
lean_dec_ref(v_t_106_);
v___x_110_ = lean_apply_2(v_k_107_, v_info_108_, v_ctors_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim(lean_object* v_motive_111_, lean_object* v_ctorIdx_112_, lean_object* v_t_113_, lean_object* v_h_114_, lean_object* v_k_115_){
_start:
{
lean_object* v___x_116_; 
v___x_116_ = l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim___redArg(v_t_113_, v_k_115_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim___boxed(lean_object* v_motive_117_, lean_object* v_ctorIdx_118_, lean_object* v_t_119_, lean_object* v_h_120_, lean_object* v_k_121_){
_start:
{
lean_object* v_res_122_; 
v_res_122_ = l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim(v_motive_117_, v_ctorIdx_118_, v_t_119_, v_h_120_, v_k_121_);
lean_dec(v_ctorIdx_118_);
return v_res_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_simpleEnum_elim___redArg(lean_object* v_t_123_, lean_object* v_simpleEnum_124_){
_start:
{
lean_object* v___x_125_; 
v___x_125_ = l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim___redArg(v_t_123_, v_simpleEnum_124_);
return v___x_125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_simpleEnum_elim(lean_object* v_motive_126_, lean_object* v_t_127_, lean_object* v_h_128_, lean_object* v_simpleEnum_129_){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim___redArg(v_t_127_, v_simpleEnum_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_enumWithDefault_elim___redArg(lean_object* v_t_131_, lean_object* v_enumWithDefault_132_){
_start:
{
lean_object* v___x_133_; 
v___x_133_ = l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim___redArg(v_t_131_, v_enumWithDefault_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_enumWithDefault_elim(lean_object* v_motive_134_, lean_object* v_t_135_, lean_object* v_h_136_, lean_object* v_enumWithDefault_137_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_ctorElim___redArg(v_t_135_, v_enumWithDefault_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_getEnumInfo(lean_object* v_x_139_){
_start:
{
lean_object* v_info_140_; 
v_info_140_ = lean_ctor_get(v_x_139_, 0);
lean_inc_ref(v_info_140_);
return v_info_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_getEnumInfo___boxed(lean_object* v_x_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l_Lean_Meta_Tactic_BVDecide_Normalize_MatchKind_getEnumInfo(v_x_141_);
lean_dec_ref(v_x_141_);
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorIdx___impl(lean_object* v_x_143_){
_start:
{
lean_object* v___x_144_; 
v___x_144_ = lean_obj_tag_nat(v_x_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorIdx___impl___boxed(lean_object* v_x_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorIdx___impl(v_x_145_);
lean_dec(v_x_145_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim___redArg(lean_object* v_t_147_, lean_object* v_k_148_){
_start:
{
if (!lean_is_scalar(v_t_147_))
{
lean_object* v_restrictedTypes_149_; lean_object* v___x_150_; 
v_restrictedTypes_149_ = lean_ctor_get(v_t_147_, 0);
lean_inc(v_restrictedTypes_149_);
lean_dec_ref_known(v_t_147_, 1);
v___x_150_ = lean_apply_1(v_k_148_, v_restrictedTypes_149_);
return v___x_150_;
}
else
{
return v_k_148_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim(lean_object* v_motive_151_, lean_object* v_ctorIdx_152_, lean_object* v_t_153_, lean_object* v_h_154_, lean_object* v_k_155_){
_start:
{
lean_object* v___x_156_; 
v___x_156_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim___redArg(v_t_153_, v_k_155_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim___boxed(lean_object* v_motive_157_, lean_object* v_ctorIdx_158_, lean_object* v_t_159_, lean_object* v_h_160_, lean_object* v_k_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim(v_motive_157_, v_ctorIdx_158_, v_t_159_, v_h_160_, v_k_161_);
lean_dec(v_ctorIdx_158_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_solve_elim___redArg(lean_object* v_t_163_, lean_object* v_solve_164_){
_start:
{
lean_object* v___x_165_; 
v___x_165_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim___redArg(v_t_163_, v_solve_164_);
return v___x_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_solve_elim(lean_object* v_motive_166_, lean_object* v_t_167_, lean_object* v_h_168_, lean_object* v_solve_169_){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim___redArg(v_t_167_, v_solve_169_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_push_elim___redArg(lean_object* v_t_171_, lean_object* v_push_172_){
_start:
{
lean_object* v___x_173_; 
v___x_173_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim___redArg(v_t_171_, v_push_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_push_elim(lean_object* v_motive_174_, lean_object* v_t_175_, lean_object* v_h_176_, lean_object* v_push_177_){
_start:
{
lean_object* v___x_178_; 
v___x_178_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_ctorElim___redArg(v_t_175_, v_push_177_);
return v___x_178_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(lean_object* v_x_179_){
_start:
{
if (!lean_is_scalar(v_x_179_))
{
uint8_t v___x_180_; 
v___x_180_ = 0;
return v___x_180_;
}
else
{
uint8_t v___x_181_; 
v___x_181_ = 1;
return v___x_181_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush___boxed(lean_object* v_x_182_){
_start:
{
uint8_t v_res_183_; lean_object* v_r_184_; 
v_res_183_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(v_x_182_);
lean_dec(v_x_182_);
v_r_184_ = lean_box(v_res_183_);
return v_r_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_restrictedTypes(lean_object* v_x_185_){
_start:
{
if (!lean_is_scalar(v_x_185_))
{
lean_object* v_restrictedTypes_186_; 
v_restrictedTypes_186_ = lean_ctor_get(v_x_185_, 0);
lean_inc(v_restrictedTypes_186_);
return v_restrictedTypes_186_;
}
else
{
lean_object* v___x_187_; 
v___x_187_ = lean_box(0);
return v___x_187_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_restrictedTypes___boxed(lean_object* v_x_188_){
_start:
{
lean_object* v_res_189_; 
v_res_189_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_restrictedTypes(v_x_188_);
lean_dec(v_x_188_);
return v_res_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_adjustConfig(lean_object* v_mode_190_, lean_object* v_config_191_){
_start:
{
if (!lean_is_scalar(v_mode_190_))
{
return v_config_191_;
}
else
{
lean_object* v_timeout_192_; uint8_t v_trimProofs_193_; uint8_t v_binaryProofs_194_; uint8_t v_acNf_195_; uint8_t v_graphviz_196_; lean_object* v_maxSteps_197_; uint8_t v_shortCircuit_198_; uint8_t v_solverMode_199_; uint8_t v_uf_200_; lean_object* v_cegarRounds_201_; uint8_t v_eprSymBreak_202_; uint8_t v_eprProjections_203_; uint8_t v_eprRepairStratification_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_212_; 
v_timeout_192_ = lean_ctor_get(v_config_191_, 0);
v_trimProofs_193_ = lean_ctor_get_uint8(v_config_191_, sizeof(void*)*3);
v_binaryProofs_194_ = lean_ctor_get_uint8(v_config_191_, sizeof(void*)*3 + 1);
v_acNf_195_ = lean_ctor_get_uint8(v_config_191_, sizeof(void*)*3 + 2);
v_graphviz_196_ = lean_ctor_get_uint8(v_config_191_, sizeof(void*)*3 + 8);
v_maxSteps_197_ = lean_ctor_get(v_config_191_, 1);
v_shortCircuit_198_ = lean_ctor_get_uint8(v_config_191_, sizeof(void*)*3 + 9);
v_solverMode_199_ = lean_ctor_get_uint8(v_config_191_, sizeof(void*)*3 + 10);
v_uf_200_ = lean_ctor_get_uint8(v_config_191_, sizeof(void*)*3 + 11);
v_cegarRounds_201_ = lean_ctor_get(v_config_191_, 2);
v_eprSymBreak_202_ = lean_ctor_get_uint8(v_config_191_, sizeof(void*)*3 + 13);
v_eprProjections_203_ = lean_ctor_get_uint8(v_config_191_, sizeof(void*)*3 + 14);
v_eprRepairStratification_204_ = lean_ctor_get_uint8(v_config_191_, sizeof(void*)*3 + 15);
v_isSharedCheck_212_ = !lean_is_exclusive(v_config_191_);
if (v_isSharedCheck_212_ == 0)
{
v___x_206_ = v_config_191_;
v_isShared_207_ = v_isSharedCheck_212_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_cegarRounds_201_);
lean_inc(v_maxSteps_197_);
lean_inc(v_timeout_192_);
lean_dec(v_config_191_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_212_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
uint8_t v___x_208_; lean_object* v___x_210_; 
v___x_208_ = 0;
if (v_isShared_207_ == 0)
{
v___x_210_ = v___x_206_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v_timeout_192_);
lean_ctor_set(v_reuseFailAlloc_211_, 1, v_maxSteps_197_);
lean_ctor_set(v_reuseFailAlloc_211_, 2, v_cegarRounds_201_);
lean_ctor_set_uint8(v_reuseFailAlloc_211_, sizeof(void*)*3, v_trimProofs_193_);
lean_ctor_set_uint8(v_reuseFailAlloc_211_, sizeof(void*)*3 + 1, v_binaryProofs_194_);
lean_ctor_set_uint8(v_reuseFailAlloc_211_, sizeof(void*)*3 + 2, v_acNf_195_);
lean_ctor_set_uint8(v_reuseFailAlloc_211_, sizeof(void*)*3 + 8, v_graphviz_196_);
lean_ctor_set_uint8(v_reuseFailAlloc_211_, sizeof(void*)*3 + 9, v_shortCircuit_198_);
lean_ctor_set_uint8(v_reuseFailAlloc_211_, sizeof(void*)*3 + 10, v_solverMode_199_);
lean_ctor_set_uint8(v_reuseFailAlloc_211_, sizeof(void*)*3 + 11, v_uf_200_);
lean_ctor_set_uint8(v_reuseFailAlloc_211_, sizeof(void*)*3 + 13, v_eprSymBreak_202_);
lean_ctor_set_uint8(v_reuseFailAlloc_211_, sizeof(void*)*3 + 14, v_eprProjections_203_);
lean_ctor_set_uint8(v_reuseFailAlloc_211_, sizeof(void*)*3 + 15, v_eprRepairStratification_204_);
v___x_210_ = v_reuseFailAlloc_211_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
lean_ctor_set_uint8(v___x_210_, sizeof(void*)*3 + 3, v___x_208_);
lean_ctor_set_uint8(v___x_210_, sizeof(void*)*3 + 4, v___x_208_);
lean_ctor_set_uint8(v___x_210_, sizeof(void*)*3 + 5, v___x_208_);
lean_ctor_set_uint8(v___x_210_, sizeof(void*)*3 + 6, v___x_208_);
lean_ctor_set_uint8(v___x_210_, sizeof(void*)*3 + 7, v___x_208_);
lean_ctor_set_uint8(v___x_210_, sizeof(void*)*3 + 12, v___x_208_);
return v___x_210_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_adjustConfig___boxed(lean_object* v_mode_213_, lean_object* v_config_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_adjustConfig(v_mode_213_, v_config_214_);
lean_dec(v_mode_213_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(lean_object* v_mode_216_, lean_object* v_config_217_, lean_object* v_keepCaches_218_){
_start:
{
uint8_t v___y_220_; 
if (!lean_is_scalar(v_keepCaches_218_))
{
lean_object* v_val_225_; uint8_t v___x_226_; 
v_val_225_ = lean_ctor_get(v_keepCaches_218_, 0);
v___x_226_ = lean_unbox(v_val_225_);
v___y_220_ = v___x_226_;
goto v___jp_219_;
}
else
{
uint8_t v___x_223_; 
v___x_223_ = l_Lean_Elab_Tactic_BVDecide_BVDecideConfig_needsIncremental(v_config_217_);
if (v___x_223_ == 0)
{
uint8_t v___x_224_; 
v___x_224_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(v_mode_216_);
v___y_220_ = v___x_224_;
goto v___jp_219_;
}
else
{
v___y_220_ = v___x_223_;
goto v___jp_219_;
}
}
v___jp_219_:
{
lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_221_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_adjustConfig(v_mode_216_, v_config_217_);
v___x_222_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_222_, 0, v___x_221_);
lean_ctor_set(v___x_222_, 1, v_mode_216_);
lean_ctor_set_uint8(v___x_222_, sizeof(void*)*2, v___y_220_);
return v___x_222_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new___boxed(lean_object* v_mode_227_, lean_object* v_config_228_, lean_object* v_keepCaches_229_){
_start:
{
lean_object* v_res_230_; 
v_res_230_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_227_, v_config_228_, v_keepCaches_229_);
lean_dec(v_keepCaches_229_);
return v_res_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(lean_object* v_ctx_231_){
_start:
{
lean_object* v_config_232_; lean_object* v_restrictedTypes_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v_config_232_ = lean_ctor_get(v_ctx_231_, 5);
lean_inc_ref(v_config_232_);
v_restrictedTypes_233_ = lean_ctor_get(v_ctx_231_, 6);
lean_inc(v_restrictedTypes_233_);
lean_dec_ref(v_ctx_231_);
v___x_234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_234_, 0, v_restrictedTypes_233_);
v___x_235_ = lean_box(0);
v___x_236_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v___x_234_, v_config_232_, v___x_235_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorIdx___impl(uint8_t v_x_237_){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = lean_box(v_x_237_);
v___x_239_ = lean_obj_tag_nat(v___x_238_);
lean_dec(v___x_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorIdx___impl___boxed(lean_object* v_x_240_){
_start:
{
uint8_t v_x_4__boxed_241_; lean_object* v_res_242_; 
v_x_4__boxed_241_ = lean_unbox(v_x_240_);
v_res_242_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorIdx___impl(v_x_4__boxed_241_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorElim___redArg(lean_object* v_k_243_){
_start:
{
lean_inc(v_k_243_);
return v_k_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorElim___redArg___boxed(lean_object* v_k_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorElim___redArg(v_k_244_);
lean_dec(v_k_244_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorElim(lean_object* v_motive_246_, lean_object* v_ctorIdx_247_, uint8_t v_t_248_, lean_object* v_h_249_, lean_object* v_k_250_){
_start:
{
lean_inc(v_k_250_);
return v_k_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorElim___boxed(lean_object* v_motive_251_, lean_object* v_ctorIdx_252_, lean_object* v_t_253_, lean_object* v_h_254_, lean_object* v_k_255_){
_start:
{
uint8_t v_t_boxed_256_; lean_object* v_res_257_; 
v_t_boxed_256_ = lean_unbox(v_t_253_);
v_res_257_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ctorElim(v_motive_251_, v_ctorIdx_252_, v_t_boxed_256_, v_h_254_, v_k_255_);
lean_dec(v_k_255_);
lean_dec(v_ctorIdx_252_);
return v_res_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_rewrite_elim___redArg(lean_object* v_rewrite_258_){
_start:
{
lean_inc(v_rewrite_258_);
return v_rewrite_258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_rewrite_elim___redArg___boxed(lean_object* v_rewrite_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_rewrite_elim___redArg(v_rewrite_259_);
lean_dec(v_rewrite_259_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_rewrite_elim(lean_object* v_motive_261_, uint8_t v_t_262_, lean_object* v_h_263_, lean_object* v_rewrite_264_){
_start:
{
lean_inc(v_rewrite_264_);
return v_rewrite_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_rewrite_elim___boxed(lean_object* v_motive_265_, lean_object* v_t_266_, lean_object* v_h_267_, lean_object* v_rewrite_268_){
_start:
{
uint8_t v_t_boxed_269_; lean_object* v_res_270_; 
v_t_boxed_269_ = lean_unbox(v_t_266_);
v_res_270_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_rewrite_elim(v_motive_265_, v_t_boxed_269_, v_h_267_, v_rewrite_268_);
lean_dec(v_rewrite_268_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ac_elim___redArg(lean_object* v_ac_271_){
_start:
{
lean_inc(v_ac_271_);
return v_ac_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ac_elim___redArg___boxed(lean_object* v_ac_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ac_elim___redArg(v_ac_272_);
lean_dec(v_ac_272_);
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ac_elim(lean_object* v_motive_274_, uint8_t v_t_275_, lean_object* v_h_276_, lean_object* v_ac_277_){
_start:
{
lean_inc(v_ac_277_);
return v_ac_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ac_elim___boxed(lean_object* v_motive_278_, lean_object* v_t_279_, lean_object* v_h_280_, lean_object* v_ac_281_){
_start:
{
uint8_t v_t_boxed_282_; lean_object* v_res_283_; 
v_t_boxed_282_ = lean_unbox(v_t_279_);
v_res_283_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_ac_elim(v_motive_278_, v_t_boxed_282_, v_h_280_, v_ac_281_);
lean_dec(v_ac_281_);
return v_res_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorIdx___impl(uint8_t v_x_284_){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = lean_box(v_x_284_);
v___x_286_ = lean_obj_tag_nat(v___x_285_);
lean_dec(v___x_285_);
return v___x_286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorIdx___impl___boxed(lean_object* v_x_287_){
_start:
{
uint8_t v_x_4__boxed_288_; lean_object* v_res_289_; 
v_x_4__boxed_288_ = lean_unbox(v_x_287_);
v_res_289_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorIdx___impl(v_x_4__boxed_288_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorElim___redArg(lean_object* v_k_290_){
_start:
{
lean_inc(v_k_290_);
return v_k_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorElim___redArg___boxed(lean_object* v_k_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorElim___redArg(v_k_291_);
lean_dec(v_k_291_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorElim(lean_object* v_motive_293_, lean_object* v_ctorIdx_294_, uint8_t v_t_295_, lean_object* v_h_296_, lean_object* v_k_297_){
_start:
{
lean_inc(v_k_297_);
return v_k_297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorElim___boxed(lean_object* v_motive_298_, lean_object* v_ctorIdx_299_, lean_object* v_t_300_, lean_object* v_h_301_, lean_object* v_k_302_){
_start:
{
uint8_t v_t_boxed_303_; lean_object* v_res_304_; 
v_t_boxed_303_ = lean_unbox(v_t_300_);
v_res_304_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_ctorElim(v_motive_298_, v_ctorIdx_299_, v_t_boxed_303_, v_h_301_, v_k_302_);
lean_dec(v_k_302_);
lean_dec(v_ctorIdx_299_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_rewrite_elim___redArg(lean_object* v_rewrite_305_){
_start:
{
lean_inc(v_rewrite_305_);
return v_rewrite_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_rewrite_elim___redArg___boxed(lean_object* v_rewrite_306_){
_start:
{
lean_object* v_res_307_; 
v_res_307_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_rewrite_elim___redArg(v_rewrite_306_);
lean_dec(v_rewrite_306_);
return v_res_307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_rewrite_elim(lean_object* v_motive_308_, uint8_t v_t_309_, lean_object* v_h_310_, lean_object* v_rewrite_311_){
_start:
{
lean_inc(v_rewrite_311_);
return v_rewrite_311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_rewrite_elim___boxed(lean_object* v_motive_312_, lean_object* v_t_313_, lean_object* v_h_314_, lean_object* v_rewrite_315_){
_start:
{
uint8_t v_t_boxed_316_; lean_object* v_res_317_; 
v_t_boxed_316_ = lean_unbox(v_t_313_);
v_res_317_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_rewrite_elim(v_motive_312_, v_t_boxed_316_, v_h_314_, v_rewrite_315_);
lean_dec(v_rewrite_315_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_reduction_elim___redArg(lean_object* v_reduction_318_){
_start:
{
lean_inc(v_reduction_318_);
return v_reduction_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_reduction_elim___redArg___boxed(lean_object* v_reduction_319_){
_start:
{
lean_object* v_res_320_; 
v_res_320_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_reduction_elim___redArg(v_reduction_319_);
lean_dec(v_reduction_319_);
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_reduction_elim(lean_object* v_motive_321_, uint8_t v_t_322_, lean_object* v_h_323_, lean_object* v_reduction_324_){
_start:
{
lean_inc(v_reduction_324_);
return v_reduction_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_reduction_elim___boxed(lean_object* v_motive_325_, lean_object* v_t_326_, lean_object* v_h_327_, lean_object* v_reduction_328_){
_start:
{
uint8_t v_t_boxed_329_; lean_object* v_res_330_; 
v_t_boxed_329_ = lean_unbox(v_t_326_);
v_res_330_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_reduction_elim(v_motive_325_, v_t_boxed_329_, v_h_327_, v_reduction_328_);
lean_dec(v_reduction_328_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_get(uint8_t v_x_331_, lean_object* v_x_332_){
_start:
{
if (v_x_331_ == 0)
{
lean_object* v_rewriteSimp_333_; 
v_rewriteSimp_333_ = lean_ctor_get(v_x_332_, 1);
lean_inc_ref(v_rewriteSimp_333_);
return v_rewriteSimp_333_;
}
else
{
lean_object* v_ac_334_; 
v_ac_334_ = lean_ctor_get(v_x_332_, 3);
lean_inc_ref(v_ac_334_);
return v_ac_334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_get___boxed(lean_object* v_x_335_, lean_object* v_x_336_){
_start:
{
uint8_t v_x_15__boxed_337_; lean_object* v_res_338_; 
v_x_15__boxed_337_ = lean_unbox(v_x_335_);
v_res_338_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_get(v_x_15__boxed_337_, v_x_336_);
lean_dec_ref(v_x_336_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_set(uint8_t v_x_339_, lean_object* v_x_340_, lean_object* v_x_341_){
_start:
{
if (v_x_339_ == 0)
{
lean_object* v_reduction_342_; lean_object* v_rewriteDSimp_343_; lean_object* v_ac_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_351_; 
v_reduction_342_ = lean_ctor_get(v_x_341_, 0);
v_rewriteDSimp_343_ = lean_ctor_get(v_x_341_, 2);
v_ac_344_ = lean_ctor_get(v_x_341_, 3);
v_isSharedCheck_351_ = !lean_is_exclusive(v_x_341_);
if (v_isSharedCheck_351_ == 0)
{
lean_object* v_unused_352_; 
v_unused_352_ = lean_ctor_get(v_x_341_, 1);
lean_dec(v_unused_352_);
v___x_346_ = v_x_341_;
v_isShared_347_ = v_isSharedCheck_351_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_ac_344_);
lean_inc(v_rewriteDSimp_343_);
lean_inc(v_reduction_342_);
lean_dec(v_x_341_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_351_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v___x_349_; 
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 1, v_x_340_);
v___x_349_ = v___x_346_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v_reduction_342_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v_x_340_);
lean_ctor_set(v_reuseFailAlloc_350_, 2, v_rewriteDSimp_343_);
lean_ctor_set(v_reuseFailAlloc_350_, 3, v_ac_344_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
return v___x_349_;
}
}
}
else
{
lean_object* v_reduction_353_; lean_object* v_rewriteSimp_354_; lean_object* v_rewriteDSimp_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_362_; 
v_reduction_353_ = lean_ctor_get(v_x_341_, 0);
v_rewriteSimp_354_ = lean_ctor_get(v_x_341_, 1);
v_rewriteDSimp_355_ = lean_ctor_get(v_x_341_, 2);
v_isSharedCheck_362_ = !lean_is_exclusive(v_x_341_);
if (v_isSharedCheck_362_ == 0)
{
lean_object* v_unused_363_; 
v_unused_363_ = lean_ctor_get(v_x_341_, 3);
lean_dec(v_unused_363_);
v___x_357_ = v_x_341_;
v_isShared_358_ = v_isSharedCheck_362_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_rewriteDSimp_355_);
lean_inc(v_rewriteSimp_354_);
lean_inc(v_reduction_353_);
lean_dec(v_x_341_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_362_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v___x_360_; 
if (v_isShared_358_ == 0)
{
lean_ctor_set(v___x_357_, 3, v_x_340_);
v___x_360_ = v___x_357_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v_reduction_353_);
lean_ctor_set(v_reuseFailAlloc_361_, 1, v_rewriteSimp_354_);
lean_ctor_set(v_reuseFailAlloc_361_, 2, v_rewriteDSimp_355_);
lean_ctor_set(v_reuseFailAlloc_361_, 3, v_x_340_);
v___x_360_ = v_reuseFailAlloc_361_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
return v___x_360_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_set___boxed(lean_object* v_x_364_, lean_object* v_x_365_, lean_object* v_x_366_){
_start:
{
uint8_t v_x_28__boxed_367_; lean_object* v_res_368_; 
v_x_28__boxed_367_ = lean_unbox(v_x_364_);
v_res_368_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_set(v_x_28__boxed_367_, v_x_365_, v_x_366_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_get(uint8_t v_x_369_, lean_object* v_x_370_){
_start:
{
if (v_x_369_ == 0)
{
lean_object* v_rewriteDSimp_371_; 
v_rewriteDSimp_371_ = lean_ctor_get(v_x_370_, 2);
lean_inc_ref(v_rewriteDSimp_371_);
return v_rewriteDSimp_371_;
}
else
{
lean_object* v_reduction_372_; 
v_reduction_372_ = lean_ctor_get(v_x_370_, 0);
lean_inc_ref(v_reduction_372_);
return v_reduction_372_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_get___boxed(lean_object* v_x_373_, lean_object* v_x_374_){
_start:
{
uint8_t v_x_15__boxed_375_; lean_object* v_res_376_; 
v_x_15__boxed_375_ = lean_unbox(v_x_373_);
v_res_376_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_get(v_x_15__boxed_375_, v_x_374_);
lean_dec_ref(v_x_374_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_set(uint8_t v_x_377_, lean_object* v_x_378_, lean_object* v_x_379_){
_start:
{
if (v_x_377_ == 0)
{
lean_object* v_reduction_380_; lean_object* v_rewriteSimp_381_; lean_object* v_ac_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_389_; 
v_reduction_380_ = lean_ctor_get(v_x_379_, 0);
v_rewriteSimp_381_ = lean_ctor_get(v_x_379_, 1);
v_ac_382_ = lean_ctor_get(v_x_379_, 3);
v_isSharedCheck_389_ = !lean_is_exclusive(v_x_379_);
if (v_isSharedCheck_389_ == 0)
{
lean_object* v_unused_390_; 
v_unused_390_ = lean_ctor_get(v_x_379_, 2);
lean_dec(v_unused_390_);
v___x_384_ = v_x_379_;
v_isShared_385_ = v_isSharedCheck_389_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_ac_382_);
lean_inc(v_rewriteSimp_381_);
lean_inc(v_reduction_380_);
lean_dec(v_x_379_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_389_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
lean_object* v___x_387_; 
if (v_isShared_385_ == 0)
{
lean_ctor_set(v___x_384_, 2, v_x_378_);
v___x_387_ = v___x_384_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v_reduction_380_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_rewriteSimp_381_);
lean_ctor_set(v_reuseFailAlloc_388_, 2, v_x_378_);
lean_ctor_set(v_reuseFailAlloc_388_, 3, v_ac_382_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
else
{
lean_object* v_rewriteSimp_391_; lean_object* v_rewriteDSimp_392_; lean_object* v_ac_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_400_; 
v_rewriteSimp_391_ = lean_ctor_get(v_x_379_, 1);
v_rewriteDSimp_392_ = lean_ctor_get(v_x_379_, 2);
v_ac_393_ = lean_ctor_get(v_x_379_, 3);
v_isSharedCheck_400_ = !lean_is_exclusive(v_x_379_);
if (v_isSharedCheck_400_ == 0)
{
lean_object* v_unused_401_; 
v_unused_401_ = lean_ctor_get(v_x_379_, 0);
lean_dec(v_unused_401_);
v___x_395_ = v_x_379_;
v_isShared_396_ = v_isSharedCheck_400_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_ac_393_);
lean_inc(v_rewriteDSimp_392_);
lean_inc(v_rewriteSimp_391_);
lean_dec(v_x_379_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_400_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v___x_398_; 
if (v_isShared_396_ == 0)
{
lean_ctor_set(v___x_395_, 0, v_x_378_);
v___x_398_ = v___x_395_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v_x_378_);
lean_ctor_set(v_reuseFailAlloc_399_, 1, v_rewriteSimp_391_);
lean_ctor_set(v_reuseFailAlloc_399_, 2, v_rewriteDSimp_392_);
lean_ctor_set(v_reuseFailAlloc_399_, 3, v_ac_393_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_set___boxed(lean_object* v_x_402_, lean_object* v_x_403_, lean_object* v_x_404_){
_start:
{
uint8_t v_x_28__boxed_405_; lean_object* v_res_406_; 
v_x_28__boxed_405_ = lean_unbox(v_x_402_);
v_res_406_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_set(v_x_28__boxed_405_, v_x_403_, v_x_404_);
return v_res_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(lean_object* v_hyp_412_, lean_object* v_result_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_){
_start:
{
if (lean_ptr_tag(v_result_413_) == 0)
{
uint8_t v_tag_420_; 
lean_dec_ref_known(v_result_413_, 0);
v_tag_420_ = 0;
struct lean_results_1 _res = {v_hyp_412_, v_tag_420_};
return _res;
}
else
{
lean_object* v_e_x27_421_; lean_object* v_proof_422_; lean_object* v_name_423_; lean_object* v_type_424_; lean_object* v_value_425_; lean_object* v_source_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_442_; 
v_e_x27_421_ = lean_ctor_get(v_result_413_, 0);
lean_inc_ref(v_e_x27_421_);
v_proof_422_ = lean_ctor_get(v_result_413_, 1);
lean_inc_ref(v_proof_422_);
lean_dec_ref_known(v_result_413_, 2);
v_name_423_ = lean_ctor_get(v_hyp_412_, 0);
v_type_424_ = lean_ctor_get(v_hyp_412_, 1);
v_value_425_ = lean_ctor_get(v_hyp_412_, 2);
v_source_426_ = lean_ctor_get(v_hyp_412_, 3);
v_isSharedCheck_442_ = !lean_is_exclusive(v_hyp_412_);
if (v_isSharedCheck_442_ == 0)
{
v___x_428_ = v_hyp_412_;
v_isShared_429_ = v_isSharedCheck_442_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_source_426_);
lean_inc(v_value_425_);
lean_inc(v_type_424_);
lean_inc(v_name_423_);
lean_dec(v_hyp_412_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_442_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___y_430_; uint8_t v___y_431_; 
lean_inc_ref(v_type_424_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_type_424_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_);
v___y_430_ = _res.v0;
v___y_431_ = _res.v1;
}
if (v___y_431_ == 0)
{
lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_438_; 
v___x_432_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__2));
v___x_433_ = lean_box(0);
v___x_434_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_434_, 0, v___y_430_);
lean_ctor_set(v___x_434_, 1, v___x_433_);
v___x_435_ = l_Lean_mkConst(v___x_432_, v___x_434_);
lean_inc_ref(v_e_x27_421_);
v___x_436_ = l_Lean_mkApp4(v___x_435_, v_type_424_, v_e_x27_421_, v_proof_422_, v_value_425_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 2, v___x_436_);
lean_ctor_set(v___x_428_, 1, v_e_x27_421_);
v___x_438_ = v___x_428_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v_name_423_);
lean_ctor_set(v_reuseFailAlloc_440_, 1, v_e_x27_421_);
lean_ctor_set(v_reuseFailAlloc_440_, 2, v___x_436_);
lean_ctor_set(v_reuseFailAlloc_440_, 3, v_source_426_);
v___x_438_ = v_reuseFailAlloc_440_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
uint8_t v_tag_439_; 
v_tag_439_ = 0;
struct lean_results_1 _res = {v___x_438_, v_tag_439_};
return _res;
}
}
else
{
uint8_t v_tag_441_; 
lean_del_object(v___x_428_);
lean_dec(v_source_426_);
lean_dec_ref(v_value_425_);
lean_dec_ref(v_type_424_);
lean_dec(v_name_423_);
lean_dec_ref(v_proof_422_);
lean_dec_ref(v_e_x27_421_);
v_tag_441_ = 1;
struct lean_results_1 _res = {v___y_430_, v_tag_441_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___boxed(lean_object* v_hyp_443_, lean_object* v_result_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_){
_start:
{
lean_object* v_res_451_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_443_, v_result_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_);
v_res_451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_451_, 0, _res.v0);
}
lean_dec(v_a_449_);
lean_dec_ref(v_a_448_);
lean_dec(v_a_447_);
lean_dec_ref(v_a_446_);
lean_dec(v_a_445_);
return v_res_451_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult(lean_object* v_hyp_452_, lean_object* v_result_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_452_, v_result_453_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___boxed(lean_object* v_hyp_463_, lean_object* v_result_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_){
_start:
{
lean_object* v_res_472_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult(v_hyp_463_, v_result_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, v_a_470_);
v_res_472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_472_, 0, _res.v0);
}
lean_dec(v_a_470_);
lean_dec_ref(v_a_469_);
lean_dec(v_a_468_);
lean_dec_ref(v_a_467_);
lean_dec(v_a_466_);
lean_dec_ref(v_a_465_);
return v_res_472_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(lean_object* v_hyp_473_, lean_object* v_result_474_){
_start:
{
lean_object* v_name_476_; lean_object* v_type_477_; lean_object* v_value_478_; lean_object* v_source_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_488_; 
v_name_476_ = lean_ctor_get(v_hyp_473_, 0);
v_type_477_ = lean_ctor_get(v_hyp_473_, 1);
v_value_478_ = lean_ctor_get(v_hyp_473_, 2);
v_source_479_ = lean_ctor_get(v_hyp_473_, 3);
v_isSharedCheck_488_ = !lean_is_exclusive(v_hyp_473_);
if (v_isSharedCheck_488_ == 0)
{
v___x_481_ = v_hyp_473_;
v_isShared_482_ = v_isSharedCheck_488_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_source_479_);
lean_inc(v_value_478_);
lean_inc(v_type_477_);
lean_inc(v_name_476_);
lean_dec(v_hyp_473_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_488_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_483_; lean_object* v___x_485_; 
v___x_483_ = l_Lean_Meta_Sym_DSimp_Result_getResultExpr(v_type_477_, v_result_474_);
lean_dec_ref(v_type_477_);
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 1, v___x_483_);
v___x_485_ = v___x_481_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v_name_476_);
lean_ctor_set(v_reuseFailAlloc_487_, 1, v___x_483_);
lean_ctor_set(v_reuseFailAlloc_487_, 2, v_value_478_);
lean_ctor_set(v_reuseFailAlloc_487_, 3, v_source_479_);
v___x_485_ = v_reuseFailAlloc_487_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
uint8_t v_tag_486_; 
v_tag_486_ = 0;
struct lean_results_1 _res = {v___x_485_, v_tag_486_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg___boxed(lean_object* v_hyp_489_, lean_object* v_result_490_, lean_object* v_a_491_){
_start:
{
lean_object* v_res_492_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(v_hyp_489_, v_result_490_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
lean_dec_ref(v_result_490_);
return v_res_492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult(lean_object* v_hyp_493_, lean_object* v_result_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(v_hyp_493_, v_result_494_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___boxed(lean_object* v_hyp_504_, lean_object* v_result_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_){
_start:
{
lean_object* v_res_513_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult(v_hyp_504_, v_result_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_);
v_res_513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_513_, 0, _res.v0);
}
lean_dec(v_a_511_);
lean_dec_ref(v_a_510_);
lean_dec(v_a_509_);
lean_dec_ref(v_a_508_);
lean_dec(v_a_507_);
lean_dec_ref(v_a_506_);
lean_dec_ref(v_result_505_);
return v_res_513_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___redArg(lean_object* v_a_514_){
_start:
{
lean_object* v_config_516_; uint8_t v_tag_517_; 
v_config_516_ = lean_ctor_get(v_a_514_, 0);
v_tag_517_ = 0;
lean_inc_ref(v_config_516_);
struct lean_results_1 _res = {v_config_516_, v_tag_517_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___redArg___boxed(lean_object* v_a_518_, lean_object* v_a_519_){
_start:
{
lean_object* v_res_520_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___redArg(v_a_518_);
v_res_520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_520_, 0, _res.v0);
}
lean_dec_ref(v_a_518_);
return v_res_520_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig(lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_){
_start:
{
lean_object* v_config_533_; uint8_t v_tag_534_; 
v_config_533_ = lean_ctor_get(v_a_521_, 0);
v_tag_534_ = 0;
lean_inc_ref(v_config_533_);
struct lean_results_1 _res = {v_config_533_, v_tag_534_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___boxed(lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_){
_start:
{
lean_object* v_res_547_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig(v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, v_a_542_, v_a_543_, v_a_544_, v_a_545_);
v_res_547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_547_, 0, _res.v0);
}
lean_dec(v_a_545_);
lean_dec_ref(v_a_544_);
lean_dec(v_a_543_);
lean_dec_ref(v_a_542_);
lean_dec(v_a_541_);
lean_dec_ref(v_a_540_);
lean_dec(v_a_539_);
lean_dec_ref(v_a_538_);
lean_dec(v_a_537_);
lean_dec(v_a_536_);
lean_dec_ref(v_a_535_);
return v_res_547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___redArg(lean_object* v_a_548_){
_start:
{
lean_object* v_mode_550_; lean_object* v___x_551_; uint8_t v_tag_552_; 
v_mode_550_ = lean_ctor_get(v_a_548_, 1);
v___x_551_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_restrictedTypes(v_mode_550_);
v_tag_552_ = 0;
struct lean_results_1 _res = {v___x_551_, v_tag_552_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___redArg___boxed(lean_object* v_a_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_res_555_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___redArg(v_a_553_);
v_res_555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_555_, 0, _res.v0);
}
lean_dec_ref(v_a_553_);
return v_res_555_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes(lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_){
_start:
{
lean_object* v_mode_568_; lean_object* v___x_569_; uint8_t v_tag_570_; 
v_mode_568_ = lean_ctor_get(v_a_556_, 1);
v___x_569_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_restrictedTypes(v_mode_568_);
v_tag_570_ = 0;
struct lean_results_1 _res = {v___x_569_, v_tag_570_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___boxed(lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_){
_start:
{
lean_object* v_res_583_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes(v_a_571_, v_a_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_);
v_res_583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_583_, 0, _res.v0);
}
lean_dec(v_a_581_);
lean_dec_ref(v_a_580_);
lean_dec(v_a_579_);
lean_dec_ref(v_a_578_);
lean_dec(v_a_577_);
lean_dec_ref(v_a_576_);
lean_dec(v_a_575_);
lean_dec_ref(v_a_574_);
lean_dec(v_a_573_);
lean_dec(v_a_572_);
lean_dec_ref(v_a_571_);
return v_res_583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___redArg(lean_object* v_a_584_){
_start:
{
lean_object* v_mode_586_; uint8_t v___x_587_; uint8_t v_tag_588_; lean_object* v___x_589_; 
v_mode_586_ = lean_ctor_get(v_a_584_, 1);
v___x_587_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(v_mode_586_);
v_tag_588_ = 0;
v___x_589_ = lean_box(v___x_587_);
struct lean_results_1 _res = {v___x_589_, v_tag_588_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___redArg___boxed(lean_object* v_a_590_, lean_object* v_a_591_){
_start:
{
lean_object* v_res_592_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___redArg(v_a_590_);
v_res_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_592_, 0, _res.v0);
}
lean_dec_ref(v_a_590_);
return v_res_592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode(lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_){
_start:
{
lean_object* v_mode_605_; uint8_t v___x_606_; uint8_t v_tag_607_; lean_object* v___x_608_; 
v_mode_605_ = lean_ctor_get(v_a_593_, 1);
v___x_606_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(v_mode_605_);
v_tag_607_ = 0;
v___x_608_ = lean_box(v___x_606_);
struct lean_results_1 _res = {v___x_608_, v_tag_607_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___boxed(lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_){
_start:
{
lean_object* v_res_621_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode(v_a_609_, v_a_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_, v_a_615_, v_a_616_, v_a_617_, v_a_618_, v_a_619_);
v_res_621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_621_, 0, _res.v0);
}
lean_dec(v_a_619_);
lean_dec_ref(v_a_618_);
lean_dec(v_a_617_);
lean_dec_ref(v_a_616_);
lean_dec(v_a_615_);
lean_dec_ref(v_a_614_);
lean_dec(v_a_613_);
lean_dec_ref(v_a_612_);
lean_dec(v_a_611_);
lean_dec(v_a_610_);
lean_dec_ref(v_a_609_);
return v_res_621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___redArg(lean_object* v_a_622_){
_start:
{
lean_object* v___x_624_; lean_object* v_target_625_; uint8_t v_tag_626_; 
v___x_624_ = lean_st_ref_get(v_a_622_);
v_target_625_ = lean_ctor_get(v___x_624_, 2);
lean_inc_ref(v_target_625_);
lean_dec(v___x_624_);
v_tag_626_ = 0;
struct lean_results_1 _res = {v_target_625_, v_tag_626_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___redArg___boxed(lean_object* v_a_627_, lean_object* v_a_628_){
_start:
{
lean_object* v_res_629_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___redArg(v_a_627_);
v_res_629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_629_, 0, _res.v0);
}
lean_dec(v_a_627_);
return v_res_629_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget(lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_){
_start:
{
lean_object* v___x_642_; lean_object* v_target_643_; uint8_t v_tag_644_; 
v___x_642_ = lean_st_ref_get(v_a_631_);
v_target_643_ = lean_ctor_get(v___x_642_, 2);
lean_inc_ref(v_target_643_);
lean_dec(v___x_642_);
v_tag_644_ = 0;
struct lean_results_1 _res = {v_target_643_, v_tag_644_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___boxed(lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_){
_start:
{
lean_object* v_res_657_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget(v_a_645_, v_a_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_);
v_res_657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_657_, 0, _res.v0);
}
lean_dec(v_a_655_);
lean_dec_ref(v_a_654_);
lean_dec(v_a_653_);
lean_dec_ref(v_a_652_);
lean_dec(v_a_651_);
lean_dec_ref(v_a_650_);
lean_dec(v_a_649_);
lean_dec_ref(v_a_648_);
lean_dec(v_a_647_);
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
return v_res_657_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___redArg(lean_object* v_a_658_){
_start:
{
lean_object* v___x_660_; lean_object* v_target_661_; lean_object* v___x_662_; uint8_t v_tag_663_; 
v___x_660_ = lean_st_ref_get(v_a_658_);
v_target_661_ = lean_ctor_get(v___x_660_, 2);
lean_inc_ref(v_target_661_);
lean_dec(v___x_660_);
v___x_662_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_target_661_);
lean_dec_ref(v_target_661_);
v_tag_663_ = 0;
struct lean_results_1 _res = {v___x_662_, v_tag_663_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___redArg___boxed(lean_object* v_a_664_, lean_object* v_a_665_){
_start:
{
lean_object* v_res_666_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___redArg(v_a_664_);
v_res_666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_666_, 0, _res.v0);
}
lean_dec(v_a_664_);
return v_res_666_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId(lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_){
_start:
{
lean_object* v___x_679_; lean_object* v_target_680_; lean_object* v___x_681_; uint8_t v_tag_682_; 
v___x_679_ = lean_st_ref_get(v_a_668_);
v_target_680_ = lean_ctor_get(v___x_679_, 2);
lean_inc_ref(v_target_680_);
lean_dec(v___x_679_);
v___x_681_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_target_680_);
lean_dec_ref(v_target_680_);
v_tag_682_ = 0;
struct lean_results_1 _res = {v___x_681_, v_tag_682_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___boxed(lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_){
_start:
{
lean_object* v_res_695_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId(v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
lean_dec(v_a_691_);
lean_dec_ref(v_a_690_);
lean_dec(v_a_689_);
lean_dec_ref(v_a_688_);
lean_dec(v_a_687_);
lean_dec_ref(v_a_686_);
lean_dec(v_a_685_);
lean_dec(v_a_684_);
lean_dec_ref(v_a_683_);
return v_res_695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___redArg(lean_object* v_target_696_, lean_object* v_a_697_){
_start:
{
lean_object* v___x_699_; lean_object* v_caches_700_; lean_object* v_typeAnalysis_701_; lean_object* v_hypotheses_702_; uint8_t v_didChange_703_; lean_object* v_eprBvProblem_704_; lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_714_; 
v___x_699_ = lean_st_ref_take(v_a_697_);
v_caches_700_ = lean_ctor_get(v___x_699_, 0);
v_typeAnalysis_701_ = lean_ctor_get(v___x_699_, 1);
v_hypotheses_702_ = lean_ctor_get(v___x_699_, 3);
v_didChange_703_ = lean_ctor_get_uint8(v___x_699_, sizeof(void*)*5);
v_eprBvProblem_704_ = lean_ctor_get(v___x_699_, 4);
v_isSharedCheck_714_ = !lean_is_exclusive(v___x_699_);
if (v_isSharedCheck_714_ == 0)
{
lean_object* v_unused_715_; 
v_unused_715_ = lean_ctor_get(v___x_699_, 2);
lean_dec(v_unused_715_);
v___x_706_ = v___x_699_;
v_isShared_707_ = v_isSharedCheck_714_;
goto v_resetjp_705_;
}
else
{
lean_inc(v_eprBvProblem_704_);
lean_inc(v_hypotheses_702_);
lean_inc(v_typeAnalysis_701_);
lean_inc(v_caches_700_);
lean_dec(v___x_699_);
v___x_706_ = lean_box(0);
v_isShared_707_ = v_isSharedCheck_714_;
goto v_resetjp_705_;
}
v_resetjp_705_:
{
lean_object* v___x_708_; lean_object* v___x_710_; 
v___x_708_ = lean_box(0);
if (v_isShared_707_ == 0)
{
lean_ctor_set(v___x_706_, 2, v_target_696_);
v___x_710_ = v___x_706_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v_caches_700_);
lean_ctor_set(v_reuseFailAlloc_713_, 1, v_typeAnalysis_701_);
lean_ctor_set(v_reuseFailAlloc_713_, 2, v_target_696_);
lean_ctor_set(v_reuseFailAlloc_713_, 3, v_hypotheses_702_);
lean_ctor_set(v_reuseFailAlloc_713_, 4, v_eprBvProblem_704_);
lean_ctor_set_uint8(v_reuseFailAlloc_713_, sizeof(void*)*5, v_didChange_703_);
v___x_710_ = v_reuseFailAlloc_713_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
lean_object* v___x_711_; uint8_t v_tag_712_; 
v___x_711_ = lean_st_ref_put(v_a_697_, v___x_710_);
v_tag_712_ = 0;
struct lean_results_1 _res = {v___x_708_, v_tag_712_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___redArg___boxed(lean_object* v_target_716_, lean_object* v_a_717_, lean_object* v_a_718_){
_start:
{
lean_object* v_res_719_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___redArg(v_target_716_, v_a_717_);
v_res_719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_719_, 0, _res.v0);
}
lean_dec(v_a_717_);
return v_res_719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget(lean_object* v_target_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_){
_start:
{
lean_object* v___x_733_; lean_object* v_caches_734_; lean_object* v_typeAnalysis_735_; lean_object* v_hypotheses_736_; uint8_t v_didChange_737_; lean_object* v_eprBvProblem_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_748_; 
v___x_733_ = lean_st_ref_take(v_a_722_);
v_caches_734_ = lean_ctor_get(v___x_733_, 0);
v_typeAnalysis_735_ = lean_ctor_get(v___x_733_, 1);
v_hypotheses_736_ = lean_ctor_get(v___x_733_, 3);
v_didChange_737_ = lean_ctor_get_uint8(v___x_733_, sizeof(void*)*5);
v_eprBvProblem_738_ = lean_ctor_get(v___x_733_, 4);
v_isSharedCheck_748_ = !lean_is_exclusive(v___x_733_);
if (v_isSharedCheck_748_ == 0)
{
lean_object* v_unused_749_; 
v_unused_749_ = lean_ctor_get(v___x_733_, 2);
lean_dec(v_unused_749_);
v___x_740_ = v___x_733_;
v_isShared_741_ = v_isSharedCheck_748_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_eprBvProblem_738_);
lean_inc(v_hypotheses_736_);
lean_inc(v_typeAnalysis_735_);
lean_inc(v_caches_734_);
lean_dec(v___x_733_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_748_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
lean_object* v___x_742_; lean_object* v___x_744_; 
v___x_742_ = lean_box(0);
if (v_isShared_741_ == 0)
{
lean_ctor_set(v___x_740_, 2, v_target_720_);
v___x_744_ = v___x_740_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v_caches_734_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_typeAnalysis_735_);
lean_ctor_set(v_reuseFailAlloc_747_, 2, v_target_720_);
lean_ctor_set(v_reuseFailAlloc_747_, 3, v_hypotheses_736_);
lean_ctor_set(v_reuseFailAlloc_747_, 4, v_eprBvProblem_738_);
lean_ctor_set_uint8(v_reuseFailAlloc_747_, sizeof(void*)*5, v_didChange_737_);
v___x_744_ = v_reuseFailAlloc_747_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
lean_object* v___x_745_; uint8_t v_tag_746_; 
v___x_745_ = lean_st_ref_put(v_a_722_, v___x_744_);
v_tag_746_ = 0;
struct lean_results_1 _res = {v___x_742_, v_tag_746_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___boxed(lean_object* v_target_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_){
_start:
{
lean_object* v_res_763_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget(v_target_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_);
v_res_763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_763_, 0, _res.v0);
}
lean_dec(v_a_761_);
lean_dec_ref(v_a_760_);
lean_dec(v_a_759_);
lean_dec_ref(v_a_758_);
lean_dec(v_a_757_);
lean_dec_ref(v_a_756_);
lean_dec(v_a_755_);
lean_dec_ref(v_a_754_);
lean_dec(v_a_753_);
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
return v_res_763_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0(void){
_start:
{
lean_object* v___x_764_; 
v___x_764_ = l_instMonadControlReaderT___redArg();
return v___x_764_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1(void){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = l_instMonadControlStateRefT_x27___redArg();
return v___x_765_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__2(void){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_instMonadEIO___redArg();
return v___x_766_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3(void){
_start:
{
lean_object* v___x_767_; lean_object* v___x_768_; 
v___x_767_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__2);
v___x_768_ = l_StateRefT_x27_instMonad___redArg(v___x_767_);
return v___x_768_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg(lean_object* v_x_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_){
_start:
{
lean_object* v___x_785_; lean_object* v_target_786_; 
v___x_785_ = lean_st_ref_get(v_a_774_);
v_target_786_ = lean_ctor_get(v___x_785_, 2);
lean_inc_ref(v_target_786_);
lean_dec(v___x_785_);
if (lean_ptr_tag(v_target_786_) == 2)
{
lean_object* v_goal_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_910_; 
v_goal_787_ = lean_ctor_get(v_target_786_, 0);
v_isSharedCheck_910_ = !lean_is_exclusive(v_target_786_);
if (v_isSharedCheck_910_ == 0)
{
v___x_789_ = v_target_786_;
v_isShared_790_ = v_isSharedCheck_910_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_goal_787_);
lean_dec(v_target_786_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_910_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v_toApplicative_794_; lean_object* v_toFunctor_795_; lean_object* v_toSeq_796_; lean_object* v_toSeqLeft_797_; lean_object* v_toSeqRight_798_; lean_object* v___f_799_; lean_object* v___f_800_; lean_object* v___f_801_; lean_object* v___f_802_; lean_object* v___x_803_; lean_object* v___f_804_; lean_object* v___f_805_; lean_object* v___f_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___f_812_; lean_object* v___f_813_; lean_object* v___x_814_; lean_object* v___f_815_; lean_object* v___f_816_; lean_object* v___x_817_; lean_object* v___f_818_; lean_object* v___f_819_; lean_object* v___x_820_; lean_object* v___f_821_; lean_object* v___f_822_; lean_object* v___x_823_; lean_object* v___f_824_; lean_object* v___f_825_; lean_object* v___x_826_; lean_object* v_toApplicative_827_; lean_object* v_toFunctor_828_; lean_object* v_toSeq_829_; lean_object* v_toSeqLeft_830_; lean_object* v_toSeqRight_831_; lean_object* v___f_832_; lean_object* v___f_833_; lean_object* v___x_834_; lean_object* v___f_835_; lean_object* v___f_836_; lean_object* v___f_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v_toApplicative_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_908_; 
v___x_791_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0);
v___x_792_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1);
v___x_793_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_794_ = lean_ctor_get(v___x_793_, 0);
v_toFunctor_795_ = lean_ctor_get(v_toApplicative_794_, 0);
v_toSeq_796_ = lean_ctor_get(v_toApplicative_794_, 2);
v_toSeqLeft_797_ = lean_ctor_get(v_toApplicative_794_, 3);
v_toSeqRight_798_ = lean_ctor_get(v_toApplicative_794_, 4);
v___f_799_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_800_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_795_, 2);
v___f_801_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_801_, 0, v_toFunctor_795_);
v___f_802_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_802_, 0, v_toFunctor_795_);
v___x_803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_803_, 0, v___f_801_);
lean_ctor_set(v___x_803_, 1, v___f_802_);
lean_inc(v_toSeqRight_798_);
v___f_804_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_804_, 0, v_toSeqRight_798_);
lean_inc(v_toSeqLeft_797_);
v___f_805_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_805_, 0, v_toSeqLeft_797_);
lean_inc(v_toSeq_796_);
v___f_806_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_806_, 0, v_toSeq_796_);
v___x_807_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_807_, 0, v___x_803_);
lean_ctor_set(v___x_807_, 1, v___f_799_);
lean_ctor_set(v___x_807_, 2, v___f_806_);
lean_ctor_set(v___x_807_, 3, v___f_805_);
lean_ctor_set(v___x_807_, 4, v___f_804_);
v___x_808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_808_, 0, v___x_807_);
lean_ctor_set(v___x_808_, 1, v___f_800_);
v___x_809_ = l_StateRefT_x27_instMonad___redArg(v___x_808_);
v___x_810_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_810_, 0, lean_box(0));
lean_closure_set(v___x_810_, 1, lean_box(0));
lean_closure_set(v___x_810_, 2, v___x_809_);
v___x_811_ = l_instMonadControlTOfPure___redArg(v___x_810_);
lean_inc_ref(v___x_811_);
v___f_812_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_812_, 0, v___x_792_);
lean_closure_set(v___f_812_, 1, v___x_811_);
v___f_813_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_813_, 0, v___x_792_);
lean_closure_set(v___f_813_, 1, v___x_811_);
v___x_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_814_, 0, v___f_812_);
lean_ctor_set(v___x_814_, 1, v___f_813_);
lean_inc_ref(v___x_814_);
v___f_815_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_815_, 0, v___x_791_);
lean_closure_set(v___f_815_, 1, v___x_814_);
v___f_816_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_816_, 0, v___x_791_);
lean_closure_set(v___f_816_, 1, v___x_814_);
v___x_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_817_, 0, v___f_815_);
lean_ctor_set(v___x_817_, 1, v___f_816_);
lean_inc_ref(v___x_817_);
v___f_818_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_818_, 0, v___x_792_);
lean_closure_set(v___f_818_, 1, v___x_817_);
v___f_819_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_819_, 0, v___x_792_);
lean_closure_set(v___f_819_, 1, v___x_817_);
v___x_820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_820_, 0, v___f_818_);
lean_ctor_set(v___x_820_, 1, v___f_819_);
lean_inc_ref(v___x_820_);
v___f_821_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_821_, 0, v___x_791_);
lean_closure_set(v___f_821_, 1, v___x_820_);
v___f_822_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_822_, 0, v___x_791_);
lean_closure_set(v___f_822_, 1, v___x_820_);
v___x_823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_823_, 0, v___f_821_);
lean_ctor_set(v___x_823_, 1, v___f_822_);
lean_inc_ref(v___x_823_);
v___f_824_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_824_, 0, v___x_791_);
lean_closure_set(v___f_824_, 1, v___x_823_);
v___f_825_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_825_, 0, v___x_791_);
lean_closure_set(v___f_825_, 1, v___x_823_);
v___x_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_826_, 0, v___f_824_);
lean_ctor_set(v___x_826_, 1, v___f_825_);
v_toApplicative_827_ = lean_ctor_get(v___x_793_, 0);
v_toFunctor_828_ = lean_ctor_get(v_toApplicative_827_, 0);
v_toSeq_829_ = lean_ctor_get(v_toApplicative_827_, 2);
v_toSeqLeft_830_ = lean_ctor_get(v_toApplicative_827_, 3);
v_toSeqRight_831_ = lean_ctor_get(v_toApplicative_827_, 4);
lean_inc_ref_n(v_toFunctor_828_, 2);
v___f_832_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_832_, 0, v_toFunctor_828_);
v___f_833_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_833_, 0, v_toFunctor_828_);
v___x_834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_834_, 0, v___f_832_);
lean_ctor_set(v___x_834_, 1, v___f_833_);
lean_inc(v_toSeqRight_831_);
v___f_835_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_835_, 0, v_toSeqRight_831_);
lean_inc(v_toSeqLeft_830_);
v___f_836_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_836_, 0, v_toSeqLeft_830_);
lean_inc(v_toSeq_829_);
v___f_837_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_837_, 0, v_toSeq_829_);
v___x_838_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_838_, 0, v___x_834_);
lean_ctor_set(v___x_838_, 1, v___f_799_);
lean_ctor_set(v___x_838_, 2, v___f_837_);
lean_ctor_set(v___x_838_, 3, v___f_836_);
lean_ctor_set(v___x_838_, 4, v___f_835_);
v___x_839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_838_);
lean_ctor_set(v___x_839_, 1, v___f_800_);
v___x_840_ = l_StateRefT_x27_instMonad___redArg(v___x_839_);
v_toApplicative_841_ = lean_ctor_get(v___x_840_, 0);
v_isSharedCheck_908_ = !lean_is_exclusive(v___x_840_);
if (v_isSharedCheck_908_ == 0)
{
lean_object* v_unused_909_; 
v_unused_909_ = lean_ctor_get(v___x_840_, 1);
lean_dec(v_unused_909_);
v___x_843_ = v___x_840_;
v_isShared_844_ = v_isSharedCheck_908_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_toApplicative_841_);
lean_dec(v___x_840_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_908_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v_toFunctor_845_; lean_object* v_toSeq_846_; lean_object* v_toSeqLeft_847_; lean_object* v_toSeqRight_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_906_; 
v_toFunctor_845_ = lean_ctor_get(v_toApplicative_841_, 0);
v_toSeq_846_ = lean_ctor_get(v_toApplicative_841_, 2);
v_toSeqLeft_847_ = lean_ctor_get(v_toApplicative_841_, 3);
v_toSeqRight_848_ = lean_ctor_get(v_toApplicative_841_, 4);
v_isSharedCheck_906_ = !lean_is_exclusive(v_toApplicative_841_);
if (v_isSharedCheck_906_ == 0)
{
lean_object* v_unused_907_; 
v_unused_907_ = lean_ctor_get(v_toApplicative_841_, 1);
lean_dec(v_unused_907_);
v___x_850_ = v_toApplicative_841_;
v_isShared_851_ = v_isSharedCheck_906_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_toSeqRight_848_);
lean_inc(v_toSeqLeft_847_);
lean_inc(v_toSeq_846_);
lean_inc(v_toFunctor_845_);
lean_dec(v_toApplicative_841_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_906_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___f_852_; lean_object* v___f_853_; lean_object* v___f_854_; lean_object* v___f_855_; lean_object* v___x_856_; lean_object* v___f_857_; lean_object* v___f_858_; lean_object* v___f_859_; lean_object* v___x_861_; 
v___f_852_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_853_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_845_);
v___f_854_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_854_, 0, v_toFunctor_845_);
v___f_855_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_855_, 0, v_toFunctor_845_);
v___x_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_856_, 0, v___f_854_);
lean_ctor_set(v___x_856_, 1, v___f_855_);
v___f_857_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_857_, 0, v_toSeqRight_848_);
v___f_858_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_858_, 0, v_toSeqLeft_847_);
v___f_859_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_859_, 0, v_toSeq_846_);
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 4, v___f_857_);
lean_ctor_set(v___x_850_, 3, v___f_858_);
lean_ctor_set(v___x_850_, 2, v___f_859_);
lean_ctor_set(v___x_850_, 1, v___f_852_);
lean_ctor_set(v___x_850_, 0, v___x_856_);
v___x_861_ = v___x_850_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v___x_856_);
lean_ctor_set(v_reuseFailAlloc_905_, 1, v___f_852_);
lean_ctor_set(v_reuseFailAlloc_905_, 2, v___f_859_);
lean_ctor_set(v_reuseFailAlloc_905_, 3, v___f_858_);
lean_ctor_set(v_reuseFailAlloc_905_, 4, v___f_857_);
v___x_861_ = v_reuseFailAlloc_905_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
lean_object* v___x_863_; 
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 1, v___f_853_);
lean_ctor_set(v___x_843_, 0, v___x_861_);
v___x_863_ = v___x_843_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v___x_861_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v___f_853_);
v___x_863_ = v_reuseFailAlloc_904_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v_mvarId_869_; lean_object* v___x_870_; lean_object* v___x_4556__overap_871_; lean_object* v___x_872_; 
v___x_864_ = l_StateRefT_x27_instMonad___redArg(v___x_863_);
v___x_865_ = l_ReaderT_instMonad___redArg(v___x_864_);
v___x_866_ = l_StateRefT_x27_instMonad___redArg(v___x_865_);
v___x_867_ = l_ReaderT_instMonad___redArg(v___x_866_);
v___x_868_ = l_ReaderT_instMonad___redArg(v___x_867_);
v_mvarId_869_ = lean_ctor_get(v_goal_787_, 1);
lean_inc(v_mvarId_869_);
v___x_870_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_GoalM_runCore___boxed), 13, 3);
lean_closure_set(v___x_870_, 0, lean_box(0));
lean_closure_set(v___x_870_, 1, v_goal_787_);
lean_closure_set(v___x_870_, 2, v_x_773_);
v___x_4556__overap_871_ = l_Lean_MVarId_withContext___redArg(v___x_826_, v___x_868_, v_mvarId_869_, v___x_870_);
lean_inc(v_a_783_);
lean_inc_ref(v_a_782_);
lean_inc(v_a_781_);
lean_inc_ref(v_a_780_);
lean_inc(v_a_779_);
lean_inc_ref(v_a_778_);
lean_inc(v_a_777_);
lean_inc_ref(v_a_776_);
lean_inc(v_a_775_);
v___x_872_ = lean_apply_10(v___x_4556__overap_871_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_, v_a_780_, v_a_781_, v_a_782_, v_a_783_, lean_box(0));
if (lean_obj_tag(v___x_872_) == 0)
{
lean_object* v_a_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_901_; 
v_a_873_ = lean_ctor_get(v___x_872_, 0);
v_isSharedCheck_901_ = !lean_is_exclusive(v___x_872_);
if (v_isSharedCheck_901_ == 0)
{
v___x_875_ = v___x_872_;
v_isShared_876_ = v_isSharedCheck_901_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_a_873_);
lean_dec(v___x_872_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_901_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
lean_object* v_fst_877_; lean_object* v_snd_878_; lean_object* v___x_880_; 
v_fst_877_ = lean_ctor_get(v_a_873_, 0);
lean_inc(v_fst_877_);
v_snd_878_ = lean_ctor_get(v_a_873_, 1);
lean_inc(v_snd_878_);
lean_dec(v_a_873_);
if (v_isShared_790_ == 0)
{
lean_ctor_set(v___x_789_, 0, v_snd_878_);
v___x_880_ = v___x_789_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v_snd_878_);
v___x_880_ = v_reuseFailAlloc_900_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
lean_object* v___x_881_; lean_object* v_caches_882_; lean_object* v_typeAnalysis_883_; lean_object* v_hypotheses_884_; uint8_t v_didChange_885_; lean_object* v_eprBvProblem_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_898_; 
v___x_881_ = lean_st_ref_take(v_a_774_);
v_caches_882_ = lean_ctor_get(v___x_881_, 0);
v_typeAnalysis_883_ = lean_ctor_get(v___x_881_, 1);
v_hypotheses_884_ = lean_ctor_get(v___x_881_, 3);
v_didChange_885_ = lean_ctor_get_uint8(v___x_881_, sizeof(void*)*5);
v_eprBvProblem_886_ = lean_ctor_get(v___x_881_, 4);
v_isSharedCheck_898_ = !lean_is_exclusive(v___x_881_);
if (v_isSharedCheck_898_ == 0)
{
lean_object* v_unused_899_; 
v_unused_899_ = lean_ctor_get(v___x_881_, 2);
lean_dec(v_unused_899_);
v___x_888_ = v___x_881_;
v_isShared_889_ = v_isSharedCheck_898_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_eprBvProblem_886_);
lean_inc(v_hypotheses_884_);
lean_inc(v_typeAnalysis_883_);
lean_inc(v_caches_882_);
lean_dec(v___x_881_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_898_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
lean_object* v___x_891_; 
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 2, v___x_880_);
v___x_891_ = v___x_888_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v_caches_882_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v_typeAnalysis_883_);
lean_ctor_set(v_reuseFailAlloc_897_, 2, v___x_880_);
lean_ctor_set(v_reuseFailAlloc_897_, 3, v_hypotheses_884_);
lean_ctor_set(v_reuseFailAlloc_897_, 4, v_eprBvProblem_886_);
lean_ctor_set_uint8(v_reuseFailAlloc_897_, sizeof(void*)*5, v_didChange_885_);
v___x_891_ = v_reuseFailAlloc_897_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
lean_object* v___x_892_; lean_object* v___x_894_; 
v___x_892_ = lean_st_ref_put(v_a_774_, v___x_891_);
if (v_isShared_876_ == 0)
{
lean_ctor_set_tag(v___x_875_, 1);
lean_ctor_set(v___x_875_, 0, v_fst_877_);
v___x_894_ = v___x_875_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v_fst_877_);
v___x_894_ = v_reuseFailAlloc_896_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
uint8_t v_tag_895_; 
v_tag_895_ = 0;
struct lean_results_1 _res = {v___x_894_, v_tag_895_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_902_; uint8_t v_tag_903_; 
lean_del_object(v___x_789_);
v_a_902_ = lean_ctor_get(v___x_872_, 0);
lean_inc(v_a_902_);
lean_dec_ref_known(v___x_872_, 1);
v_tag_903_ = 1;
struct lean_results_1 _res = {v_a_902_, v_tag_903_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v___x_911_; uint8_t v_tag_912_; 
lean_dec_ref(v_target_786_);
lean_dec_ref(v_x_773_);
v___x_911_ = lean_box(0);
v_tag_912_ = 0;
struct lean_results_1 _res = {v___x_911_, v_tag_912_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___boxed(lean_object* v_x_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_){
_start:
{
lean_object* v_res_925_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg(v_x_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v_res_925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_925_, 0, _res.v0);
}
lean_dec(v_a_923_);
lean_dec_ref(v_a_922_);
lean_dec(v_a_921_);
lean_dec_ref(v_a_920_);
lean_dec(v_a_919_);
lean_dec_ref(v_a_918_);
lean_dec(v_a_917_);
lean_dec_ref(v_a_916_);
lean_dec(v_a_915_);
lean_dec(v_a_914_);
return v_res_925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal(lean_object* v_00_u03b1_926_, lean_object* v_x_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_){
_start:
{
lean_object* v___x_940_; lean_object* v_target_941_; 
v___x_940_ = lean_st_ref_get(v_a_929_);
v_target_941_ = lean_ctor_get(v___x_940_, 2);
lean_inc_ref(v_target_941_);
lean_dec(v___x_940_);
if (lean_ptr_tag(v_target_941_) == 2)
{
lean_object* v_goal_942_; lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_1065_; 
v_goal_942_ = lean_ctor_get(v_target_941_, 0);
v_isSharedCheck_1065_ = !lean_is_exclusive(v_target_941_);
if (v_isSharedCheck_1065_ == 0)
{
v___x_944_ = v_target_941_;
v_isShared_945_ = v_isSharedCheck_1065_;
goto v_resetjp_943_;
}
else
{
lean_inc(v_goal_942_);
lean_dec(v_target_941_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_1065_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v_toApplicative_949_; lean_object* v_toFunctor_950_; lean_object* v_toSeq_951_; lean_object* v_toSeqLeft_952_; lean_object* v_toSeqRight_953_; lean_object* v___f_954_; lean_object* v___f_955_; lean_object* v___f_956_; lean_object* v___f_957_; lean_object* v___x_958_; lean_object* v___f_959_; lean_object* v___f_960_; lean_object* v___f_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___f_967_; lean_object* v___f_968_; lean_object* v___x_969_; lean_object* v___f_970_; lean_object* v___f_971_; lean_object* v___x_972_; lean_object* v___f_973_; lean_object* v___f_974_; lean_object* v___x_975_; lean_object* v___f_976_; lean_object* v___f_977_; lean_object* v___x_978_; lean_object* v___f_979_; lean_object* v___f_980_; lean_object* v___x_981_; lean_object* v_toApplicative_982_; lean_object* v_toFunctor_983_; lean_object* v_toSeq_984_; lean_object* v_toSeqLeft_985_; lean_object* v_toSeqRight_986_; lean_object* v___f_987_; lean_object* v___f_988_; lean_object* v___x_989_; lean_object* v___f_990_; lean_object* v___f_991_; lean_object* v___f_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v_toApplicative_996_; lean_object* v___x_998_; uint8_t v_isShared_999_; uint8_t v_isSharedCheck_1063_; 
v___x_946_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0);
v___x_947_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1);
v___x_948_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_949_ = lean_ctor_get(v___x_948_, 0);
v_toFunctor_950_ = lean_ctor_get(v_toApplicative_949_, 0);
v_toSeq_951_ = lean_ctor_get(v_toApplicative_949_, 2);
v_toSeqLeft_952_ = lean_ctor_get(v_toApplicative_949_, 3);
v_toSeqRight_953_ = lean_ctor_get(v_toApplicative_949_, 4);
v___f_954_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_955_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_950_, 2);
v___f_956_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_956_, 0, v_toFunctor_950_);
v___f_957_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_957_, 0, v_toFunctor_950_);
v___x_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_958_, 0, v___f_956_);
lean_ctor_set(v___x_958_, 1, v___f_957_);
lean_inc(v_toSeqRight_953_);
v___f_959_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_959_, 0, v_toSeqRight_953_);
lean_inc(v_toSeqLeft_952_);
v___f_960_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_960_, 0, v_toSeqLeft_952_);
lean_inc(v_toSeq_951_);
v___f_961_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_961_, 0, v_toSeq_951_);
v___x_962_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_962_, 0, v___x_958_);
lean_ctor_set(v___x_962_, 1, v___f_954_);
lean_ctor_set(v___x_962_, 2, v___f_961_);
lean_ctor_set(v___x_962_, 3, v___f_960_);
lean_ctor_set(v___x_962_, 4, v___f_959_);
v___x_963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_963_, 0, v___x_962_);
lean_ctor_set(v___x_963_, 1, v___f_955_);
v___x_964_ = l_StateRefT_x27_instMonad___redArg(v___x_963_);
v___x_965_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_965_, 0, lean_box(0));
lean_closure_set(v___x_965_, 1, lean_box(0));
lean_closure_set(v___x_965_, 2, v___x_964_);
v___x_966_ = l_instMonadControlTOfPure___redArg(v___x_965_);
lean_inc_ref(v___x_966_);
v___f_967_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_967_, 0, v___x_947_);
lean_closure_set(v___f_967_, 1, v___x_966_);
v___f_968_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_968_, 0, v___x_947_);
lean_closure_set(v___f_968_, 1, v___x_966_);
v___x_969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_969_, 0, v___f_967_);
lean_ctor_set(v___x_969_, 1, v___f_968_);
lean_inc_ref(v___x_969_);
v___f_970_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_970_, 0, v___x_946_);
lean_closure_set(v___f_970_, 1, v___x_969_);
v___f_971_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_971_, 0, v___x_946_);
lean_closure_set(v___f_971_, 1, v___x_969_);
v___x_972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_972_, 0, v___f_970_);
lean_ctor_set(v___x_972_, 1, v___f_971_);
lean_inc_ref(v___x_972_);
v___f_973_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_973_, 0, v___x_947_);
lean_closure_set(v___f_973_, 1, v___x_972_);
v___f_974_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_974_, 0, v___x_947_);
lean_closure_set(v___f_974_, 1, v___x_972_);
v___x_975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_975_, 0, v___f_973_);
lean_ctor_set(v___x_975_, 1, v___f_974_);
lean_inc_ref(v___x_975_);
v___f_976_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_976_, 0, v___x_946_);
lean_closure_set(v___f_976_, 1, v___x_975_);
v___f_977_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_977_, 0, v___x_946_);
lean_closure_set(v___f_977_, 1, v___x_975_);
v___x_978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_978_, 0, v___f_976_);
lean_ctor_set(v___x_978_, 1, v___f_977_);
lean_inc_ref(v___x_978_);
v___f_979_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_979_, 0, v___x_946_);
lean_closure_set(v___f_979_, 1, v___x_978_);
v___f_980_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_980_, 0, v___x_946_);
lean_closure_set(v___f_980_, 1, v___x_978_);
v___x_981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_981_, 0, v___f_979_);
lean_ctor_set(v___x_981_, 1, v___f_980_);
v_toApplicative_982_ = lean_ctor_get(v___x_948_, 0);
v_toFunctor_983_ = lean_ctor_get(v_toApplicative_982_, 0);
v_toSeq_984_ = lean_ctor_get(v_toApplicative_982_, 2);
v_toSeqLeft_985_ = lean_ctor_get(v_toApplicative_982_, 3);
v_toSeqRight_986_ = lean_ctor_get(v_toApplicative_982_, 4);
lean_inc_ref_n(v_toFunctor_983_, 2);
v___f_987_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_987_, 0, v_toFunctor_983_);
v___f_988_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_988_, 0, v_toFunctor_983_);
v___x_989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_989_, 0, v___f_987_);
lean_ctor_set(v___x_989_, 1, v___f_988_);
lean_inc(v_toSeqRight_986_);
v___f_990_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_990_, 0, v_toSeqRight_986_);
lean_inc(v_toSeqLeft_985_);
v___f_991_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_991_, 0, v_toSeqLeft_985_);
lean_inc(v_toSeq_984_);
v___f_992_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_992_, 0, v_toSeq_984_);
v___x_993_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_993_, 0, v___x_989_);
lean_ctor_set(v___x_993_, 1, v___f_954_);
lean_ctor_set(v___x_993_, 2, v___f_992_);
lean_ctor_set(v___x_993_, 3, v___f_991_);
lean_ctor_set(v___x_993_, 4, v___f_990_);
v___x_994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_994_, 0, v___x_993_);
lean_ctor_set(v___x_994_, 1, v___f_955_);
v___x_995_ = l_StateRefT_x27_instMonad___redArg(v___x_994_);
v_toApplicative_996_ = lean_ctor_get(v___x_995_, 0);
v_isSharedCheck_1063_ = !lean_is_exclusive(v___x_995_);
if (v_isSharedCheck_1063_ == 0)
{
lean_object* v_unused_1064_; 
v_unused_1064_ = lean_ctor_get(v___x_995_, 1);
lean_dec(v_unused_1064_);
v___x_998_ = v___x_995_;
v_isShared_999_ = v_isSharedCheck_1063_;
goto v_resetjp_997_;
}
else
{
lean_inc(v_toApplicative_996_);
lean_dec(v___x_995_);
v___x_998_ = lean_box(0);
v_isShared_999_ = v_isSharedCheck_1063_;
goto v_resetjp_997_;
}
v_resetjp_997_:
{
lean_object* v_toFunctor_1000_; lean_object* v_toSeq_1001_; lean_object* v_toSeqLeft_1002_; lean_object* v_toSeqRight_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1061_; 
v_toFunctor_1000_ = lean_ctor_get(v_toApplicative_996_, 0);
v_toSeq_1001_ = lean_ctor_get(v_toApplicative_996_, 2);
v_toSeqLeft_1002_ = lean_ctor_get(v_toApplicative_996_, 3);
v_toSeqRight_1003_ = lean_ctor_get(v_toApplicative_996_, 4);
v_isSharedCheck_1061_ = !lean_is_exclusive(v_toApplicative_996_);
if (v_isSharedCheck_1061_ == 0)
{
lean_object* v_unused_1062_; 
v_unused_1062_ = lean_ctor_get(v_toApplicative_996_, 1);
lean_dec(v_unused_1062_);
v___x_1005_ = v_toApplicative_996_;
v_isShared_1006_ = v_isSharedCheck_1061_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_toSeqRight_1003_);
lean_inc(v_toSeqLeft_1002_);
lean_inc(v_toSeq_1001_);
lean_inc(v_toFunctor_1000_);
lean_dec(v_toApplicative_996_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1061_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v___f_1007_; lean_object* v___f_1008_; lean_object* v___f_1009_; lean_object* v___f_1010_; lean_object* v___x_1011_; lean_object* v___f_1012_; lean_object* v___f_1013_; lean_object* v___f_1014_; lean_object* v___x_1016_; 
v___f_1007_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_1008_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_1000_);
v___f_1009_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1009_, 0, v_toFunctor_1000_);
v___f_1010_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1010_, 0, v_toFunctor_1000_);
v___x_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___f_1009_);
lean_ctor_set(v___x_1011_, 1, v___f_1010_);
v___f_1012_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1012_, 0, v_toSeqRight_1003_);
v___f_1013_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1013_, 0, v_toSeqLeft_1002_);
v___f_1014_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1014_, 0, v_toSeq_1001_);
if (v_isShared_1006_ == 0)
{
lean_ctor_set(v___x_1005_, 4, v___f_1012_);
lean_ctor_set(v___x_1005_, 3, v___f_1013_);
lean_ctor_set(v___x_1005_, 2, v___f_1014_);
lean_ctor_set(v___x_1005_, 1, v___f_1007_);
lean_ctor_set(v___x_1005_, 0, v___x_1011_);
v___x_1016_ = v___x_1005_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1011_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v___f_1007_);
lean_ctor_set(v_reuseFailAlloc_1060_, 2, v___f_1014_);
lean_ctor_set(v_reuseFailAlloc_1060_, 3, v___f_1013_);
lean_ctor_set(v_reuseFailAlloc_1060_, 4, v___f_1012_);
v___x_1016_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
lean_object* v___x_1018_; 
if (v_isShared_999_ == 0)
{
lean_ctor_set(v___x_998_, 1, v___f_1008_);
lean_ctor_set(v___x_998_, 0, v___x_1016_);
v___x_1018_ = v___x_998_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v___x_1016_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v___f_1008_);
v___x_1018_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v_mvarId_1024_; lean_object* v___x_1025_; lean_object* v___x_4627__overap_1026_; lean_object* v___x_1027_; 
v___x_1019_ = l_StateRefT_x27_instMonad___redArg(v___x_1018_);
v___x_1020_ = l_ReaderT_instMonad___redArg(v___x_1019_);
v___x_1021_ = l_StateRefT_x27_instMonad___redArg(v___x_1020_);
v___x_1022_ = l_ReaderT_instMonad___redArg(v___x_1021_);
v___x_1023_ = l_ReaderT_instMonad___redArg(v___x_1022_);
v_mvarId_1024_ = lean_ctor_get(v_goal_942_, 1);
lean_inc(v_mvarId_1024_);
v___x_1025_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_GoalM_runCore___boxed), 13, 3);
lean_closure_set(v___x_1025_, 0, lean_box(0));
lean_closure_set(v___x_1025_, 1, v_goal_942_);
lean_closure_set(v___x_1025_, 2, v_x_927_);
v___x_4627__overap_1026_ = l_Lean_MVarId_withContext___redArg(v___x_981_, v___x_1023_, v_mvarId_1024_, v___x_1025_);
lean_inc(v_a_938_);
lean_inc_ref(v_a_937_);
lean_inc(v_a_936_);
lean_inc_ref(v_a_935_);
lean_inc(v_a_934_);
lean_inc_ref(v_a_933_);
lean_inc(v_a_932_);
lean_inc_ref(v_a_931_);
lean_inc(v_a_930_);
v___x_1027_ = lean_apply_10(v___x_4627__overap_1026_, v_a_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_, v_a_935_, v_a_936_, v_a_937_, v_a_938_, lean_box(0));
if (lean_obj_tag(v___x_1027_) == 0)
{
lean_object* v_a_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1056_; 
v_a_1028_ = lean_ctor_get(v___x_1027_, 0);
v_isSharedCheck_1056_ = !lean_is_exclusive(v___x_1027_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1030_ = v___x_1027_;
v_isShared_1031_ = v_isSharedCheck_1056_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_a_1028_);
lean_dec(v___x_1027_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1056_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v_fst_1032_; lean_object* v_snd_1033_; lean_object* v___x_1035_; 
v_fst_1032_ = lean_ctor_get(v_a_1028_, 0);
lean_inc(v_fst_1032_);
v_snd_1033_ = lean_ctor_get(v_a_1028_, 1);
lean_inc(v_snd_1033_);
lean_dec(v_a_1028_);
if (v_isShared_945_ == 0)
{
lean_ctor_set(v___x_944_, 0, v_snd_1033_);
v___x_1035_ = v___x_944_;
goto v_reusejp_1034_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_snd_1033_);
v___x_1035_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1034_;
}
v_reusejp_1034_:
{
lean_object* v___x_1036_; lean_object* v_caches_1037_; lean_object* v_typeAnalysis_1038_; lean_object* v_hypotheses_1039_; uint8_t v_didChange_1040_; lean_object* v_eprBvProblem_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1053_; 
v___x_1036_ = lean_st_ref_take(v_a_929_);
v_caches_1037_ = lean_ctor_get(v___x_1036_, 0);
v_typeAnalysis_1038_ = lean_ctor_get(v___x_1036_, 1);
v_hypotheses_1039_ = lean_ctor_get(v___x_1036_, 3);
v_didChange_1040_ = lean_ctor_get_uint8(v___x_1036_, sizeof(void*)*5);
v_eprBvProblem_1041_ = lean_ctor_get(v___x_1036_, 4);
v_isSharedCheck_1053_ = !lean_is_exclusive(v___x_1036_);
if (v_isSharedCheck_1053_ == 0)
{
lean_object* v_unused_1054_; 
v_unused_1054_ = lean_ctor_get(v___x_1036_, 2);
lean_dec(v_unused_1054_);
v___x_1043_ = v___x_1036_;
v_isShared_1044_ = v_isSharedCheck_1053_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_eprBvProblem_1041_);
lean_inc(v_hypotheses_1039_);
lean_inc(v_typeAnalysis_1038_);
lean_inc(v_caches_1037_);
lean_dec(v___x_1036_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1053_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___x_1046_; 
if (v_isShared_1044_ == 0)
{
lean_ctor_set(v___x_1043_, 2, v___x_1035_);
v___x_1046_ = v___x_1043_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v_caches_1037_);
lean_ctor_set(v_reuseFailAlloc_1052_, 1, v_typeAnalysis_1038_);
lean_ctor_set(v_reuseFailAlloc_1052_, 2, v___x_1035_);
lean_ctor_set(v_reuseFailAlloc_1052_, 3, v_hypotheses_1039_);
lean_ctor_set(v_reuseFailAlloc_1052_, 4, v_eprBvProblem_1041_);
lean_ctor_set_uint8(v_reuseFailAlloc_1052_, sizeof(void*)*5, v_didChange_1040_);
v___x_1046_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
lean_object* v___x_1047_; lean_object* v___x_1049_; 
v___x_1047_ = lean_st_ref_put(v_a_929_, v___x_1046_);
if (v_isShared_1031_ == 0)
{
lean_ctor_set_tag(v___x_1030_, 1);
lean_ctor_set(v___x_1030_, 0, v_fst_1032_);
v___x_1049_ = v___x_1030_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1051_; 
v_reuseFailAlloc_1051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1051_, 0, v_fst_1032_);
v___x_1049_ = v_reuseFailAlloc_1051_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
uint8_t v_tag_1050_; 
v_tag_1050_ = 0;
struct lean_results_1 _res = {v___x_1049_, v_tag_1050_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_1057_; uint8_t v_tag_1058_; 
lean_del_object(v___x_944_);
v_a_1057_ = lean_ctor_get(v___x_1027_, 0);
lean_inc(v_a_1057_);
lean_dec_ref_known(v___x_1027_, 1);
v_tag_1058_ = 1;
struct lean_results_1 _res = {v_a_1057_, v_tag_1058_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1066_; uint8_t v_tag_1067_; 
lean_dec_ref(v_target_941_);
lean_dec_ref(v_x_927_);
v___x_1066_ = lean_box(0);
v_tag_1067_ = 0;
struct lean_results_1 _res = {v___x_1066_, v_tag_1067_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___boxed(lean_object* v_00_u03b1_1068_, lean_object* v_x_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_){
_start:
{
lean_object* v_res_1082_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal(v_00_u03b1_1068_, v_x_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_);
v_res_1082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1082_, 0, _res.v0);
}
lean_dec(v_a_1080_);
lean_dec_ref(v_a_1079_);
lean_dec(v_a_1078_);
lean_dec_ref(v_a_1077_);
lean_dec(v_a_1076_);
lean_dec_ref(v_a_1075_);
lean_dec(v_a_1074_);
lean_dec_ref(v_a_1073_);
lean_dec(v_a_1072_);
lean_dec(v_a_1071_);
lean_dec_ref(v_a_1070_);
return v_res_1082_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0(lean_object* v_x_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v___x_1094_; 
lean_inc(v___y_1088_);
lean_inc_ref(v___y_1087_);
lean_inc(v___y_1086_);
lean_inc_ref(v___y_1085_);
lean_inc(v___y_1084_);
v___x_1094_ = lean_apply_10(v_x_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1094_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1094_);
lean_dec_ref(v___x_1094_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0___boxed(lean_object* v_x_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_){
_start:
{
lean_object* v_res_1106_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0(v_x_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_);
v_res_1106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1106_, 0, _res.v0);
}
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
lean_dec(v___y_1098_);
lean_dec_ref(v___y_1097_);
lean_dec(v___y_1096_);
return v_res_1106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg(lean_object* v_mvarId_1107_, lean_object* v_x_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_){
_start:
{
lean_object* v___f_1119_; lean_object* v___y_1120_; uint8_t v___y_1121_; 
lean_inc(v___y_1113_);
lean_inc_ref(v___y_1112_);
lean_inc(v___y_1111_);
lean_inc_ref(v___y_1110_);
lean_inc(v___y_1109_);
v___f_1119_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_1119_, 0, v_x_1108_);
lean_closure_set(v___f_1119_, 1, v___y_1109_);
lean_closure_set(v___f_1119_, 2, v___y_1110_);
lean_closure_set(v___f_1119_, 3, v___y_1111_);
lean_closure_set(v___f_1119_, 4, v___y_1112_);
lean_closure_set(v___f_1119_, 5, v___y_1113_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1107_, v___f_1119_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v___y_1120_ = _res.v0;
v___y_1121_ = _res.v1;
}
if (v___y_1121_ == 0)
{
struct lean_results_1 _res = {v___y_1120_, v___y_1121_};
return _res;
}
else
{
uint8_t v_tag_1122_; 
v_tag_1122_ = 1;
struct lean_results_1 _res = {v___y_1120_, v_tag_1122_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___boxed(lean_object* v_mvarId_1123_, lean_object* v_x_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_){
_start:
{
lean_object* v_res_1135_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg(v_mvarId_1123_, v_x_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_);
v_res_1135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1135_, 0, _res.v0);
}
lean_dec(v___y_1133_);
lean_dec_ref(v___y_1132_);
lean_dec(v___y_1131_);
lean_dec_ref(v___y_1130_);
lean_dec(v___y_1129_);
lean_dec_ref(v___y_1128_);
lean_dec(v___y_1127_);
lean_dec_ref(v___y_1126_);
lean_dec(v___y_1125_);
return v_res_1135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0(lean_object* v_00_u03b1_1136_, lean_object* v_mvarId_1137_, lean_object* v_x_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg(v_mvarId_1137_, v_x_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___boxed(lean_object* v_00_u03b1_1151_, lean_object* v_mvarId_1152_, lean_object* v_x_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_){
_start:
{
lean_object* v_res_1164_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0(v_00_u03b1_1151_, v_mvarId_1152_, v_x_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
v_res_1164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1164_, 0, _res.v0);
}
lean_dec(v___y_1162_);
lean_dec_ref(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
lean_dec(v___y_1154_);
return v_res_1164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0(lean_object* v_goal_1165_, lean_object* v_falseProof_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
lean_object* v___x_1177_; lean_object* v___y_1178_; uint8_t v___y_1179_; 
v___x_1177_ = lean_st_mk_ref(v_goal_1165_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_closeGoal(v_falseProof_1166_, v___x_1177_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
v___y_1178_ = _res.v0;
v___y_1179_ = _res.v1;
}
if (v___y_1179_ == 0)
{
lean_object* v___x_1180_; lean_object* v___x_1181_; uint8_t v_tag_1182_; 
v___x_1180_ = lean_st_ref_get(v___x_1177_);
lean_dec(v___x_1177_);
v___x_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___y_1178_);
lean_ctor_set(v___x_1181_, 1, v___x_1180_);
v_tag_1182_ = 0;
struct lean_results_1 _res = {v___x_1181_, v_tag_1182_};
return _res;
}
else
{
uint8_t v_tag_1183_; 
lean_dec(v___x_1177_);
v_tag_1183_ = 1;
struct lean_results_1 _res = {v___y_1178_, v_tag_1183_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0___boxed(lean_object* v_goal_1184_, lean_object* v_falseProof_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
lean_object* v_res_1196_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0(v_goal_1184_, v_falseProof_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_);
v_res_1196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1196_, 0, _res.v0);
}
lean_dec(v___y_1194_);
lean_dec_ref(v___y_1193_);
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
lean_dec(v___y_1186_);
return v_res_1196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(lean_object* v_falseProof_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_){
_start:
{
lean_object* v___x_1209_; lean_object* v_target_1210_; 
v___x_1209_ = lean_st_ref_get(v_a_1198_);
v_target_1210_ = lean_ctor_get(v___x_1209_, 2);
lean_inc_ref(v_target_1210_);
lean_dec(v___x_1209_);
if (lean_ptr_tag(v_target_1210_) == 2)
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v_target_1213_; 
lean_dec_ref_known(v_target_1210_, 1);
v___x_1211_ = lean_box(0);
v___x_1212_ = lean_st_ref_get(v_a_1198_);
v_target_1213_ = lean_ctor_get(v___x_1212_, 2);
lean_inc_ref(v_target_1213_);
lean_dec(v___x_1212_);
if (lean_ptr_tag(v_target_1213_) == 2)
{
lean_object* v_goal_1214_; lean_object* v___x_1216_; uint8_t v_isShared_1217_; uint8_t v_isSharedCheck_1243_; 
v_goal_1214_ = lean_ctor_get(v_target_1213_, 0);
v_isSharedCheck_1243_ = !lean_is_exclusive(v_target_1213_);
if (v_isSharedCheck_1243_ == 0)
{
v___x_1216_ = v_target_1213_;
v_isShared_1217_ = v_isSharedCheck_1243_;
goto v_resetjp_1215_;
}
else
{
lean_inc(v_goal_1214_);
lean_dec(v_target_1213_);
v___x_1216_ = lean_box(0);
v_isShared_1217_ = v_isSharedCheck_1243_;
goto v_resetjp_1215_;
}
v_resetjp_1215_:
{
lean_object* v_mvarId_1218_; lean_object* v___f_1219_; lean_object* v___y_1220_; uint8_t v___y_1221_; 
v_mvarId_1218_ = lean_ctor_get(v_goal_1214_, 1);
lean_inc(v_mvarId_1218_);
v___f_1219_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0___boxed), 12, 2);
lean_closure_set(v___f_1219_, 0, v_goal_1214_);
lean_closure_set(v___f_1219_, 1, v_falseProof_1197_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg(v_mvarId_1218_, v___f_1219_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_, v_a_1207_);
v___y_1220_ = _res.v0;
v___y_1221_ = _res.v1;
}
if (v___y_1221_ == 0)
{
lean_object* v_snd_1222_; lean_object* v___x_1224_; 
v_snd_1222_ = lean_ctor_get(v___y_1220_, 1);
lean_inc(v_snd_1222_);
lean_dec(v___y_1220_);
if (v_isShared_1217_ == 0)
{
lean_ctor_set(v___x_1216_, 0, v_snd_1222_);
v___x_1224_ = v___x_1216_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v_snd_1222_);
v___x_1224_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
lean_object* v___x_1225_; lean_object* v_caches_1226_; lean_object* v_typeAnalysis_1227_; lean_object* v_hypotheses_1228_; uint8_t v_didChange_1229_; lean_object* v_eprBvProblem_1230_; lean_object* v___x_1232_; uint8_t v_isShared_1233_; uint8_t v_isSharedCheck_1239_; 
v___x_1225_ = lean_st_ref_take(v_a_1198_);
v_caches_1226_ = lean_ctor_get(v___x_1225_, 0);
v_typeAnalysis_1227_ = lean_ctor_get(v___x_1225_, 1);
v_hypotheses_1228_ = lean_ctor_get(v___x_1225_, 3);
v_didChange_1229_ = lean_ctor_get_uint8(v___x_1225_, sizeof(void*)*5);
v_eprBvProblem_1230_ = lean_ctor_get(v___x_1225_, 4);
v_isSharedCheck_1239_ = !lean_is_exclusive(v___x_1225_);
if (v_isSharedCheck_1239_ == 0)
{
lean_object* v_unused_1240_; 
v_unused_1240_ = lean_ctor_get(v___x_1225_, 2);
lean_dec(v_unused_1240_);
v___x_1232_ = v___x_1225_;
v_isShared_1233_ = v_isSharedCheck_1239_;
goto v_resetjp_1231_;
}
else
{
lean_inc(v_eprBvProblem_1230_);
lean_inc(v_hypotheses_1228_);
lean_inc(v_typeAnalysis_1227_);
lean_inc(v_caches_1226_);
lean_dec(v___x_1225_);
v___x_1232_ = lean_box(0);
v_isShared_1233_ = v_isSharedCheck_1239_;
goto v_resetjp_1231_;
}
v_resetjp_1231_:
{
lean_object* v___x_1235_; 
if (v_isShared_1233_ == 0)
{
lean_ctor_set(v___x_1232_, 2, v___x_1224_);
v___x_1235_ = v___x_1232_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1238_; 
v_reuseFailAlloc_1238_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1238_, 0, v_caches_1226_);
lean_ctor_set(v_reuseFailAlloc_1238_, 1, v_typeAnalysis_1227_);
lean_ctor_set(v_reuseFailAlloc_1238_, 2, v___x_1224_);
lean_ctor_set(v_reuseFailAlloc_1238_, 3, v_hypotheses_1228_);
lean_ctor_set(v_reuseFailAlloc_1238_, 4, v_eprBvProblem_1230_);
lean_ctor_set_uint8(v_reuseFailAlloc_1238_, sizeof(void*)*5, v_didChange_1229_);
v___x_1235_ = v_reuseFailAlloc_1238_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
lean_object* v___x_1236_; uint8_t v_tag_1237_; 
v___x_1236_ = lean_st_ref_put(v_a_1198_, v___x_1235_);
v_tag_1237_ = 0;
struct lean_results_1 _res = {v___x_1211_, v_tag_1237_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1242_; 
lean_del_object(v___x_1216_);
v_tag_1242_ = 1;
struct lean_results_1 _res = {v___y_1220_, v_tag_1242_};
return _res;
}
}
}
else
{
uint8_t v_tag_1244_; 
lean_dec_ref(v_target_1213_);
lean_dec_ref(v_falseProof_1197_);
v_tag_1244_ = 0;
struct lean_results_1 _res = {v___x_1211_, v_tag_1244_};
return _res;
}
}
else
{
lean_object* v_mvar_1245_; 
v_mvar_1245_ = lean_ctor_get(v_target_1210_, 0);
lean_inc(v_mvar_1245_);
lean_dec_ref(v_target_1210_);
return l_Lean_MVarId_assignFalseProof(v_mvar_1245_, v_falseProof_1197_, v_a_1204_, v_a_1205_, v_a_1206_, v_a_1207_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___boxed(lean_object* v_falseProof_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_){
_start:
{
lean_object* v_res_1260_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_falseProof_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v_res_1260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1260_, 0, _res.v0);
}
lean_dec(v_a_1258_);
lean_dec_ref(v_a_1257_);
lean_dec(v_a_1256_);
lean_dec_ref(v_a_1255_);
lean_dec(v_a_1254_);
lean_dec_ref(v_a_1253_);
lean_dec(v_a_1252_);
lean_dec_ref(v_a_1251_);
lean_dec(v_a_1250_);
lean_dec(v_a_1249_);
return v_res_1260_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget(lean_object* v_falseProof_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_falseProof_1261_, v_a_1263_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_, v_a_1272_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___boxed(lean_object* v_falseProof_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_){
_start:
{
lean_object* v_res_1289_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget(v_falseProof_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_);
v_res_1289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1289_, 0, _res.v0);
}
lean_dec(v_a_1287_);
lean_dec_ref(v_a_1286_);
lean_dec(v_a_1285_);
lean_dec_ref(v_a_1284_);
lean_dec(v_a_1283_);
lean_dec_ref(v_a_1282_);
lean_dec(v_a_1281_);
lean_dec_ref(v_a_1280_);
lean_dec(v_a_1279_);
lean_dec(v_a_1278_);
lean_dec_ref(v_a_1277_);
return v_res_1289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___redArg(lean_object* v_a_1290_){
_start:
{
lean_object* v___x_1292_; uint8_t v_didChange_1293_; uint8_t v_tag_1294_; lean_object* v___x_1295_; 
v___x_1292_ = lean_st_ref_get(v_a_1290_);
v_didChange_1293_ = lean_ctor_get_uint8(v___x_1292_, sizeof(void*)*5);
lean_dec(v___x_1292_);
v_tag_1294_ = 0;
v___x_1295_ = lean_box(v_didChange_1293_);
struct lean_results_1 _res = {v___x_1295_, v_tag_1294_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___redArg___boxed(lean_object* v_a_1296_, lean_object* v_a_1297_){
_start:
{
lean_object* v_res_1298_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___redArg(v_a_1296_);
v_res_1298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1298_, 0, _res.v0);
}
lean_dec(v_a_1296_);
return v_res_1298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange(lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_){
_start:
{
lean_object* v___x_1311_; uint8_t v_didChange_1312_; uint8_t v_tag_1313_; lean_object* v___x_1314_; 
v___x_1311_ = lean_st_ref_get(v_a_1300_);
v_didChange_1312_ = lean_ctor_get_uint8(v___x_1311_, sizeof(void*)*5);
lean_dec(v___x_1311_);
v_tag_1313_ = 0;
v___x_1314_ = lean_box(v_didChange_1312_);
struct lean_results_1 _res = {v___x_1314_, v_tag_1313_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___boxed(lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_){
_start:
{
lean_object* v_res_1327_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange(v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_);
v_res_1327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1327_, 0, _res.v0);
}
lean_dec(v_a_1325_);
lean_dec_ref(v_a_1324_);
lean_dec(v_a_1323_);
lean_dec_ref(v_a_1322_);
lean_dec(v_a_1321_);
lean_dec_ref(v_a_1320_);
lean_dec(v_a_1319_);
lean_dec_ref(v_a_1318_);
lean_dec(v_a_1317_);
lean_dec(v_a_1316_);
lean_dec_ref(v_a_1315_);
return v_res_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___redArg(lean_object* v_a_1328_){
_start:
{
lean_object* v___x_1330_; lean_object* v_caches_1331_; lean_object* v_typeAnalysis_1332_; lean_object* v_target_1333_; lean_object* v_hypotheses_1334_; lean_object* v_eprBvProblem_1335_; lean_object* v___x_1337_; uint8_t v_isShared_1338_; uint8_t v_isSharedCheck_1346_; 
v___x_1330_ = lean_st_ref_take(v_a_1328_);
v_caches_1331_ = lean_ctor_get(v___x_1330_, 0);
v_typeAnalysis_1332_ = lean_ctor_get(v___x_1330_, 1);
v_target_1333_ = lean_ctor_get(v___x_1330_, 2);
v_hypotheses_1334_ = lean_ctor_get(v___x_1330_, 3);
v_eprBvProblem_1335_ = lean_ctor_get(v___x_1330_, 4);
v_isSharedCheck_1346_ = !lean_is_exclusive(v___x_1330_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1337_ = v___x_1330_;
v_isShared_1338_ = v_isSharedCheck_1346_;
goto v_resetjp_1336_;
}
else
{
lean_inc(v_eprBvProblem_1335_);
lean_inc(v_hypotheses_1334_);
lean_inc(v_target_1333_);
lean_inc(v_typeAnalysis_1332_);
lean_inc(v_caches_1331_);
lean_dec(v___x_1330_);
v___x_1337_ = lean_box(0);
v_isShared_1338_ = v_isSharedCheck_1346_;
goto v_resetjp_1336_;
}
v_resetjp_1336_:
{
lean_object* v___x_1339_; uint8_t v___x_1340_; lean_object* v___x_1342_; 
v___x_1339_ = lean_box(0);
v___x_1340_ = 0;
if (v_isShared_1338_ == 0)
{
v___x_1342_ = v___x_1337_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v_caches_1331_);
lean_ctor_set(v_reuseFailAlloc_1345_, 1, v_typeAnalysis_1332_);
lean_ctor_set(v_reuseFailAlloc_1345_, 2, v_target_1333_);
lean_ctor_set(v_reuseFailAlloc_1345_, 3, v_hypotheses_1334_);
lean_ctor_set(v_reuseFailAlloc_1345_, 4, v_eprBvProblem_1335_);
v___x_1342_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
lean_object* v___x_1343_; uint8_t v_tag_1344_; 
lean_ctor_set_uint8(v___x_1342_, sizeof(void*)*5, v___x_1340_);
v___x_1343_ = lean_st_ref_put(v_a_1328_, v___x_1342_);
v_tag_1344_ = 0;
struct lean_results_1 _res = {v___x_1339_, v_tag_1344_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___redArg___boxed(lean_object* v_a_1347_, lean_object* v_a_1348_){
_start:
{
lean_object* v_res_1349_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___redArg(v_a_1347_);
v_res_1349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1349_, 0, _res.v0);
}
lean_dec(v_a_1347_);
return v_res_1349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange(lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_){
_start:
{
lean_object* v___x_1362_; lean_object* v_caches_1363_; lean_object* v_typeAnalysis_1364_; lean_object* v_target_1365_; lean_object* v_hypotheses_1366_; lean_object* v_eprBvProblem_1367_; lean_object* v___x_1369_; uint8_t v_isShared_1370_; uint8_t v_isSharedCheck_1378_; 
v___x_1362_ = lean_st_ref_take(v_a_1351_);
v_caches_1363_ = lean_ctor_get(v___x_1362_, 0);
v_typeAnalysis_1364_ = lean_ctor_get(v___x_1362_, 1);
v_target_1365_ = lean_ctor_get(v___x_1362_, 2);
v_hypotheses_1366_ = lean_ctor_get(v___x_1362_, 3);
v_eprBvProblem_1367_ = lean_ctor_get(v___x_1362_, 4);
v_isSharedCheck_1378_ = !lean_is_exclusive(v___x_1362_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1369_ = v___x_1362_;
v_isShared_1370_ = v_isSharedCheck_1378_;
goto v_resetjp_1368_;
}
else
{
lean_inc(v_eprBvProblem_1367_);
lean_inc(v_hypotheses_1366_);
lean_inc(v_target_1365_);
lean_inc(v_typeAnalysis_1364_);
lean_inc(v_caches_1363_);
lean_dec(v___x_1362_);
v___x_1369_ = lean_box(0);
v_isShared_1370_ = v_isSharedCheck_1378_;
goto v_resetjp_1368_;
}
v_resetjp_1368_:
{
lean_object* v___x_1371_; uint8_t v___x_1372_; lean_object* v___x_1374_; 
v___x_1371_ = lean_box(0);
v___x_1372_ = 0;
if (v_isShared_1370_ == 0)
{
v___x_1374_ = v___x_1369_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v_caches_1363_);
lean_ctor_set(v_reuseFailAlloc_1377_, 1, v_typeAnalysis_1364_);
lean_ctor_set(v_reuseFailAlloc_1377_, 2, v_target_1365_);
lean_ctor_set(v_reuseFailAlloc_1377_, 3, v_hypotheses_1366_);
lean_ctor_set(v_reuseFailAlloc_1377_, 4, v_eprBvProblem_1367_);
v___x_1374_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
lean_object* v___x_1375_; uint8_t v_tag_1376_; 
lean_ctor_set_uint8(v___x_1374_, sizeof(void*)*5, v___x_1372_);
v___x_1375_ = lean_st_ref_put(v_a_1351_, v___x_1374_);
v_tag_1376_ = 0;
struct lean_results_1 _res = {v___x_1371_, v_tag_1376_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___boxed(lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_){
_start:
{
lean_object* v_res_1391_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange(v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_, v_a_1387_, v_a_1388_, v_a_1389_);
v_res_1391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1391_, 0, _res.v0);
}
lean_dec(v_a_1389_);
lean_dec_ref(v_a_1388_);
lean_dec(v_a_1387_);
lean_dec_ref(v_a_1386_);
lean_dec(v_a_1385_);
lean_dec_ref(v_a_1384_);
lean_dec(v_a_1383_);
lean_dec_ref(v_a_1382_);
lean_dec(v_a_1381_);
lean_dec(v_a_1380_);
lean_dec_ref(v_a_1379_);
return v_res_1391_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___redArg(lean_object* v_a_1392_){
_start:
{
lean_object* v___x_1394_; lean_object* v_caches_1395_; lean_object* v_typeAnalysis_1396_; lean_object* v_target_1397_; lean_object* v_hypotheses_1398_; lean_object* v_eprBvProblem_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1410_; 
v___x_1394_ = lean_st_ref_take(v_a_1392_);
v_caches_1395_ = lean_ctor_get(v___x_1394_, 0);
v_typeAnalysis_1396_ = lean_ctor_get(v___x_1394_, 1);
v_target_1397_ = lean_ctor_get(v___x_1394_, 2);
v_hypotheses_1398_ = lean_ctor_get(v___x_1394_, 3);
v_eprBvProblem_1399_ = lean_ctor_get(v___x_1394_, 4);
v_isSharedCheck_1410_ = !lean_is_exclusive(v___x_1394_);
if (v_isSharedCheck_1410_ == 0)
{
v___x_1401_ = v___x_1394_;
v_isShared_1402_ = v_isSharedCheck_1410_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_eprBvProblem_1399_);
lean_inc(v_hypotheses_1398_);
lean_inc(v_target_1397_);
lean_inc(v_typeAnalysis_1396_);
lean_inc(v_caches_1395_);
lean_dec(v___x_1394_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1410_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v___x_1403_; uint8_t v___x_1404_; lean_object* v___x_1406_; 
v___x_1403_ = lean_box(0);
v___x_1404_ = 1;
if (v_isShared_1402_ == 0)
{
v___x_1406_ = v___x_1401_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v_caches_1395_);
lean_ctor_set(v_reuseFailAlloc_1409_, 1, v_typeAnalysis_1396_);
lean_ctor_set(v_reuseFailAlloc_1409_, 2, v_target_1397_);
lean_ctor_set(v_reuseFailAlloc_1409_, 3, v_hypotheses_1398_);
lean_ctor_set(v_reuseFailAlloc_1409_, 4, v_eprBvProblem_1399_);
v___x_1406_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
lean_object* v___x_1407_; uint8_t v_tag_1408_; 
lean_ctor_set_uint8(v___x_1406_, sizeof(void*)*5, v___x_1404_);
v___x_1407_ = lean_st_ref_put(v_a_1392_, v___x_1406_);
v_tag_1408_ = 0;
struct lean_results_1 _res = {v___x_1403_, v_tag_1408_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___redArg___boxed(lean_object* v_a_1411_, lean_object* v_a_1412_){
_start:
{
lean_object* v_res_1413_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___redArg(v_a_1411_);
v_res_1413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1413_, 0, _res.v0);
}
lean_dec(v_a_1411_);
return v_res_1413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange(lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_, lean_object* v_a_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_){
_start:
{
lean_object* v___x_1426_; lean_object* v_caches_1427_; lean_object* v_typeAnalysis_1428_; lean_object* v_target_1429_; lean_object* v_hypotheses_1430_; lean_object* v_eprBvProblem_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1442_; 
v___x_1426_ = lean_st_ref_take(v_a_1415_);
v_caches_1427_ = lean_ctor_get(v___x_1426_, 0);
v_typeAnalysis_1428_ = lean_ctor_get(v___x_1426_, 1);
v_target_1429_ = lean_ctor_get(v___x_1426_, 2);
v_hypotheses_1430_ = lean_ctor_get(v___x_1426_, 3);
v_eprBvProblem_1431_ = lean_ctor_get(v___x_1426_, 4);
v_isSharedCheck_1442_ = !lean_is_exclusive(v___x_1426_);
if (v_isSharedCheck_1442_ == 0)
{
v___x_1433_ = v___x_1426_;
v_isShared_1434_ = v_isSharedCheck_1442_;
goto v_resetjp_1432_;
}
else
{
lean_inc(v_eprBvProblem_1431_);
lean_inc(v_hypotheses_1430_);
lean_inc(v_target_1429_);
lean_inc(v_typeAnalysis_1428_);
lean_inc(v_caches_1427_);
lean_dec(v___x_1426_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1442_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v___x_1435_; uint8_t v___x_1436_; lean_object* v___x_1438_; 
v___x_1435_ = lean_box(0);
v___x_1436_ = 1;
if (v_isShared_1434_ == 0)
{
v___x_1438_ = v___x_1433_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v_caches_1427_);
lean_ctor_set(v_reuseFailAlloc_1441_, 1, v_typeAnalysis_1428_);
lean_ctor_set(v_reuseFailAlloc_1441_, 2, v_target_1429_);
lean_ctor_set(v_reuseFailAlloc_1441_, 3, v_hypotheses_1430_);
lean_ctor_set(v_reuseFailAlloc_1441_, 4, v_eprBvProblem_1431_);
v___x_1438_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
lean_object* v___x_1439_; uint8_t v_tag_1440_; 
lean_ctor_set_uint8(v___x_1438_, sizeof(void*)*5, v___x_1436_);
v___x_1439_ = lean_st_ref_put(v_a_1415_, v___x_1438_);
v_tag_1440_ = 0;
struct lean_results_1 _res = {v___x_1435_, v_tag_1440_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___boxed(lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_){
_start:
{
lean_object* v_res_1455_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange(v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_, v_a_1453_);
v_res_1455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1455_, 0, _res.v0);
}
lean_dec(v_a_1453_);
lean_dec_ref(v_a_1452_);
lean_dec(v_a_1451_);
lean_dec_ref(v_a_1450_);
lean_dec(v_a_1449_);
lean_dec_ref(v_a_1448_);
lean_dec(v_a_1447_);
lean_dec_ref(v_a_1446_);
lean_dec(v_a_1445_);
lean_dec(v_a_1444_);
lean_dec_ref(v_a_1443_);
return v_res_1455_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___redArg(lean_object* v_a_1456_){
_start:
{
lean_object* v___x_1458_; lean_object* v_caches_1459_; uint8_t v_tag_1460_; 
v___x_1458_ = lean_st_ref_get(v_a_1456_);
v_caches_1459_ = lean_ctor_get(v___x_1458_, 0);
lean_inc_ref(v_caches_1459_);
lean_dec(v___x_1458_);
v_tag_1460_ = 0;
struct lean_results_1 _res = {v_caches_1459_, v_tag_1460_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___redArg___boxed(lean_object* v_a_1461_, lean_object* v_a_1462_){
_start:
{
lean_object* v_res_1463_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___redArg(v_a_1461_);
v_res_1463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1463_, 0, _res.v0);
}
lean_dec(v_a_1461_);
return v_res_1463_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches(lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_){
_start:
{
lean_object* v___x_1476_; lean_object* v_caches_1477_; uint8_t v_tag_1478_; 
v___x_1476_ = lean_st_ref_get(v_a_1465_);
v_caches_1477_ = lean_ctor_get(v___x_1476_, 0);
lean_inc_ref(v_caches_1477_);
lean_dec(v___x_1476_);
v_tag_1478_ = 0;
struct lean_results_1 _res = {v_caches_1477_, v_tag_1478_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___boxed(lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_){
_start:
{
lean_object* v_res_1491_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches(v_a_1479_, v_a_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_);
v_res_1491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1491_, 0, _res.v0);
}
lean_dec(v_a_1489_);
lean_dec_ref(v_a_1488_);
lean_dec(v_a_1487_);
lean_dec_ref(v_a_1486_);
lean_dec(v_a_1485_);
lean_dec_ref(v_a_1484_);
lean_dec(v_a_1483_);
lean_dec_ref(v_a_1482_);
lean_dec(v_a_1481_);
lean_dec(v_a_1480_);
lean_dec_ref(v_a_1479_);
return v_res_1491_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___redArg(lean_object* v_caches_1492_, lean_object* v_a_1493_){
_start:
{
lean_object* v___x_1495_; lean_object* v_typeAnalysis_1496_; lean_object* v_target_1497_; lean_object* v_hypotheses_1498_; uint8_t v_didChange_1499_; lean_object* v_eprBvProblem_1500_; lean_object* v___x_1502_; uint8_t v_isShared_1503_; uint8_t v_isSharedCheck_1510_; 
v___x_1495_ = lean_st_ref_take(v_a_1493_);
v_typeAnalysis_1496_ = lean_ctor_get(v___x_1495_, 1);
v_target_1497_ = lean_ctor_get(v___x_1495_, 2);
v_hypotheses_1498_ = lean_ctor_get(v___x_1495_, 3);
v_didChange_1499_ = lean_ctor_get_uint8(v___x_1495_, sizeof(void*)*5);
v_eprBvProblem_1500_ = lean_ctor_get(v___x_1495_, 4);
v_isSharedCheck_1510_ = !lean_is_exclusive(v___x_1495_);
if (v_isSharedCheck_1510_ == 0)
{
lean_object* v_unused_1511_; 
v_unused_1511_ = lean_ctor_get(v___x_1495_, 0);
lean_dec(v_unused_1511_);
v___x_1502_ = v___x_1495_;
v_isShared_1503_ = v_isSharedCheck_1510_;
goto v_resetjp_1501_;
}
else
{
lean_inc(v_eprBvProblem_1500_);
lean_inc(v_hypotheses_1498_);
lean_inc(v_target_1497_);
lean_inc(v_typeAnalysis_1496_);
lean_dec(v___x_1495_);
v___x_1502_ = lean_box(0);
v_isShared_1503_ = v_isSharedCheck_1510_;
goto v_resetjp_1501_;
}
v_resetjp_1501_:
{
lean_object* v___x_1504_; lean_object* v___x_1506_; 
v___x_1504_ = lean_box(0);
if (v_isShared_1503_ == 0)
{
lean_ctor_set(v___x_1502_, 0, v_caches_1492_);
v___x_1506_ = v___x_1502_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v_caches_1492_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v_typeAnalysis_1496_);
lean_ctor_set(v_reuseFailAlloc_1509_, 2, v_target_1497_);
lean_ctor_set(v_reuseFailAlloc_1509_, 3, v_hypotheses_1498_);
lean_ctor_set(v_reuseFailAlloc_1509_, 4, v_eprBvProblem_1500_);
lean_ctor_set_uint8(v_reuseFailAlloc_1509_, sizeof(void*)*5, v_didChange_1499_);
v___x_1506_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
lean_object* v___x_1507_; uint8_t v_tag_1508_; 
v___x_1507_ = lean_st_ref_put(v_a_1493_, v___x_1506_);
v_tag_1508_ = 0;
struct lean_results_1 _res = {v___x_1504_, v_tag_1508_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___redArg___boxed(lean_object* v_caches_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_){
_start:
{
lean_object* v_res_1515_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___redArg(v_caches_1512_, v_a_1513_);
v_res_1515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1515_, 0, _res.v0);
}
lean_dec(v_a_1513_);
return v_res_1515_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches(lean_object* v_caches_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_){
_start:
{
lean_object* v___x_1529_; lean_object* v_typeAnalysis_1530_; lean_object* v_target_1531_; lean_object* v_hypotheses_1532_; uint8_t v_didChange_1533_; lean_object* v_eprBvProblem_1534_; lean_object* v___x_1536_; uint8_t v_isShared_1537_; uint8_t v_isSharedCheck_1544_; 
v___x_1529_ = lean_st_ref_take(v_a_1518_);
v_typeAnalysis_1530_ = lean_ctor_get(v___x_1529_, 1);
v_target_1531_ = lean_ctor_get(v___x_1529_, 2);
v_hypotheses_1532_ = lean_ctor_get(v___x_1529_, 3);
v_didChange_1533_ = lean_ctor_get_uint8(v___x_1529_, sizeof(void*)*5);
v_eprBvProblem_1534_ = lean_ctor_get(v___x_1529_, 4);
v_isSharedCheck_1544_ = !lean_is_exclusive(v___x_1529_);
if (v_isSharedCheck_1544_ == 0)
{
lean_object* v_unused_1545_; 
v_unused_1545_ = lean_ctor_get(v___x_1529_, 0);
lean_dec(v_unused_1545_);
v___x_1536_ = v___x_1529_;
v_isShared_1537_ = v_isSharedCheck_1544_;
goto v_resetjp_1535_;
}
else
{
lean_inc(v_eprBvProblem_1534_);
lean_inc(v_hypotheses_1532_);
lean_inc(v_target_1531_);
lean_inc(v_typeAnalysis_1530_);
lean_dec(v___x_1529_);
v___x_1536_ = lean_box(0);
v_isShared_1537_ = v_isSharedCheck_1544_;
goto v_resetjp_1535_;
}
v_resetjp_1535_:
{
lean_object* v___x_1538_; lean_object* v___x_1540_; 
v___x_1538_ = lean_box(0);
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 0, v_caches_1516_);
v___x_1540_ = v___x_1536_;
goto v_reusejp_1539_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v_caches_1516_);
lean_ctor_set(v_reuseFailAlloc_1543_, 1, v_typeAnalysis_1530_);
lean_ctor_set(v_reuseFailAlloc_1543_, 2, v_target_1531_);
lean_ctor_set(v_reuseFailAlloc_1543_, 3, v_hypotheses_1532_);
lean_ctor_set(v_reuseFailAlloc_1543_, 4, v_eprBvProblem_1534_);
lean_ctor_set_uint8(v_reuseFailAlloc_1543_, sizeof(void*)*5, v_didChange_1533_);
v___x_1540_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1539_;
}
v_reusejp_1539_:
{
lean_object* v___x_1541_; uint8_t v_tag_1542_; 
v___x_1541_ = lean_st_ref_put(v_a_1518_, v___x_1540_);
v_tag_1542_ = 0;
struct lean_results_1 _res = {v___x_1538_, v_tag_1542_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___boxed(lean_object* v_caches_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_){
_start:
{
lean_object* v_res_1559_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches(v_caches_1546_, v_a_1547_, v_a_1548_, v_a_1549_, v_a_1550_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_);
v_res_1559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1559_, 0, _res.v0);
}
lean_dec(v_a_1557_);
lean_dec_ref(v_a_1556_);
lean_dec(v_a_1555_);
lean_dec_ref(v_a_1554_);
lean_dec(v_a_1553_);
lean_dec_ref(v_a_1552_);
lean_dec(v_a_1551_);
lean_dec_ref(v_a_1550_);
lean_dec(v_a_1549_);
lean_dec(v_a_1548_);
lean_dec_ref(v_a_1547_);
return v_res_1559_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0(void){
_start:
{
lean_object* v___x_1560_; 
v___x_1560_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1560_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1(void){
_start:
{
lean_object* v___x_1561_; lean_object* v___x_1562_; 
v___x_1561_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0);
v___x_1562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1562_, 0, v___x_1561_);
return v___x_1562_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2(void){
_start:
{
lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1563_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1);
v___x_1564_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1563_);
lean_ctor_set(v___x_1564_, 1, v___x_1563_);
lean_ctor_set(v___x_1564_, 2, v___x_1563_);
lean_ctor_set(v___x_1564_, 3, v___x_1563_);
return v___x_1564_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg(lean_object* v_a_1565_, lean_object* v_a_1566_){
_start:
{
uint8_t v_keepCaches_1568_; 
v_keepCaches_1568_ = lean_ctor_get_uint8(v_a_1565_, sizeof(void*)*2);
if (v_keepCaches_1568_ == 0)
{
lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v_typeAnalysis_1571_; lean_object* v_target_1572_; lean_object* v_hypotheses_1573_; uint8_t v_didChange_1574_; lean_object* v_eprBvProblem_1575_; lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1585_; 
v___x_1569_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2);
v___x_1570_ = lean_st_ref_take(v_a_1566_);
v_typeAnalysis_1571_ = lean_ctor_get(v___x_1570_, 1);
v_target_1572_ = lean_ctor_get(v___x_1570_, 2);
v_hypotheses_1573_ = lean_ctor_get(v___x_1570_, 3);
v_didChange_1574_ = lean_ctor_get_uint8(v___x_1570_, sizeof(void*)*5);
v_eprBvProblem_1575_ = lean_ctor_get(v___x_1570_, 4);
v_isSharedCheck_1585_ = !lean_is_exclusive(v___x_1570_);
if (v_isSharedCheck_1585_ == 0)
{
lean_object* v_unused_1586_; 
v_unused_1586_ = lean_ctor_get(v___x_1570_, 0);
lean_dec(v_unused_1586_);
v___x_1577_ = v___x_1570_;
v_isShared_1578_ = v_isSharedCheck_1585_;
goto v_resetjp_1576_;
}
else
{
lean_inc(v_eprBvProblem_1575_);
lean_inc(v_hypotheses_1573_);
lean_inc(v_target_1572_);
lean_inc(v_typeAnalysis_1571_);
lean_dec(v___x_1570_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1585_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v___x_1579_; lean_object* v___x_1581_; 
v___x_1579_ = lean_box(0);
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 0, v___x_1569_);
v___x_1581_ = v___x_1577_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v___x_1569_);
lean_ctor_set(v_reuseFailAlloc_1584_, 1, v_typeAnalysis_1571_);
lean_ctor_set(v_reuseFailAlloc_1584_, 2, v_target_1572_);
lean_ctor_set(v_reuseFailAlloc_1584_, 3, v_hypotheses_1573_);
lean_ctor_set(v_reuseFailAlloc_1584_, 4, v_eprBvProblem_1575_);
lean_ctor_set_uint8(v_reuseFailAlloc_1584_, sizeof(void*)*5, v_didChange_1574_);
v___x_1581_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
lean_object* v___x_1582_; uint8_t v_tag_1583_; 
v___x_1582_ = lean_st_ref_put(v_a_1566_, v___x_1581_);
v_tag_1583_ = 0;
struct lean_results_1 _res = {v___x_1579_, v_tag_1583_};
return _res;
}
}
}
else
{
lean_object* v___x_1587_; uint8_t v_tag_1588_; 
v___x_1587_ = lean_box(0);
v_tag_1588_ = 0;
struct lean_results_1 _res = {v___x_1587_, v_tag_1588_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___boxed(lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_){
_start:
{
lean_object* v_res_1592_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg(v_a_1589_, v_a_1590_);
v_res_1592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1592_, 0, _res.v0);
}
lean_dec(v_a_1590_);
lean_dec_ref(v_a_1589_);
return v_res_1592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches(lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg(v_a_1593_, v_a_1594_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___boxed(lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_){
_start:
{
lean_object* v_res_1619_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches(v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_);
v_res_1619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1619_, 0, _res.v0);
}
lean_dec(v_a_1617_);
lean_dec_ref(v_a_1616_);
lean_dec(v_a_1615_);
lean_dec_ref(v_a_1614_);
lean_dec(v_a_1613_);
lean_dec_ref(v_a_1612_);
lean_dec(v_a_1611_);
lean_dec_ref(v_a_1610_);
lean_dec(v_a_1609_);
lean_dec(v_a_1608_);
lean_dec_ref(v_a_1607_);
return v_res_1619_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___redArg(lean_object* v_a_1620_){
_start:
{
lean_object* v___x_1622_; lean_object* v_typeAnalysis_1623_; uint8_t v_tag_1624_; 
v___x_1622_ = lean_st_ref_get(v_a_1620_);
v_typeAnalysis_1623_ = lean_ctor_get(v___x_1622_, 1);
lean_inc_ref(v_typeAnalysis_1623_);
lean_dec(v___x_1622_);
v_tag_1624_ = 0;
struct lean_results_1 _res = {v_typeAnalysis_1623_, v_tag_1624_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___redArg___boxed(lean_object* v_a_1625_, lean_object* v_a_1626_){
_start:
{
lean_object* v_res_1627_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___redArg(v_a_1625_);
v_res_1627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1627_, 0, _res.v0);
}
lean_dec(v_a_1625_);
return v_res_1627_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis(lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_){
_start:
{
lean_object* v___x_1640_; lean_object* v_typeAnalysis_1641_; uint8_t v_tag_1642_; 
v___x_1640_ = lean_st_ref_get(v_a_1629_);
v_typeAnalysis_1641_ = lean_ctor_get(v___x_1640_, 1);
lean_inc_ref(v_typeAnalysis_1641_);
lean_dec(v___x_1640_);
v_tag_1642_ = 0;
struct lean_results_1 _res = {v_typeAnalysis_1641_, v_tag_1642_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___boxed(lean_object* v_a_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_){
_start:
{
lean_object* v_res_1655_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis(v_a_1643_, v_a_1644_, v_a_1645_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_, v_a_1651_, v_a_1652_, v_a_1653_);
v_res_1655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1655_, 0, _res.v0);
}
lean_dec(v_a_1653_);
lean_dec_ref(v_a_1652_);
lean_dec(v_a_1651_);
lean_dec_ref(v_a_1650_);
lean_dec(v_a_1649_);
lean_dec_ref(v_a_1648_);
lean_dec(v_a_1647_);
lean_dec_ref(v_a_1646_);
lean_dec(v_a_1645_);
lean_dec(v_a_1644_);
lean_dec_ref(v_a_1643_);
return v_res_1655_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg(lean_object* v_n_1661_, lean_object* v_a_1662_){
_start:
{
lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v_typeAnalysis_1667_; lean_object* v_interestingStructures_1668_; lean_object* v_uninteresting_1669_; uint8_t v___x_1670_; 
v___x_1664_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1665_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1666_ = lean_st_ref_get(v_a_1662_);
v_typeAnalysis_1667_ = lean_ctor_get(v___x_1666_, 1);
lean_inc_ref(v_typeAnalysis_1667_);
lean_dec(v___x_1666_);
v_interestingStructures_1668_ = lean_ctor_get(v_typeAnalysis_1667_, 0);
lean_inc_ref(v_interestingStructures_1668_);
v_uninteresting_1669_ = lean_ctor_get(v_typeAnalysis_1667_, 3);
lean_inc_ref(v_uninteresting_1669_);
lean_dec_ref(v_typeAnalysis_1667_);
lean_inc(v_n_1661_);
v___x_1670_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1664_, v___x_1665_, v_uninteresting_1669_, v_n_1661_);
lean_dec_ref(v_uninteresting_1669_);
if (v___x_1670_ == 0)
{
uint8_t v___x_1671_; 
v___x_1671_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1664_, v___x_1665_, v_interestingStructures_1668_, v_n_1661_);
lean_dec_ref(v_interestingStructures_1668_);
if (v___x_1671_ == 0)
{
lean_object* v___x_1672_; uint8_t v_tag_1673_; 
v___x_1672_ = lean_box(0);
v_tag_1673_ = 0;
struct lean_results_1 _res = {v___x_1672_, v_tag_1673_};
return _res;
}
else
{
lean_object* v___x_1674_; lean_object* v___x_1675_; uint8_t v_tag_1676_; 
v___x_1674_ = lean_box(v___x_1671_);
v___x_1675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1675_, 0, v___x_1674_);
v_tag_1676_ = 0;
struct lean_results_1 _res = {v___x_1675_, v_tag_1676_};
return _res;
}
}
else
{
lean_object* v___x_1677_; uint8_t v_tag_1678_; 
lean_dec_ref(v_interestingStructures_1668_);
lean_dec(v_n_1661_);
v___x_1677_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__2));
v_tag_1678_ = 0;
struct lean_results_1 _res = {v___x_1677_, v_tag_1678_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___boxed(lean_object* v_n_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_){
_start:
{
lean_object* v_res_1682_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg(v_n_1679_, v_a_1680_);
v_res_1682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1682_, 0, _res.v0);
}
lean_dec(v_a_1680_);
return v_res_1682_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure(lean_object* v_n_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_){
_start:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v_typeAnalysis_1699_; lean_object* v_interestingStructures_1700_; lean_object* v_uninteresting_1701_; uint8_t v___x_1702_; 
v___x_1696_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1697_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1698_ = lean_st_ref_get(v_a_1685_);
v_typeAnalysis_1699_ = lean_ctor_get(v___x_1698_, 1);
lean_inc_ref(v_typeAnalysis_1699_);
lean_dec(v___x_1698_);
v_interestingStructures_1700_ = lean_ctor_get(v_typeAnalysis_1699_, 0);
lean_inc_ref(v_interestingStructures_1700_);
v_uninteresting_1701_ = lean_ctor_get(v_typeAnalysis_1699_, 3);
lean_inc_ref(v_uninteresting_1701_);
lean_dec_ref(v_typeAnalysis_1699_);
lean_inc(v_n_1683_);
v___x_1702_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1696_, v___x_1697_, v_uninteresting_1701_, v_n_1683_);
lean_dec_ref(v_uninteresting_1701_);
if (v___x_1702_ == 0)
{
uint8_t v___x_1703_; 
v___x_1703_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1696_, v___x_1697_, v_interestingStructures_1700_, v_n_1683_);
lean_dec_ref(v_interestingStructures_1700_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1704_; uint8_t v_tag_1705_; 
v___x_1704_ = lean_box(0);
v_tag_1705_ = 0;
struct lean_results_1 _res = {v___x_1704_, v_tag_1705_};
return _res;
}
else
{
lean_object* v___x_1706_; lean_object* v___x_1707_; uint8_t v_tag_1708_; 
v___x_1706_ = lean_box(v___x_1703_);
v___x_1707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1706_);
v_tag_1708_ = 0;
struct lean_results_1 _res = {v___x_1707_, v_tag_1708_};
return _res;
}
}
else
{
lean_object* v___x_1709_; uint8_t v_tag_1710_; 
lean_dec_ref(v_interestingStructures_1700_);
lean_dec(v_n_1683_);
v___x_1709_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__2));
v_tag_1710_ = 0;
struct lean_results_1 _res = {v___x_1709_, v_tag_1710_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___boxed(lean_object* v_n_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_){
_start:
{
lean_object* v_res_1724_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure(v_n_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_);
v_res_1724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1724_, 0, _res.v0);
}
lean_dec(v_a_1722_);
lean_dec_ref(v_a_1721_);
lean_dec(v_a_1720_);
lean_dec_ref(v_a_1719_);
lean_dec(v_a_1718_);
lean_dec_ref(v_a_1717_);
lean_dec(v_a_1716_);
lean_dec_ref(v_a_1715_);
lean_dec(v_a_1714_);
lean_dec(v_a_1713_);
lean_dec_ref(v_a_1712_);
return v_res_1724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___redArg(lean_object* v_f_1725_, lean_object* v_a_1726_){
_start:
{
lean_object* v___x_1728_; lean_object* v_caches_1729_; lean_object* v_typeAnalysis_1730_; lean_object* v_target_1731_; lean_object* v_hypotheses_1732_; uint8_t v_didChange_1733_; lean_object* v_eprBvProblem_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1745_; 
v___x_1728_ = lean_st_ref_take(v_a_1726_);
v_caches_1729_ = lean_ctor_get(v___x_1728_, 0);
v_typeAnalysis_1730_ = lean_ctor_get(v___x_1728_, 1);
v_target_1731_ = lean_ctor_get(v___x_1728_, 2);
v_hypotheses_1732_ = lean_ctor_get(v___x_1728_, 3);
v_didChange_1733_ = lean_ctor_get_uint8(v___x_1728_, sizeof(void*)*5);
v_eprBvProblem_1734_ = lean_ctor_get(v___x_1728_, 4);
v_isSharedCheck_1745_ = !lean_is_exclusive(v___x_1728_);
if (v_isSharedCheck_1745_ == 0)
{
v___x_1736_ = v___x_1728_;
v_isShared_1737_ = v_isSharedCheck_1745_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_eprBvProblem_1734_);
lean_inc(v_hypotheses_1732_);
lean_inc(v_target_1731_);
lean_inc(v_typeAnalysis_1730_);
lean_inc(v_caches_1729_);
lean_dec(v___x_1728_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1745_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1741_; 
v___x_1738_ = lean_box(0);
v___x_1739_ = lean_apply_1(v_f_1725_, v_typeAnalysis_1730_);
if (v_isShared_1737_ == 0)
{
lean_ctor_set(v___x_1736_, 1, v___x_1739_);
v___x_1741_ = v___x_1736_;
goto v_reusejp_1740_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v_caches_1729_);
lean_ctor_set(v_reuseFailAlloc_1744_, 1, v___x_1739_);
lean_ctor_set(v_reuseFailAlloc_1744_, 2, v_target_1731_);
lean_ctor_set(v_reuseFailAlloc_1744_, 3, v_hypotheses_1732_);
lean_ctor_set(v_reuseFailAlloc_1744_, 4, v_eprBvProblem_1734_);
lean_ctor_set_uint8(v_reuseFailAlloc_1744_, sizeof(void*)*5, v_didChange_1733_);
v___x_1741_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1740_;
}
v_reusejp_1740_:
{
lean_object* v___x_1742_; uint8_t v_tag_1743_; 
v___x_1742_ = lean_st_ref_put(v_a_1726_, v___x_1741_);
v_tag_1743_ = 0;
struct lean_results_1 _res = {v___x_1738_, v_tag_1743_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___redArg___boxed(lean_object* v_f_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_){
_start:
{
lean_object* v_res_1749_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___redArg(v_f_1746_, v_a_1747_);
v_res_1749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1749_, 0, _res.v0);
}
lean_dec(v_a_1747_);
return v_res_1749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis(lean_object* v_f_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_){
_start:
{
lean_object* v___x_1763_; lean_object* v_caches_1764_; lean_object* v_typeAnalysis_1765_; lean_object* v_target_1766_; lean_object* v_hypotheses_1767_; uint8_t v_didChange_1768_; lean_object* v_eprBvProblem_1769_; lean_object* v___x_1771_; uint8_t v_isShared_1772_; uint8_t v_isSharedCheck_1780_; 
v___x_1763_ = lean_st_ref_take(v_a_1752_);
v_caches_1764_ = lean_ctor_get(v___x_1763_, 0);
v_typeAnalysis_1765_ = lean_ctor_get(v___x_1763_, 1);
v_target_1766_ = lean_ctor_get(v___x_1763_, 2);
v_hypotheses_1767_ = lean_ctor_get(v___x_1763_, 3);
v_didChange_1768_ = lean_ctor_get_uint8(v___x_1763_, sizeof(void*)*5);
v_eprBvProblem_1769_ = lean_ctor_get(v___x_1763_, 4);
v_isSharedCheck_1780_ = !lean_is_exclusive(v___x_1763_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1771_ = v___x_1763_;
v_isShared_1772_ = v_isSharedCheck_1780_;
goto v_resetjp_1770_;
}
else
{
lean_inc(v_eprBvProblem_1769_);
lean_inc(v_hypotheses_1767_);
lean_inc(v_target_1766_);
lean_inc(v_typeAnalysis_1765_);
lean_inc(v_caches_1764_);
lean_dec(v___x_1763_);
v___x_1771_ = lean_box(0);
v_isShared_1772_ = v_isSharedCheck_1780_;
goto v_resetjp_1770_;
}
v_resetjp_1770_:
{
lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1776_; 
v___x_1773_ = lean_box(0);
v___x_1774_ = lean_apply_1(v_f_1750_, v_typeAnalysis_1765_);
if (v_isShared_1772_ == 0)
{
lean_ctor_set(v___x_1771_, 1, v___x_1774_);
v___x_1776_ = v___x_1771_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v_caches_1764_);
lean_ctor_set(v_reuseFailAlloc_1779_, 1, v___x_1774_);
lean_ctor_set(v_reuseFailAlloc_1779_, 2, v_target_1766_);
lean_ctor_set(v_reuseFailAlloc_1779_, 3, v_hypotheses_1767_);
lean_ctor_set(v_reuseFailAlloc_1779_, 4, v_eprBvProblem_1769_);
lean_ctor_set_uint8(v_reuseFailAlloc_1779_, sizeof(void*)*5, v_didChange_1768_);
v___x_1776_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
lean_object* v___x_1777_; uint8_t v_tag_1778_; 
v___x_1777_ = lean_st_ref_put(v_a_1752_, v___x_1776_);
v_tag_1778_ = 0;
struct lean_results_1 _res = {v___x_1773_, v_tag_1778_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___boxed(lean_object* v_f_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_){
_start:
{
lean_object* v_res_1794_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis(v_f_1781_, v_a_1782_, v_a_1783_, v_a_1784_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v_res_1794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1794_, 0, _res.v0);
}
lean_dec(v_a_1792_);
lean_dec_ref(v_a_1791_);
lean_dec(v_a_1790_);
lean_dec_ref(v_a_1789_);
lean_dec(v_a_1788_);
lean_dec_ref(v_a_1787_);
lean_dec(v_a_1786_);
lean_dec_ref(v_a_1785_);
lean_dec(v_a_1784_);
lean_dec(v_a_1783_);
lean_dec_ref(v_a_1782_);
return v_res_1794_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___redArg(lean_object* v_n_1795_, lean_object* v_a_1796_){
_start:
{
lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v_typeAnalysis_1801_; lean_object* v_caches_1802_; lean_object* v_target_1803_; lean_object* v_hypotheses_1804_; uint8_t v_didChange_1805_; lean_object* v_eprBvProblem_1806_; lean_object* v___x_1808_; uint8_t v_isShared_1809_; uint8_t v_isSharedCheck_1828_; 
v___x_1798_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1799_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1800_ = lean_st_ref_take(v_a_1796_);
v_typeAnalysis_1801_ = lean_ctor_get(v___x_1800_, 1);
v_caches_1802_ = lean_ctor_get(v___x_1800_, 0);
v_target_1803_ = lean_ctor_get(v___x_1800_, 2);
v_hypotheses_1804_ = lean_ctor_get(v___x_1800_, 3);
v_didChange_1805_ = lean_ctor_get_uint8(v___x_1800_, sizeof(void*)*5);
v_eprBvProblem_1806_ = lean_ctor_get(v___x_1800_, 4);
v_isSharedCheck_1828_ = !lean_is_exclusive(v___x_1800_);
if (v_isSharedCheck_1828_ == 0)
{
v___x_1808_ = v___x_1800_;
v_isShared_1809_ = v_isSharedCheck_1828_;
goto v_resetjp_1807_;
}
else
{
lean_inc(v_eprBvProblem_1806_);
lean_inc(v_hypotheses_1804_);
lean_inc(v_target_1803_);
lean_inc(v_typeAnalysis_1801_);
lean_inc(v_caches_1802_);
lean_dec(v___x_1800_);
v___x_1808_ = lean_box(0);
v_isShared_1809_ = v_isSharedCheck_1828_;
goto v_resetjp_1807_;
}
v_resetjp_1807_:
{
lean_object* v_interestingStructures_1810_; lean_object* v_interestingEnums_1811_; lean_object* v_interestingMatchers_1812_; lean_object* v_uninteresting_1813_; lean_object* v___x_1815_; uint8_t v_isShared_1816_; uint8_t v_isSharedCheck_1827_; 
v_interestingStructures_1810_ = lean_ctor_get(v_typeAnalysis_1801_, 0);
v_interestingEnums_1811_ = lean_ctor_get(v_typeAnalysis_1801_, 1);
v_interestingMatchers_1812_ = lean_ctor_get(v_typeAnalysis_1801_, 2);
v_uninteresting_1813_ = lean_ctor_get(v_typeAnalysis_1801_, 3);
v_isSharedCheck_1827_ = !lean_is_exclusive(v_typeAnalysis_1801_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1815_ = v_typeAnalysis_1801_;
v_isShared_1816_ = v_isSharedCheck_1827_;
goto v_resetjp_1814_;
}
else
{
lean_inc(v_uninteresting_1813_);
lean_inc(v_interestingMatchers_1812_);
lean_inc(v_interestingEnums_1811_);
lean_inc(v_interestingStructures_1810_);
lean_dec(v_typeAnalysis_1801_);
v___x_1815_ = lean_box(0);
v_isShared_1816_ = v_isSharedCheck_1827_;
goto v_resetjp_1814_;
}
v_resetjp_1814_:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1820_; 
v___x_1817_ = lean_box(0);
v___x_1818_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1798_, v___x_1799_, v_interestingStructures_1810_, v_n_1795_, v___x_1817_);
if (v_isShared_1816_ == 0)
{
lean_ctor_set(v___x_1815_, 0, v___x_1818_);
v___x_1820_ = v___x_1815_;
goto v_reusejp_1819_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v___x_1818_);
lean_ctor_set(v_reuseFailAlloc_1826_, 1, v_interestingEnums_1811_);
lean_ctor_set(v_reuseFailAlloc_1826_, 2, v_interestingMatchers_1812_);
lean_ctor_set(v_reuseFailAlloc_1826_, 3, v_uninteresting_1813_);
v___x_1820_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1819_;
}
v_reusejp_1819_:
{
lean_object* v___x_1822_; 
if (v_isShared_1809_ == 0)
{
lean_ctor_set(v___x_1808_, 1, v___x_1820_);
v___x_1822_ = v___x_1808_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v_caches_1802_);
lean_ctor_set(v_reuseFailAlloc_1825_, 1, v___x_1820_);
lean_ctor_set(v_reuseFailAlloc_1825_, 2, v_target_1803_);
lean_ctor_set(v_reuseFailAlloc_1825_, 3, v_hypotheses_1804_);
lean_ctor_set(v_reuseFailAlloc_1825_, 4, v_eprBvProblem_1806_);
lean_ctor_set_uint8(v_reuseFailAlloc_1825_, sizeof(void*)*5, v_didChange_1805_);
v___x_1822_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
lean_object* v___x_1823_; uint8_t v_tag_1824_; 
v___x_1823_ = lean_st_ref_put(v_a_1796_, v___x_1822_);
v_tag_1824_ = 0;
struct lean_results_1 _res = {v___x_1817_, v_tag_1824_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___redArg___boxed(lean_object* v_n_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_){
_start:
{
lean_object* v_res_1832_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___redArg(v_n_1829_, v_a_1830_);
v_res_1832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1832_, 0, _res.v0);
}
lean_dec(v_a_1830_);
return v_res_1832_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure(lean_object* v_n_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_){
_start:
{
lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v_typeAnalysis_1849_; lean_object* v_caches_1850_; lean_object* v_target_1851_; lean_object* v_hypotheses_1852_; uint8_t v_didChange_1853_; lean_object* v_eprBvProblem_1854_; lean_object* v___x_1856_; uint8_t v_isShared_1857_; uint8_t v_isSharedCheck_1876_; 
v___x_1846_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1847_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1848_ = lean_st_ref_take(v_a_1835_);
v_typeAnalysis_1849_ = lean_ctor_get(v___x_1848_, 1);
v_caches_1850_ = lean_ctor_get(v___x_1848_, 0);
v_target_1851_ = lean_ctor_get(v___x_1848_, 2);
v_hypotheses_1852_ = lean_ctor_get(v___x_1848_, 3);
v_didChange_1853_ = lean_ctor_get_uint8(v___x_1848_, sizeof(void*)*5);
v_eprBvProblem_1854_ = lean_ctor_get(v___x_1848_, 4);
v_isSharedCheck_1876_ = !lean_is_exclusive(v___x_1848_);
if (v_isSharedCheck_1876_ == 0)
{
v___x_1856_ = v___x_1848_;
v_isShared_1857_ = v_isSharedCheck_1876_;
goto v_resetjp_1855_;
}
else
{
lean_inc(v_eprBvProblem_1854_);
lean_inc(v_hypotheses_1852_);
lean_inc(v_target_1851_);
lean_inc(v_typeAnalysis_1849_);
lean_inc(v_caches_1850_);
lean_dec(v___x_1848_);
v___x_1856_ = lean_box(0);
v_isShared_1857_ = v_isSharedCheck_1876_;
goto v_resetjp_1855_;
}
v_resetjp_1855_:
{
lean_object* v_interestingStructures_1858_; lean_object* v_interestingEnums_1859_; lean_object* v_interestingMatchers_1860_; lean_object* v_uninteresting_1861_; lean_object* v___x_1863_; uint8_t v_isShared_1864_; uint8_t v_isSharedCheck_1875_; 
v_interestingStructures_1858_ = lean_ctor_get(v_typeAnalysis_1849_, 0);
v_interestingEnums_1859_ = lean_ctor_get(v_typeAnalysis_1849_, 1);
v_interestingMatchers_1860_ = lean_ctor_get(v_typeAnalysis_1849_, 2);
v_uninteresting_1861_ = lean_ctor_get(v_typeAnalysis_1849_, 3);
v_isSharedCheck_1875_ = !lean_is_exclusive(v_typeAnalysis_1849_);
if (v_isSharedCheck_1875_ == 0)
{
v___x_1863_ = v_typeAnalysis_1849_;
v_isShared_1864_ = v_isSharedCheck_1875_;
goto v_resetjp_1862_;
}
else
{
lean_inc(v_uninteresting_1861_);
lean_inc(v_interestingMatchers_1860_);
lean_inc(v_interestingEnums_1859_);
lean_inc(v_interestingStructures_1858_);
lean_dec(v_typeAnalysis_1849_);
v___x_1863_ = lean_box(0);
v_isShared_1864_ = v_isSharedCheck_1875_;
goto v_resetjp_1862_;
}
v_resetjp_1862_:
{
lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1868_; 
v___x_1865_ = lean_box(0);
v___x_1866_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1846_, v___x_1847_, v_interestingStructures_1858_, v_n_1833_, v___x_1865_);
if (v_isShared_1864_ == 0)
{
lean_ctor_set(v___x_1863_, 0, v___x_1866_);
v___x_1868_ = v___x_1863_;
goto v_reusejp_1867_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v___x_1866_);
lean_ctor_set(v_reuseFailAlloc_1874_, 1, v_interestingEnums_1859_);
lean_ctor_set(v_reuseFailAlloc_1874_, 2, v_interestingMatchers_1860_);
lean_ctor_set(v_reuseFailAlloc_1874_, 3, v_uninteresting_1861_);
v___x_1868_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1867_;
}
v_reusejp_1867_:
{
lean_object* v___x_1870_; 
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 1, v___x_1868_);
v___x_1870_ = v___x_1856_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v_caches_1850_);
lean_ctor_set(v_reuseFailAlloc_1873_, 1, v___x_1868_);
lean_ctor_set(v_reuseFailAlloc_1873_, 2, v_target_1851_);
lean_ctor_set(v_reuseFailAlloc_1873_, 3, v_hypotheses_1852_);
lean_ctor_set(v_reuseFailAlloc_1873_, 4, v_eprBvProblem_1854_);
lean_ctor_set_uint8(v_reuseFailAlloc_1873_, sizeof(void*)*5, v_didChange_1853_);
v___x_1870_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
lean_object* v___x_1871_; uint8_t v_tag_1872_; 
v___x_1871_ = lean_st_ref_put(v_a_1835_, v___x_1870_);
v_tag_1872_ = 0;
struct lean_results_1 _res = {v___x_1865_, v_tag_1872_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___boxed(lean_object* v_n_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_){
_start:
{
lean_object* v_res_1890_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure(v_n_1877_, v_a_1878_, v_a_1879_, v_a_1880_, v_a_1881_, v_a_1882_, v_a_1883_, v_a_1884_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_);
v_res_1890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1890_, 0, _res.v0);
}
lean_dec(v_a_1888_);
lean_dec_ref(v_a_1887_);
lean_dec(v_a_1886_);
lean_dec_ref(v_a_1885_);
lean_dec(v_a_1884_);
lean_dec_ref(v_a_1883_);
lean_dec(v_a_1882_);
lean_dec_ref(v_a_1881_);
lean_dec(v_a_1880_);
lean_dec(v_a_1879_);
lean_dec_ref(v_a_1878_);
return v_res_1890_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___redArg(lean_object* v_n_1891_, lean_object* v_a_1892_){
_start:
{
lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v_typeAnalysis_1897_; lean_object* v_caches_1898_; lean_object* v_target_1899_; lean_object* v_hypotheses_1900_; uint8_t v_didChange_1901_; lean_object* v_eprBvProblem_1902_; lean_object* v___x_1904_; uint8_t v_isShared_1905_; uint8_t v_isSharedCheck_1924_; 
v___x_1894_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1895_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1896_ = lean_st_ref_take(v_a_1892_);
v_typeAnalysis_1897_ = lean_ctor_get(v___x_1896_, 1);
v_caches_1898_ = lean_ctor_get(v___x_1896_, 0);
v_target_1899_ = lean_ctor_get(v___x_1896_, 2);
v_hypotheses_1900_ = lean_ctor_get(v___x_1896_, 3);
v_didChange_1901_ = lean_ctor_get_uint8(v___x_1896_, sizeof(void*)*5);
v_eprBvProblem_1902_ = lean_ctor_get(v___x_1896_, 4);
v_isSharedCheck_1924_ = !lean_is_exclusive(v___x_1896_);
if (v_isSharedCheck_1924_ == 0)
{
v___x_1904_ = v___x_1896_;
v_isShared_1905_ = v_isSharedCheck_1924_;
goto v_resetjp_1903_;
}
else
{
lean_inc(v_eprBvProblem_1902_);
lean_inc(v_hypotheses_1900_);
lean_inc(v_target_1899_);
lean_inc(v_typeAnalysis_1897_);
lean_inc(v_caches_1898_);
lean_dec(v___x_1896_);
v___x_1904_ = lean_box(0);
v_isShared_1905_ = v_isSharedCheck_1924_;
goto v_resetjp_1903_;
}
v_resetjp_1903_:
{
lean_object* v_interestingStructures_1906_; lean_object* v_interestingEnums_1907_; lean_object* v_interestingMatchers_1908_; lean_object* v_uninteresting_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1923_; 
v_interestingStructures_1906_ = lean_ctor_get(v_typeAnalysis_1897_, 0);
v_interestingEnums_1907_ = lean_ctor_get(v_typeAnalysis_1897_, 1);
v_interestingMatchers_1908_ = lean_ctor_get(v_typeAnalysis_1897_, 2);
v_uninteresting_1909_ = lean_ctor_get(v_typeAnalysis_1897_, 3);
v_isSharedCheck_1923_ = !lean_is_exclusive(v_typeAnalysis_1897_);
if (v_isSharedCheck_1923_ == 0)
{
v___x_1911_ = v_typeAnalysis_1897_;
v_isShared_1912_ = v_isSharedCheck_1923_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_uninteresting_1909_);
lean_inc(v_interestingMatchers_1908_);
lean_inc(v_interestingEnums_1907_);
lean_inc(v_interestingStructures_1906_);
lean_dec(v_typeAnalysis_1897_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1923_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1916_; 
v___x_1913_ = lean_box(0);
v___x_1914_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1894_, v___x_1895_, v_interestingEnums_1907_, v_n_1891_, v___x_1913_);
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 1, v___x_1914_);
v___x_1916_ = v___x_1911_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_interestingStructures_1906_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v___x_1914_);
lean_ctor_set(v_reuseFailAlloc_1922_, 2, v_interestingMatchers_1908_);
lean_ctor_set(v_reuseFailAlloc_1922_, 3, v_uninteresting_1909_);
v___x_1916_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
lean_object* v___x_1918_; 
if (v_isShared_1905_ == 0)
{
lean_ctor_set(v___x_1904_, 1, v___x_1916_);
v___x_1918_ = v___x_1904_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v_caches_1898_);
lean_ctor_set(v_reuseFailAlloc_1921_, 1, v___x_1916_);
lean_ctor_set(v_reuseFailAlloc_1921_, 2, v_target_1899_);
lean_ctor_set(v_reuseFailAlloc_1921_, 3, v_hypotheses_1900_);
lean_ctor_set(v_reuseFailAlloc_1921_, 4, v_eprBvProblem_1902_);
lean_ctor_set_uint8(v_reuseFailAlloc_1921_, sizeof(void*)*5, v_didChange_1901_);
v___x_1918_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
lean_object* v___x_1919_; uint8_t v_tag_1920_; 
v___x_1919_ = lean_st_ref_put(v_a_1892_, v___x_1918_);
v_tag_1920_ = 0;
struct lean_results_1 _res = {v___x_1913_, v_tag_1920_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___redArg___boxed(lean_object* v_n_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_){
_start:
{
lean_object* v_res_1928_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___redArg(v_n_1925_, v_a_1926_);
v_res_1928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1928_, 0, _res.v0);
}
lean_dec(v_a_1926_);
return v_res_1928_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum(lean_object* v_n_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_, lean_object* v_a_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_){
_start:
{
lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v_typeAnalysis_1945_; lean_object* v_caches_1946_; lean_object* v_target_1947_; lean_object* v_hypotheses_1948_; uint8_t v_didChange_1949_; lean_object* v_eprBvProblem_1950_; lean_object* v___x_1952_; uint8_t v_isShared_1953_; uint8_t v_isSharedCheck_1972_; 
v___x_1942_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1943_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1944_ = lean_st_ref_take(v_a_1931_);
v_typeAnalysis_1945_ = lean_ctor_get(v___x_1944_, 1);
v_caches_1946_ = lean_ctor_get(v___x_1944_, 0);
v_target_1947_ = lean_ctor_get(v___x_1944_, 2);
v_hypotheses_1948_ = lean_ctor_get(v___x_1944_, 3);
v_didChange_1949_ = lean_ctor_get_uint8(v___x_1944_, sizeof(void*)*5);
v_eprBvProblem_1950_ = lean_ctor_get(v___x_1944_, 4);
v_isSharedCheck_1972_ = !lean_is_exclusive(v___x_1944_);
if (v_isSharedCheck_1972_ == 0)
{
v___x_1952_ = v___x_1944_;
v_isShared_1953_ = v_isSharedCheck_1972_;
goto v_resetjp_1951_;
}
else
{
lean_inc(v_eprBvProblem_1950_);
lean_inc(v_hypotheses_1948_);
lean_inc(v_target_1947_);
lean_inc(v_typeAnalysis_1945_);
lean_inc(v_caches_1946_);
lean_dec(v___x_1944_);
v___x_1952_ = lean_box(0);
v_isShared_1953_ = v_isSharedCheck_1972_;
goto v_resetjp_1951_;
}
v_resetjp_1951_:
{
lean_object* v_interestingStructures_1954_; lean_object* v_interestingEnums_1955_; lean_object* v_interestingMatchers_1956_; lean_object* v_uninteresting_1957_; lean_object* v___x_1959_; uint8_t v_isShared_1960_; uint8_t v_isSharedCheck_1971_; 
v_interestingStructures_1954_ = lean_ctor_get(v_typeAnalysis_1945_, 0);
v_interestingEnums_1955_ = lean_ctor_get(v_typeAnalysis_1945_, 1);
v_interestingMatchers_1956_ = lean_ctor_get(v_typeAnalysis_1945_, 2);
v_uninteresting_1957_ = lean_ctor_get(v_typeAnalysis_1945_, 3);
v_isSharedCheck_1971_ = !lean_is_exclusive(v_typeAnalysis_1945_);
if (v_isSharedCheck_1971_ == 0)
{
v___x_1959_ = v_typeAnalysis_1945_;
v_isShared_1960_ = v_isSharedCheck_1971_;
goto v_resetjp_1958_;
}
else
{
lean_inc(v_uninteresting_1957_);
lean_inc(v_interestingMatchers_1956_);
lean_inc(v_interestingEnums_1955_);
lean_inc(v_interestingStructures_1954_);
lean_dec(v_typeAnalysis_1945_);
v___x_1959_ = lean_box(0);
v_isShared_1960_ = v_isSharedCheck_1971_;
goto v_resetjp_1958_;
}
v_resetjp_1958_:
{
lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1964_; 
v___x_1961_ = lean_box(0);
v___x_1962_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1942_, v___x_1943_, v_interestingEnums_1955_, v_n_1929_, v___x_1961_);
if (v_isShared_1960_ == 0)
{
lean_ctor_set(v___x_1959_, 1, v___x_1962_);
v___x_1964_ = v___x_1959_;
goto v_reusejp_1963_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v_interestingStructures_1954_);
lean_ctor_set(v_reuseFailAlloc_1970_, 1, v___x_1962_);
lean_ctor_set(v_reuseFailAlloc_1970_, 2, v_interestingMatchers_1956_);
lean_ctor_set(v_reuseFailAlloc_1970_, 3, v_uninteresting_1957_);
v___x_1964_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1963_;
}
v_reusejp_1963_:
{
lean_object* v___x_1966_; 
if (v_isShared_1953_ == 0)
{
lean_ctor_set(v___x_1952_, 1, v___x_1964_);
v___x_1966_ = v___x_1952_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1969_; 
v_reuseFailAlloc_1969_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1969_, 0, v_caches_1946_);
lean_ctor_set(v_reuseFailAlloc_1969_, 1, v___x_1964_);
lean_ctor_set(v_reuseFailAlloc_1969_, 2, v_target_1947_);
lean_ctor_set(v_reuseFailAlloc_1969_, 3, v_hypotheses_1948_);
lean_ctor_set(v_reuseFailAlloc_1969_, 4, v_eprBvProblem_1950_);
lean_ctor_set_uint8(v_reuseFailAlloc_1969_, sizeof(void*)*5, v_didChange_1949_);
v___x_1966_ = v_reuseFailAlloc_1969_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
lean_object* v___x_1967_; uint8_t v_tag_1968_; 
v___x_1967_ = lean_st_ref_put(v_a_1931_, v___x_1966_);
v_tag_1968_ = 0;
struct lean_results_1 _res = {v___x_1961_, v_tag_1968_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___boxed(lean_object* v_n_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_){
_start:
{
lean_object* v_res_1986_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum(v_n_1973_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_);
v_res_1986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1986_, 0, _res.v0);
}
lean_dec(v_a_1984_);
lean_dec_ref(v_a_1983_);
lean_dec(v_a_1982_);
lean_dec_ref(v_a_1981_);
lean_dec(v_a_1980_);
lean_dec_ref(v_a_1979_);
lean_dec(v_a_1978_);
lean_dec_ref(v_a_1977_);
lean_dec(v_a_1976_);
lean_dec(v_a_1975_);
lean_dec_ref(v_a_1974_);
return v_res_1986_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___redArg(lean_object* v_n_1987_, lean_object* v_k_1988_, lean_object* v_a_1989_){
_start:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v_typeAnalysis_1994_; lean_object* v_caches_1995_; lean_object* v_target_1996_; lean_object* v_hypotheses_1997_; uint8_t v_didChange_1998_; lean_object* v_eprBvProblem_1999_; lean_object* v___x_2001_; uint8_t v_isShared_2002_; uint8_t v_isSharedCheck_2021_; 
v___x_1991_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1992_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1993_ = lean_st_ref_take(v_a_1989_);
v_typeAnalysis_1994_ = lean_ctor_get(v___x_1993_, 1);
v_caches_1995_ = lean_ctor_get(v___x_1993_, 0);
v_target_1996_ = lean_ctor_get(v___x_1993_, 2);
v_hypotheses_1997_ = lean_ctor_get(v___x_1993_, 3);
v_didChange_1998_ = lean_ctor_get_uint8(v___x_1993_, sizeof(void*)*5);
v_eprBvProblem_1999_ = lean_ctor_get(v___x_1993_, 4);
v_isSharedCheck_2021_ = !lean_is_exclusive(v___x_1993_);
if (v_isSharedCheck_2021_ == 0)
{
v___x_2001_ = v___x_1993_;
v_isShared_2002_ = v_isSharedCheck_2021_;
goto v_resetjp_2000_;
}
else
{
lean_inc(v_eprBvProblem_1999_);
lean_inc(v_hypotheses_1997_);
lean_inc(v_target_1996_);
lean_inc(v_typeAnalysis_1994_);
lean_inc(v_caches_1995_);
lean_dec(v___x_1993_);
v___x_2001_ = lean_box(0);
v_isShared_2002_ = v_isSharedCheck_2021_;
goto v_resetjp_2000_;
}
v_resetjp_2000_:
{
lean_object* v_interestingStructures_2003_; lean_object* v_interestingEnums_2004_; lean_object* v_interestingMatchers_2005_; lean_object* v_uninteresting_2006_; lean_object* v___x_2008_; uint8_t v_isShared_2009_; uint8_t v_isSharedCheck_2020_; 
v_interestingStructures_2003_ = lean_ctor_get(v_typeAnalysis_1994_, 0);
v_interestingEnums_2004_ = lean_ctor_get(v_typeAnalysis_1994_, 1);
v_interestingMatchers_2005_ = lean_ctor_get(v_typeAnalysis_1994_, 2);
v_uninteresting_2006_ = lean_ctor_get(v_typeAnalysis_1994_, 3);
v_isSharedCheck_2020_ = !lean_is_exclusive(v_typeAnalysis_1994_);
if (v_isSharedCheck_2020_ == 0)
{
v___x_2008_ = v_typeAnalysis_1994_;
v_isShared_2009_ = v_isSharedCheck_2020_;
goto v_resetjp_2007_;
}
else
{
lean_inc(v_uninteresting_2006_);
lean_inc(v_interestingMatchers_2005_);
lean_inc(v_interestingEnums_2004_);
lean_inc(v_interestingStructures_2003_);
lean_dec(v_typeAnalysis_1994_);
v___x_2008_ = lean_box(0);
v_isShared_2009_ = v_isSharedCheck_2020_;
goto v_resetjp_2007_;
}
v_resetjp_2007_:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2013_; 
v___x_2010_ = lean_box(0);
v___x_2011_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_1991_, v___x_1992_, v_interestingMatchers_2005_, v_n_1987_, v_k_1988_);
if (v_isShared_2009_ == 0)
{
lean_ctor_set(v___x_2008_, 2, v___x_2011_);
v___x_2013_ = v___x_2008_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2019_; 
v_reuseFailAlloc_2019_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2019_, 0, v_interestingStructures_2003_);
lean_ctor_set(v_reuseFailAlloc_2019_, 1, v_interestingEnums_2004_);
lean_ctor_set(v_reuseFailAlloc_2019_, 2, v___x_2011_);
lean_ctor_set(v_reuseFailAlloc_2019_, 3, v_uninteresting_2006_);
v___x_2013_ = v_reuseFailAlloc_2019_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
lean_object* v___x_2015_; 
if (v_isShared_2002_ == 0)
{
lean_ctor_set(v___x_2001_, 1, v___x_2013_);
v___x_2015_ = v___x_2001_;
goto v_reusejp_2014_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_caches_1995_);
lean_ctor_set(v_reuseFailAlloc_2018_, 1, v___x_2013_);
lean_ctor_set(v_reuseFailAlloc_2018_, 2, v_target_1996_);
lean_ctor_set(v_reuseFailAlloc_2018_, 3, v_hypotheses_1997_);
lean_ctor_set(v_reuseFailAlloc_2018_, 4, v_eprBvProblem_1999_);
lean_ctor_set_uint8(v_reuseFailAlloc_2018_, sizeof(void*)*5, v_didChange_1998_);
v___x_2015_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2014_;
}
v_reusejp_2014_:
{
lean_object* v___x_2016_; uint8_t v_tag_2017_; 
v___x_2016_ = lean_st_ref_put(v_a_1989_, v___x_2015_);
v_tag_2017_ = 0;
struct lean_results_1 _res = {v___x_2010_, v_tag_2017_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___redArg___boxed(lean_object* v_n_2022_, lean_object* v_k_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_){
_start:
{
lean_object* v_res_2026_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___redArg(v_n_2022_, v_k_2023_, v_a_2024_);
v_res_2026_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2026_, 0, _res.v0);
}
lean_dec(v_a_2024_);
return v_res_2026_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher(lean_object* v_n_2027_, lean_object* v_k_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_){
_start:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v_typeAnalysis_2044_; lean_object* v_caches_2045_; lean_object* v_target_2046_; lean_object* v_hypotheses_2047_; uint8_t v_didChange_2048_; lean_object* v_eprBvProblem_2049_; lean_object* v___x_2051_; uint8_t v_isShared_2052_; uint8_t v_isSharedCheck_2071_; 
v___x_2041_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_2042_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_2043_ = lean_st_ref_take(v_a_2030_);
v_typeAnalysis_2044_ = lean_ctor_get(v___x_2043_, 1);
v_caches_2045_ = lean_ctor_get(v___x_2043_, 0);
v_target_2046_ = lean_ctor_get(v___x_2043_, 2);
v_hypotheses_2047_ = lean_ctor_get(v___x_2043_, 3);
v_didChange_2048_ = lean_ctor_get_uint8(v___x_2043_, sizeof(void*)*5);
v_eprBvProblem_2049_ = lean_ctor_get(v___x_2043_, 4);
v_isSharedCheck_2071_ = !lean_is_exclusive(v___x_2043_);
if (v_isSharedCheck_2071_ == 0)
{
v___x_2051_ = v___x_2043_;
v_isShared_2052_ = v_isSharedCheck_2071_;
goto v_resetjp_2050_;
}
else
{
lean_inc(v_eprBvProblem_2049_);
lean_inc(v_hypotheses_2047_);
lean_inc(v_target_2046_);
lean_inc(v_typeAnalysis_2044_);
lean_inc(v_caches_2045_);
lean_dec(v___x_2043_);
v___x_2051_ = lean_box(0);
v_isShared_2052_ = v_isSharedCheck_2071_;
goto v_resetjp_2050_;
}
v_resetjp_2050_:
{
lean_object* v_interestingStructures_2053_; lean_object* v_interestingEnums_2054_; lean_object* v_interestingMatchers_2055_; lean_object* v_uninteresting_2056_; lean_object* v___x_2058_; uint8_t v_isShared_2059_; uint8_t v_isSharedCheck_2070_; 
v_interestingStructures_2053_ = lean_ctor_get(v_typeAnalysis_2044_, 0);
v_interestingEnums_2054_ = lean_ctor_get(v_typeAnalysis_2044_, 1);
v_interestingMatchers_2055_ = lean_ctor_get(v_typeAnalysis_2044_, 2);
v_uninteresting_2056_ = lean_ctor_get(v_typeAnalysis_2044_, 3);
v_isSharedCheck_2070_ = !lean_is_exclusive(v_typeAnalysis_2044_);
if (v_isSharedCheck_2070_ == 0)
{
v___x_2058_ = v_typeAnalysis_2044_;
v_isShared_2059_ = v_isSharedCheck_2070_;
goto v_resetjp_2057_;
}
else
{
lean_inc(v_uninteresting_2056_);
lean_inc(v_interestingMatchers_2055_);
lean_inc(v_interestingEnums_2054_);
lean_inc(v_interestingStructures_2053_);
lean_dec(v_typeAnalysis_2044_);
v___x_2058_ = lean_box(0);
v_isShared_2059_ = v_isSharedCheck_2070_;
goto v_resetjp_2057_;
}
v_resetjp_2057_:
{
lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2063_; 
v___x_2060_ = lean_box(0);
v___x_2061_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_2041_, v___x_2042_, v_interestingMatchers_2055_, v_n_2027_, v_k_2028_);
if (v_isShared_2059_ == 0)
{
lean_ctor_set(v___x_2058_, 2, v___x_2061_);
v___x_2063_ = v___x_2058_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v_interestingStructures_2053_);
lean_ctor_set(v_reuseFailAlloc_2069_, 1, v_interestingEnums_2054_);
lean_ctor_set(v_reuseFailAlloc_2069_, 2, v___x_2061_);
lean_ctor_set(v_reuseFailAlloc_2069_, 3, v_uninteresting_2056_);
v___x_2063_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
lean_object* v___x_2065_; 
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 1, v___x_2063_);
v___x_2065_ = v___x_2051_;
goto v_reusejp_2064_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v_caches_2045_);
lean_ctor_set(v_reuseFailAlloc_2068_, 1, v___x_2063_);
lean_ctor_set(v_reuseFailAlloc_2068_, 2, v_target_2046_);
lean_ctor_set(v_reuseFailAlloc_2068_, 3, v_hypotheses_2047_);
lean_ctor_set(v_reuseFailAlloc_2068_, 4, v_eprBvProblem_2049_);
lean_ctor_set_uint8(v_reuseFailAlloc_2068_, sizeof(void*)*5, v_didChange_2048_);
v___x_2065_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2064_;
}
v_reusejp_2064_:
{
lean_object* v___x_2066_; uint8_t v_tag_2067_; 
v___x_2066_ = lean_st_ref_put(v_a_2030_, v___x_2065_);
v_tag_2067_ = 0;
struct lean_results_1 _res = {v___x_2060_, v_tag_2067_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___boxed(lean_object* v_n_2072_, lean_object* v_k_2073_, lean_object* v_a_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_, lean_object* v_a_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_){
_start:
{
lean_object* v_res_2086_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher(v_n_2072_, v_k_2073_, v_a_2074_, v_a_2075_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_, v_a_2084_);
v_res_2086_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2086_, 0, _res.v0);
}
lean_dec(v_a_2084_);
lean_dec_ref(v_a_2083_);
lean_dec(v_a_2082_);
lean_dec_ref(v_a_2081_);
lean_dec(v_a_2080_);
lean_dec_ref(v_a_2079_);
lean_dec(v_a_2078_);
lean_dec_ref(v_a_2077_);
lean_dec(v_a_2076_);
lean_dec(v_a_2075_);
lean_dec_ref(v_a_2074_);
return v_res_2086_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___redArg(lean_object* v_n_2087_, lean_object* v_a_2088_){
_start:
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v_typeAnalysis_2093_; lean_object* v_caches_2094_; lean_object* v_target_2095_; lean_object* v_hypotheses_2096_; uint8_t v_didChange_2097_; lean_object* v_eprBvProblem_2098_; lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2120_; 
v___x_2090_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_2091_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_2092_ = lean_st_ref_take(v_a_2088_);
v_typeAnalysis_2093_ = lean_ctor_get(v___x_2092_, 1);
v_caches_2094_ = lean_ctor_get(v___x_2092_, 0);
v_target_2095_ = lean_ctor_get(v___x_2092_, 2);
v_hypotheses_2096_ = lean_ctor_get(v___x_2092_, 3);
v_didChange_2097_ = lean_ctor_get_uint8(v___x_2092_, sizeof(void*)*5);
v_eprBvProblem_2098_ = lean_ctor_get(v___x_2092_, 4);
v_isSharedCheck_2120_ = !lean_is_exclusive(v___x_2092_);
if (v_isSharedCheck_2120_ == 0)
{
v___x_2100_ = v___x_2092_;
v_isShared_2101_ = v_isSharedCheck_2120_;
goto v_resetjp_2099_;
}
else
{
lean_inc(v_eprBvProblem_2098_);
lean_inc(v_hypotheses_2096_);
lean_inc(v_target_2095_);
lean_inc(v_typeAnalysis_2093_);
lean_inc(v_caches_2094_);
lean_dec(v___x_2092_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2120_;
goto v_resetjp_2099_;
}
v_resetjp_2099_:
{
lean_object* v_interestingStructures_2102_; lean_object* v_interestingEnums_2103_; lean_object* v_interestingMatchers_2104_; lean_object* v_uninteresting_2105_; lean_object* v___x_2107_; uint8_t v_isShared_2108_; uint8_t v_isSharedCheck_2119_; 
v_interestingStructures_2102_ = lean_ctor_get(v_typeAnalysis_2093_, 0);
v_interestingEnums_2103_ = lean_ctor_get(v_typeAnalysis_2093_, 1);
v_interestingMatchers_2104_ = lean_ctor_get(v_typeAnalysis_2093_, 2);
v_uninteresting_2105_ = lean_ctor_get(v_typeAnalysis_2093_, 3);
v_isSharedCheck_2119_ = !lean_is_exclusive(v_typeAnalysis_2093_);
if (v_isSharedCheck_2119_ == 0)
{
v___x_2107_ = v_typeAnalysis_2093_;
v_isShared_2108_ = v_isSharedCheck_2119_;
goto v_resetjp_2106_;
}
else
{
lean_inc(v_uninteresting_2105_);
lean_inc(v_interestingMatchers_2104_);
lean_inc(v_interestingEnums_2103_);
lean_inc(v_interestingStructures_2102_);
lean_dec(v_typeAnalysis_2093_);
v___x_2107_ = lean_box(0);
v_isShared_2108_ = v_isSharedCheck_2119_;
goto v_resetjp_2106_;
}
v_resetjp_2106_:
{
lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2112_; 
v___x_2109_ = lean_box(0);
v___x_2110_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_2090_, v___x_2091_, v_uninteresting_2105_, v_n_2087_, v___x_2109_);
if (v_isShared_2108_ == 0)
{
lean_ctor_set(v___x_2107_, 3, v___x_2110_);
v___x_2112_ = v___x_2107_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2118_; 
v_reuseFailAlloc_2118_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2118_, 0, v_interestingStructures_2102_);
lean_ctor_set(v_reuseFailAlloc_2118_, 1, v_interestingEnums_2103_);
lean_ctor_set(v_reuseFailAlloc_2118_, 2, v_interestingMatchers_2104_);
lean_ctor_set(v_reuseFailAlloc_2118_, 3, v___x_2110_);
v___x_2112_ = v_reuseFailAlloc_2118_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
lean_object* v___x_2114_; 
if (v_isShared_2101_ == 0)
{
lean_ctor_set(v___x_2100_, 1, v___x_2112_);
v___x_2114_ = v___x_2100_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2117_; 
v_reuseFailAlloc_2117_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2117_, 0, v_caches_2094_);
lean_ctor_set(v_reuseFailAlloc_2117_, 1, v___x_2112_);
lean_ctor_set(v_reuseFailAlloc_2117_, 2, v_target_2095_);
lean_ctor_set(v_reuseFailAlloc_2117_, 3, v_hypotheses_2096_);
lean_ctor_set(v_reuseFailAlloc_2117_, 4, v_eprBvProblem_2098_);
lean_ctor_set_uint8(v_reuseFailAlloc_2117_, sizeof(void*)*5, v_didChange_2097_);
v___x_2114_ = v_reuseFailAlloc_2117_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
lean_object* v___x_2115_; uint8_t v_tag_2116_; 
v___x_2115_ = lean_st_ref_put(v_a_2088_, v___x_2114_);
v_tag_2116_ = 0;
struct lean_results_1 _res = {v___x_2109_, v_tag_2116_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___redArg___boxed(lean_object* v_n_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_){
_start:
{
lean_object* v_res_2124_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___redArg(v_n_2121_, v_a_2122_);
v_res_2124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2124_, 0, _res.v0);
}
lean_dec(v_a_2122_);
return v_res_2124_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst(lean_object* v_n_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_){
_start:
{
lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v_typeAnalysis_2141_; lean_object* v_caches_2142_; lean_object* v_target_2143_; lean_object* v_hypotheses_2144_; uint8_t v_didChange_2145_; lean_object* v_eprBvProblem_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2168_; 
v___x_2138_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_2139_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_2140_ = lean_st_ref_take(v_a_2127_);
v_typeAnalysis_2141_ = lean_ctor_get(v___x_2140_, 1);
v_caches_2142_ = lean_ctor_get(v___x_2140_, 0);
v_target_2143_ = lean_ctor_get(v___x_2140_, 2);
v_hypotheses_2144_ = lean_ctor_get(v___x_2140_, 3);
v_didChange_2145_ = lean_ctor_get_uint8(v___x_2140_, sizeof(void*)*5);
v_eprBvProblem_2146_ = lean_ctor_get(v___x_2140_, 4);
v_isSharedCheck_2168_ = !lean_is_exclusive(v___x_2140_);
if (v_isSharedCheck_2168_ == 0)
{
v___x_2148_ = v___x_2140_;
v_isShared_2149_ = v_isSharedCheck_2168_;
goto v_resetjp_2147_;
}
else
{
lean_inc(v_eprBvProblem_2146_);
lean_inc(v_hypotheses_2144_);
lean_inc(v_target_2143_);
lean_inc(v_typeAnalysis_2141_);
lean_inc(v_caches_2142_);
lean_dec(v___x_2140_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2168_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v_interestingStructures_2150_; lean_object* v_interestingEnums_2151_; lean_object* v_interestingMatchers_2152_; lean_object* v_uninteresting_2153_; lean_object* v___x_2155_; uint8_t v_isShared_2156_; uint8_t v_isSharedCheck_2167_; 
v_interestingStructures_2150_ = lean_ctor_get(v_typeAnalysis_2141_, 0);
v_interestingEnums_2151_ = lean_ctor_get(v_typeAnalysis_2141_, 1);
v_interestingMatchers_2152_ = lean_ctor_get(v_typeAnalysis_2141_, 2);
v_uninteresting_2153_ = lean_ctor_get(v_typeAnalysis_2141_, 3);
v_isSharedCheck_2167_ = !lean_is_exclusive(v_typeAnalysis_2141_);
if (v_isSharedCheck_2167_ == 0)
{
v___x_2155_ = v_typeAnalysis_2141_;
v_isShared_2156_ = v_isSharedCheck_2167_;
goto v_resetjp_2154_;
}
else
{
lean_inc(v_uninteresting_2153_);
lean_inc(v_interestingMatchers_2152_);
lean_inc(v_interestingEnums_2151_);
lean_inc(v_interestingStructures_2150_);
lean_dec(v_typeAnalysis_2141_);
v___x_2155_ = lean_box(0);
v_isShared_2156_ = v_isSharedCheck_2167_;
goto v_resetjp_2154_;
}
v_resetjp_2154_:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2160_; 
v___x_2157_ = lean_box(0);
v___x_2158_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_2138_, v___x_2139_, v_uninteresting_2153_, v_n_2125_, v___x_2157_);
if (v_isShared_2156_ == 0)
{
lean_ctor_set(v___x_2155_, 3, v___x_2158_);
v___x_2160_ = v___x_2155_;
goto v_reusejp_2159_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v_interestingStructures_2150_);
lean_ctor_set(v_reuseFailAlloc_2166_, 1, v_interestingEnums_2151_);
lean_ctor_set(v_reuseFailAlloc_2166_, 2, v_interestingMatchers_2152_);
lean_ctor_set(v_reuseFailAlloc_2166_, 3, v___x_2158_);
v___x_2160_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2159_;
}
v_reusejp_2159_:
{
lean_object* v___x_2162_; 
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 1, v___x_2160_);
v___x_2162_ = v___x_2148_;
goto v_reusejp_2161_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v_caches_2142_);
lean_ctor_set(v_reuseFailAlloc_2165_, 1, v___x_2160_);
lean_ctor_set(v_reuseFailAlloc_2165_, 2, v_target_2143_);
lean_ctor_set(v_reuseFailAlloc_2165_, 3, v_hypotheses_2144_);
lean_ctor_set(v_reuseFailAlloc_2165_, 4, v_eprBvProblem_2146_);
lean_ctor_set_uint8(v_reuseFailAlloc_2165_, sizeof(void*)*5, v_didChange_2145_);
v___x_2162_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2161_;
}
v_reusejp_2161_:
{
lean_object* v___x_2163_; uint8_t v_tag_2164_; 
v___x_2163_ = lean_st_ref_put(v_a_2127_, v___x_2162_);
v_tag_2164_ = 0;
struct lean_results_1 _res = {v___x_2157_, v_tag_2164_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___boxed(lean_object* v_n_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_){
_start:
{
lean_object* v_res_2182_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst(v_n_2169_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_, v_a_2174_, v_a_2175_, v_a_2176_, v_a_2177_, v_a_2178_, v_a_2179_, v_a_2180_);
v_res_2182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2182_, 0, _res.v0);
}
lean_dec(v_a_2180_);
lean_dec_ref(v_a_2179_);
lean_dec(v_a_2178_);
lean_dec_ref(v_a_2177_);
lean_dec(v_a_2176_);
lean_dec_ref(v_a_2175_);
lean_dec(v_a_2174_);
lean_dec_ref(v_a_2173_);
lean_dec(v_a_2172_);
lean_dec(v_a_2171_);
lean_dec_ref(v_a_2170_);
return v_res_2182_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; 
v___x_2183_ = lean_box(0);
v___x_2184_ = lean_unsigned_to_nat(16u);
v___x_2185_ = lean_mk_array(v___x_2184_, v___x_2183_);
return v___x_2185_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; 
v___x_2186_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__0);
v___x_2187_ = lean_unsigned_to_nat(0u);
v___x_2188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2187_);
lean_ctor_set(v___x_2188_, 1, v___x_2186_);
return v___x_2188_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_2189_; lean_object* v___x_2190_; 
v___x_2189_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1);
v___x_2190_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2190_, 0, v___x_2189_);
lean_ctor_set(v___x_2190_, 1, v___x_2189_);
lean_ctor_set(v___x_2190_, 2, v___x_2189_);
lean_ctor_set(v___x_2190_, 3, v___x_2189_);
return v___x_2190_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4(void){
_start:
{
lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; 
v___x_2193_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__0));
v___x_2194_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1);
v___x_2195_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2195_, 0, v___x_2194_);
lean_ctor_set(v___x_2195_, 1, v___x_2194_);
lean_ctor_set(v___x_2195_, 2, v___x_2194_);
lean_ctor_set(v___x_2195_, 3, v___x_2194_);
lean_ctor_set(v___x_2195_, 4, v___x_2193_);
lean_ctor_set(v___x_2195_, 5, v___x_2193_);
lean_ctor_set(v___x_2195_, 6, v___x_2194_);
return v___x_2195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg(lean_object* v_ctx_2196_, lean_object* v_target_2197_, lean_object* v_x_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_){
_start:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; uint8_t v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2209_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2);
v___x_2210_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2);
v___x_2211_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3));
v___x_2212_ = 0;
v___x_2213_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4);
v___x_2214_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_2214_, 0, v___x_2209_);
lean_ctor_set(v___x_2214_, 1, v___x_2210_);
lean_ctor_set(v___x_2214_, 2, v_target_2197_);
lean_ctor_set(v___x_2214_, 3, v___x_2211_);
lean_ctor_set(v___x_2214_, 4, v___x_2213_);
lean_ctor_set_uint8(v___x_2214_, sizeof(void*)*5, v___x_2212_);
v___x_2215_ = lean_st_mk_ref(v___x_2214_);
lean_inc(v_a_2207_);
lean_inc_ref(v_a_2206_);
lean_inc(v_a_2205_);
lean_inc_ref(v_a_2204_);
lean_inc(v_a_2203_);
lean_inc_ref(v_a_2202_);
lean_inc(v_a_2201_);
lean_inc_ref(v_a_2200_);
lean_inc(v_a_2199_);
lean_inc(v___x_2215_);
v___x_2216_ = lean_apply_12(v_x_2198_, v_ctx_2196_, v___x_2215_, v_a_2199_, v_a_2200_, v_a_2201_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_, lean_box(0));
if (lean_ptr_tag(v___x_2216_) == 0)
{
lean_object* v_a_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; uint8_t v_tag_2220_; 
v_a_2217_ = lean_ctor_get(v___x_2216_, 0);
lean_inc(v_a_2217_);
lean_dec_ref_known(v___x_2216_, 1);
v___x_2218_ = lean_st_ref_get(v___x_2215_);
lean_dec(v___x_2215_);
v___x_2219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2219_, 0, v_a_2217_);
lean_ctor_set(v___x_2219_, 1, v___x_2218_);
v_tag_2220_ = 0;
struct lean_results_1 _res = {v___x_2219_, v_tag_2220_};
return _res;
}
else
{
lean_object* v_a_2221_; uint8_t v_tag_2222_; 
lean_dec(v___x_2215_);
v_a_2221_ = lean_ctor_get(v___x_2216_, 0);
lean_inc(v_a_2221_);
lean_dec_ref_known(v___x_2216_, 1);
v_tag_2222_ = 1;
struct lean_results_1 _res = {v_a_2221_, v_tag_2222_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___boxed(lean_object* v_ctx_2223_, lean_object* v_target_2224_, lean_object* v_x_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_){
_start:
{
lean_object* v_res_2236_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg(v_ctx_2223_, v_target_2224_, v_x_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_);
v_res_2236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2236_, 0, _res.v0);
}
lean_dec(v_a_2234_);
lean_dec_ref(v_a_2233_);
lean_dec(v_a_2232_);
lean_dec_ref(v_a_2231_);
lean_dec(v_a_2230_);
lean_dec_ref(v_a_2229_);
lean_dec(v_a_2228_);
lean_dec_ref(v_a_2227_);
lean_dec(v_a_2226_);
return v_res_2236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run(lean_object* v_00_u03b1_2237_, lean_object* v_ctx_2238_, lean_object* v_target_2239_, lean_object* v_x_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_){
_start:
{
lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; uint8_t v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2251_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2);
v___x_2252_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2);
v___x_2253_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3));
v___x_2254_ = 0;
v___x_2255_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4);
v___x_2256_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_2256_, 0, v___x_2251_);
lean_ctor_set(v___x_2256_, 1, v___x_2252_);
lean_ctor_set(v___x_2256_, 2, v_target_2239_);
lean_ctor_set(v___x_2256_, 3, v___x_2253_);
lean_ctor_set(v___x_2256_, 4, v___x_2255_);
lean_ctor_set_uint8(v___x_2256_, sizeof(void*)*5, v___x_2254_);
v___x_2257_ = lean_st_mk_ref(v___x_2256_);
lean_inc(v_a_2249_);
lean_inc_ref(v_a_2248_);
lean_inc(v_a_2247_);
lean_inc_ref(v_a_2246_);
lean_inc(v_a_2245_);
lean_inc_ref(v_a_2244_);
lean_inc(v_a_2243_);
lean_inc_ref(v_a_2242_);
lean_inc(v_a_2241_);
lean_inc(v___x_2257_);
v___x_2258_ = lean_apply_12(v_x_2240_, v_ctx_2238_, v___x_2257_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_, v_a_2249_, lean_box(0));
if (lean_ptr_tag(v___x_2258_) == 0)
{
lean_object* v_a_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; uint8_t v_tag_2262_; 
v_a_2259_ = lean_ctor_get(v___x_2258_, 0);
lean_inc(v_a_2259_);
lean_dec_ref_known(v___x_2258_, 1);
v___x_2260_ = lean_st_ref_get(v___x_2257_);
lean_dec(v___x_2257_);
v___x_2261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2261_, 0, v_a_2259_);
lean_ctor_set(v___x_2261_, 1, v___x_2260_);
v_tag_2262_ = 0;
struct lean_results_1 _res = {v___x_2261_, v_tag_2262_};
return _res;
}
else
{
lean_object* v_a_2263_; uint8_t v_tag_2264_; 
lean_dec(v___x_2257_);
v_a_2263_ = lean_ctor_get(v___x_2258_, 0);
lean_inc(v_a_2263_);
lean_dec_ref_known(v___x_2258_, 1);
v_tag_2264_ = 1;
struct lean_results_1 _res = {v_a_2263_, v_tag_2264_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___boxed(lean_object* v_00_u03b1_2265_, lean_object* v_ctx_2266_, lean_object* v_target_2267_, lean_object* v_x_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_){
_start:
{
lean_object* v_res_2279_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run(v_00_u03b1_2265_, v_ctx_2266_, v_target_2267_, v_x_2268_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_, v_a_2277_);
v_res_2279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2279_, 0, _res.v0);
}
lean_dec(v_a_2277_);
lean_dec_ref(v_a_2276_);
lean_dec(v_a_2275_);
lean_dec_ref(v_a_2274_);
lean_dec(v_a_2273_);
lean_dec_ref(v_a_2272_);
lean_dec(v_a_2271_);
lean_dec_ref(v_a_2270_);
lean_dec(v_a_2269_);
return v_res_2279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___redArg(lean_object* v_ctx_2280_, lean_object* v_target_2281_, lean_object* v_x_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_){
_start:
{
lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; uint8_t v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; 
v___x_2293_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2);
v___x_2294_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2);
v___x_2295_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3));
v___x_2296_ = 0;
v___x_2297_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4);
v___x_2298_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_2298_, 0, v___x_2293_);
lean_ctor_set(v___x_2298_, 1, v___x_2294_);
lean_ctor_set(v___x_2298_, 2, v_target_2281_);
lean_ctor_set(v___x_2298_, 3, v___x_2295_);
lean_ctor_set(v___x_2298_, 4, v___x_2297_);
lean_ctor_set_uint8(v___x_2298_, sizeof(void*)*5, v___x_2296_);
v___x_2299_ = lean_st_mk_ref(v___x_2298_);
lean_inc(v_a_2291_);
lean_inc_ref(v_a_2290_);
lean_inc(v_a_2289_);
lean_inc_ref(v_a_2288_);
lean_inc(v_a_2287_);
lean_inc_ref(v_a_2286_);
lean_inc(v_a_2285_);
lean_inc_ref(v_a_2284_);
lean_inc(v_a_2283_);
lean_inc(v___x_2299_);
v___x_2300_ = lean_apply_12(v_x_2282_, v_ctx_2280_, v___x_2299_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_, v_a_2291_, lean_box(0));
if (lean_ptr_tag(v___x_2300_) == 0)
{
lean_object* v_a_2301_; lean_object* v___x_2302_; uint8_t v_tag_2303_; 
v_a_2301_ = lean_ctor_get(v___x_2300_, 0);
lean_inc(v_a_2301_);
lean_dec_ref_known(v___x_2300_, 1);
v___x_2302_ = lean_st_ref_get(v___x_2299_);
lean_dec(v___x_2299_);
lean_dec(v___x_2302_);
v_tag_2303_ = 0;
struct lean_results_1 _res = {v_a_2301_, v_tag_2303_};
return _res;
}
else
{
lean_dec(v___x_2299_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2300_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2300_);
lean_dec_ref(v___x_2300_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___redArg___boxed(lean_object* v_ctx_2304_, lean_object* v_target_2305_, lean_object* v_x_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_){
_start:
{
lean_object* v_res_2317_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___redArg(v_ctx_2304_, v_target_2305_, v_x_2306_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_, v_a_2311_, v_a_2312_, v_a_2313_, v_a_2314_, v_a_2315_);
v_res_2317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2317_, 0, _res.v0);
}
lean_dec(v_a_2315_);
lean_dec_ref(v_a_2314_);
lean_dec(v_a_2313_);
lean_dec_ref(v_a_2312_);
lean_dec(v_a_2311_);
lean_dec_ref(v_a_2310_);
lean_dec(v_a_2309_);
lean_dec_ref(v_a_2308_);
lean_dec(v_a_2307_);
return v_res_2317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27(lean_object* v_00_u03b1_2318_, lean_object* v_ctx_2319_, lean_object* v_target_2320_, lean_object* v_x_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; uint8_t v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; 
v___x_2332_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2);
v___x_2333_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2);
v___x_2334_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3));
v___x_2335_ = 0;
v___x_2336_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4);
v___x_2337_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_2337_, 0, v___x_2332_);
lean_ctor_set(v___x_2337_, 1, v___x_2333_);
lean_ctor_set(v___x_2337_, 2, v_target_2320_);
lean_ctor_set(v___x_2337_, 3, v___x_2334_);
lean_ctor_set(v___x_2337_, 4, v___x_2336_);
lean_ctor_set_uint8(v___x_2337_, sizeof(void*)*5, v___x_2335_);
v___x_2338_ = lean_st_mk_ref(v___x_2337_);
lean_inc(v_a_2330_);
lean_inc_ref(v_a_2329_);
lean_inc(v_a_2328_);
lean_inc_ref(v_a_2327_);
lean_inc(v_a_2326_);
lean_inc_ref(v_a_2325_);
lean_inc(v_a_2324_);
lean_inc_ref(v_a_2323_);
lean_inc(v_a_2322_);
lean_inc(v___x_2338_);
v___x_2339_ = lean_apply_12(v_x_2321_, v_ctx_2319_, v___x_2338_, v_a_2322_, v_a_2323_, v_a_2324_, v_a_2325_, v_a_2326_, v_a_2327_, v_a_2328_, v_a_2329_, v_a_2330_, lean_box(0));
if (lean_ptr_tag(v___x_2339_) == 0)
{
lean_object* v_a_2340_; lean_object* v___x_2341_; uint8_t v_tag_2342_; 
v_a_2340_ = lean_ctor_get(v___x_2339_, 0);
lean_inc(v_a_2340_);
lean_dec_ref_known(v___x_2339_, 1);
v___x_2341_ = lean_st_ref_get(v___x_2338_);
lean_dec(v___x_2338_);
lean_dec(v___x_2341_);
v_tag_2342_ = 0;
struct lean_results_1 _res = {v_a_2340_, v_tag_2342_};
return _res;
}
else
{
lean_dec(v___x_2338_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2339_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2339_);
lean_dec_ref(v___x_2339_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___boxed(lean_object* v_00_u03b1_2343_, lean_object* v_ctx_2344_, lean_object* v_target_2345_, lean_object* v_x_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_){
_start:
{
lean_object* v_res_2357_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27(v_00_u03b1_2343_, v_ctx_2344_, v_target_2345_, v_x_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
v_res_2357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2357_, 0, _res.v0);
}
lean_dec(v_a_2355_);
lean_dec_ref(v_a_2354_);
lean_dec(v_a_2353_);
lean_dec_ref(v_a_2352_);
lean_dec(v_a_2351_);
lean_dec_ref(v_a_2350_);
lean_dec(v_a_2349_);
lean_dec_ref(v_a_2348_);
lean_dec(v_a_2347_);
return v_res_2357_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__2(void){
_start:
{
lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; 
v___x_2360_ = l_Lean_Core_instMonadTraceCoreM;
v___x_2361_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2362_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_2361_, v___x_2360_);
return v___x_2362_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__3(void){
_start:
{
lean_object* v___x_2363_; lean_object* v___f_2364_; lean_object* v___x_2365_; 
v___x_2363_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__2);
v___f_2364_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___x_2365_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_2364_, v___x_2363_);
return v___x_2365_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__4(void){
_start:
{
lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; 
v___x_2366_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__3);
v___x_2367_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2368_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_2367_, v___x_2366_);
return v___x_2368_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__5(void){
_start:
{
lean_object* v___x_2369_; lean_object* v___f_2370_; lean_object* v___x_2371_; 
v___x_2369_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__4);
v___f_2370_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___x_2371_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_2370_, v___x_2369_);
return v___x_2371_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__6(void){
_start:
{
lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; 
v___x_2372_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__5, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__5);
v___x_2373_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2374_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_2373_, v___x_2372_);
return v___x_2374_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__7(void){
_start:
{
lean_object* v___x_2375_; lean_object* v___f_2376_; lean_object* v___x_2377_; 
v___x_2375_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__6, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__6);
v___f_2376_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___x_2377_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_2376_, v___x_2375_);
return v___x_2377_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__8(void){
_start:
{
lean_object* v___x_2378_; lean_object* v___f_2379_; lean_object* v___x_2380_; 
v___x_2378_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__7, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__7);
v___f_2379_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___x_2380_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_2379_, v___x_2378_);
return v___x_2380_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__9(void){
_start:
{
lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; 
v___x_2381_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__8, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__8);
v___x_2382_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2383_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_2382_, v___x_2381_);
return v___x_2383_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10(void){
_start:
{
lean_object* v___x_2384_; lean_object* v___f_2385_; lean_object* v___x_2386_; 
v___x_2384_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__9, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__9_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__9);
v___f_2385_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___x_2386_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_2385_, v___x_2384_);
return v___x_2386_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__13(void){
_start:
{
lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; 
v___x_2389_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_2390_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2391_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__12));
v___x_2392_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2391_, v___x_2390_, v___x_2389_);
return v___x_2392_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__14(void){
_start:
{
lean_object* v___x_2393_; lean_object* v___f_2394_; lean_object* v___f_2395_; lean_object* v___x_2396_; 
v___x_2393_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__13, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__13);
v___f_2394_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2395_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11));
v___x_2396_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2395_, v___f_2394_, v___x_2393_);
return v___x_2396_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__15(void){
_start:
{
lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; 
v___x_2397_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__14, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__14_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__14);
v___x_2398_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2399_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__12));
v___x_2400_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2399_, v___x_2398_, v___x_2397_);
return v___x_2400_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__16(void){
_start:
{
lean_object* v___x_2401_; lean_object* v___f_2402_; lean_object* v___f_2403_; lean_object* v___x_2404_; 
v___x_2401_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__15, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__15_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__15);
v___f_2402_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2403_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11));
v___x_2404_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2403_, v___f_2402_, v___x_2401_);
return v___x_2404_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__17(void){
_start:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; 
v___x_2405_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__16, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__16_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__16);
v___x_2406_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2407_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__12));
v___x_2408_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2407_, v___x_2406_, v___x_2405_);
return v___x_2408_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__18(void){
_start:
{
lean_object* v___x_2409_; lean_object* v___f_2410_; lean_object* v___f_2411_; lean_object* v___x_2412_; 
v___x_2409_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__17, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__17_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__17);
v___f_2410_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2411_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11));
v___x_2412_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2411_, v___f_2410_, v___x_2409_);
return v___x_2412_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__19(void){
_start:
{
lean_object* v___x_2413_; lean_object* v___f_2414_; lean_object* v___f_2415_; lean_object* v___x_2416_; 
v___x_2413_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__18, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__18_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__18);
v___f_2414_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2415_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11));
v___x_2416_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2415_, v___f_2414_, v___x_2413_);
return v___x_2416_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__20(void){
_start:
{
lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; 
v___x_2417_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__19, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__19_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__19);
v___x_2418_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2419_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__12));
v___x_2420_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2419_, v___x_2418_, v___x_2417_);
return v___x_2420_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21(void){
_start:
{
lean_object* v___x_2421_; lean_object* v___f_2422_; lean_object* v___f_2423_; lean_object* v___x_2424_; 
v___x_2421_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__20, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__20_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__20);
v___f_2422_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2423_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11));
v___x_2424_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2423_, v___f_2422_, v___x_2421_);
return v___x_2424_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28(void){
_start:
{
lean_object* v_cls_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; 
v_cls_2435_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_2436_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__27));
v___x_2437_ = l_Lean_Name_append(v___x_2436_, v_cls_2435_);
return v___x_2437_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__29(void){
_start:
{
lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___f_2440_; 
v___x_2438_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2439_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_2440_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2440_, 0, v___x_2439_);
lean_closure_set(v___f_2440_, 1, v___x_2438_);
return v___f_2440_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__30(void){
_start:
{
lean_object* v___f_2441_; lean_object* v___f_2442_; lean_object* v___f_2443_; 
v___f_2441_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2442_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__29, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__29_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__29);
v___f_2443_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2443_, 0, v___f_2442_);
lean_closure_set(v___f_2443_, 1, v___f_2441_);
return v___f_2443_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__31(void){
_start:
{
lean_object* v___x_2444_; lean_object* v___f_2445_; lean_object* v___f_2446_; 
v___x_2444_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___f_2445_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__30, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__30_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__30);
v___f_2446_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2446_, 0, v___f_2445_);
lean_closure_set(v___f_2446_, 1, v___x_2444_);
return v___f_2446_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__32(void){
_start:
{
lean_object* v___f_2447_; lean_object* v___f_2448_; lean_object* v___f_2449_; 
v___f_2447_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2448_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__31, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__31_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__31);
v___f_2449_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2449_, 0, v___f_2448_);
lean_closure_set(v___f_2449_, 1, v___f_2447_);
return v___f_2449_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__33(void){
_start:
{
lean_object* v___f_2450_; lean_object* v___f_2451_; lean_object* v___f_2452_; 
v___f_2450_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2451_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__32, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__32_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__32);
v___f_2452_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2452_, 0, v___f_2451_);
lean_closure_set(v___f_2452_, 1, v___f_2450_);
return v___f_2452_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__34(void){
_start:
{
lean_object* v___x_2453_; lean_object* v___f_2454_; lean_object* v___f_2455_; 
v___x_2453_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___f_2454_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__33, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__33_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__33);
v___f_2455_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2455_, 0, v___f_2454_);
lean_closure_set(v___f_2455_, 1, v___x_2453_);
return v___f_2455_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35(void){
_start:
{
lean_object* v___f_2456_; lean_object* v___f_2457_; lean_object* v___f_2458_; 
v___f_2456_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2457_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__34, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__34_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__34);
v___f_2458_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2458_, 0, v___f_2457_);
lean_closure_set(v___f_2458_, 1, v___f_2456_);
return v___f_2458_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37(void){
_start:
{
lean_object* v___x_2460_; lean_object* v___x_2461_; 
v___x_2460_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__36));
v___x_2461_ = l_Lean_stringToMessageData(v___x_2460_);
return v___x_2461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp(lean_object* v_hyp_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_, lean_object* v_a_2465_, lean_object* v_a_2466_, lean_object* v_a_2467_, lean_object* v_a_2468_, lean_object* v_a_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_){
_start:
{
lean_object* v___y_2476_; lean_object* v___x_2495_; lean_object* v_toApplicative_2496_; lean_object* v_toFunctor_2497_; lean_object* v_toSeq_2498_; lean_object* v_toSeqLeft_2499_; lean_object* v_toSeqRight_2500_; lean_object* v___f_2501_; lean_object* v___f_2502_; lean_object* v___f_2503_; lean_object* v___f_2504_; lean_object* v___x_2505_; lean_object* v___f_2506_; lean_object* v___f_2507_; lean_object* v___f_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v_toApplicative_2512_; lean_object* v___x_2514_; uint8_t v_isShared_2515_; uint8_t v_isSharedCheck_2563_; 
v___x_2495_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_2496_ = lean_ctor_get(v___x_2495_, 0);
v_toFunctor_2497_ = lean_ctor_get(v_toApplicative_2496_, 0);
v_toSeq_2498_ = lean_ctor_get(v_toApplicative_2496_, 2);
v_toSeqLeft_2499_ = lean_ctor_get(v_toApplicative_2496_, 3);
v_toSeqRight_2500_ = lean_ctor_get(v_toApplicative_2496_, 4);
v___f_2501_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_2502_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_2497_, 2);
v___f_2503_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2503_, 0, v_toFunctor_2497_);
v___f_2504_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2504_, 0, v_toFunctor_2497_);
v___x_2505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2505_, 0, v___f_2503_);
lean_ctor_set(v___x_2505_, 1, v___f_2504_);
lean_inc(v_toSeqRight_2500_);
v___f_2506_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2506_, 0, v_toSeqRight_2500_);
lean_inc(v_toSeqLeft_2499_);
v___f_2507_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2507_, 0, v_toSeqLeft_2499_);
lean_inc(v_toSeq_2498_);
v___f_2508_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2508_, 0, v_toSeq_2498_);
v___x_2509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2509_, 0, v___x_2505_);
lean_ctor_set(v___x_2509_, 1, v___f_2501_);
lean_ctor_set(v___x_2509_, 2, v___f_2508_);
lean_ctor_set(v___x_2509_, 3, v___f_2507_);
lean_ctor_set(v___x_2509_, 4, v___f_2506_);
v___x_2510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2510_, 0, v___x_2509_);
lean_ctor_set(v___x_2510_, 1, v___f_2502_);
v___x_2511_ = l_StateRefT_x27_instMonad___redArg(v___x_2510_);
v_toApplicative_2512_ = lean_ctor_get(v___x_2511_, 0);
v_isSharedCheck_2563_ = !lean_is_exclusive(v___x_2511_);
if (v_isSharedCheck_2563_ == 0)
{
lean_object* v_unused_2564_; 
v_unused_2564_ = lean_ctor_get(v___x_2511_, 1);
lean_dec(v_unused_2564_);
v___x_2514_ = v___x_2511_;
v_isShared_2515_ = v_isSharedCheck_2563_;
goto v_resetjp_2513_;
}
else
{
lean_inc(v_toApplicative_2512_);
lean_dec(v___x_2511_);
v___x_2514_ = lean_box(0);
v_isShared_2515_ = v_isSharedCheck_2563_;
goto v_resetjp_2513_;
}
v___jp_2475_:
{
lean_object* v___x_2477_; lean_object* v_caches_2478_; lean_object* v_typeAnalysis_2479_; lean_object* v_target_2480_; lean_object* v_hypotheses_2481_; uint8_t v_didChange_2482_; lean_object* v_eprBvProblem_2483_; lean_object* v___x_2485_; uint8_t v_isShared_2486_; uint8_t v_isSharedCheck_2494_; 
v___x_2477_ = lean_st_ref_take(v___y_2476_);
v_caches_2478_ = lean_ctor_get(v___x_2477_, 0);
v_typeAnalysis_2479_ = lean_ctor_get(v___x_2477_, 1);
v_target_2480_ = lean_ctor_get(v___x_2477_, 2);
v_hypotheses_2481_ = lean_ctor_get(v___x_2477_, 3);
v_didChange_2482_ = lean_ctor_get_uint8(v___x_2477_, sizeof(void*)*5);
v_eprBvProblem_2483_ = lean_ctor_get(v___x_2477_, 4);
v_isSharedCheck_2494_ = !lean_is_exclusive(v___x_2477_);
if (v_isSharedCheck_2494_ == 0)
{
v___x_2485_ = v___x_2477_;
v_isShared_2486_ = v_isSharedCheck_2494_;
goto v_resetjp_2484_;
}
else
{
lean_inc(v_eprBvProblem_2483_);
lean_inc(v_hypotheses_2481_);
lean_inc(v_target_2480_);
lean_inc(v_typeAnalysis_2479_);
lean_inc(v_caches_2478_);
lean_dec(v___x_2477_);
v___x_2485_ = lean_box(0);
v_isShared_2486_ = v_isSharedCheck_2494_;
goto v_resetjp_2484_;
}
v_resetjp_2484_:
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2490_; 
v___x_2487_ = lean_box(0);
v___x_2488_ = lean_array_push(v_hypotheses_2481_, v_hyp_2462_);
if (v_isShared_2486_ == 0)
{
lean_ctor_set(v___x_2485_, 3, v___x_2488_);
v___x_2490_ = v___x_2485_;
goto v_reusejp_2489_;
}
else
{
lean_object* v_reuseFailAlloc_2493_; 
v_reuseFailAlloc_2493_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2493_, 0, v_caches_2478_);
lean_ctor_set(v_reuseFailAlloc_2493_, 1, v_typeAnalysis_2479_);
lean_ctor_set(v_reuseFailAlloc_2493_, 2, v_target_2480_);
lean_ctor_set(v_reuseFailAlloc_2493_, 3, v___x_2488_);
lean_ctor_set(v_reuseFailAlloc_2493_, 4, v_eprBvProblem_2483_);
lean_ctor_set_uint8(v_reuseFailAlloc_2493_, sizeof(void*)*5, v_didChange_2482_);
v___x_2490_ = v_reuseFailAlloc_2493_;
goto v_reusejp_2489_;
}
v_reusejp_2489_:
{
lean_object* v___x_2491_; uint8_t v_tag_2492_; 
v___x_2491_ = lean_st_ref_put(v___y_2476_, v___x_2490_);
v_tag_2492_ = 0;
struct lean_results_1 _res = {v___x_2487_, v_tag_2492_};
return _res;
}
}
}
v_resetjp_2513_:
{
lean_object* v_toFunctor_2516_; lean_object* v_toSeq_2517_; lean_object* v_toSeqLeft_2518_; lean_object* v_toSeqRight_2519_; lean_object* v___x_2521_; uint8_t v_isShared_2522_; uint8_t v_isSharedCheck_2561_; 
v_toFunctor_2516_ = lean_ctor_get(v_toApplicative_2512_, 0);
v_toSeq_2517_ = lean_ctor_get(v_toApplicative_2512_, 2);
v_toSeqLeft_2518_ = lean_ctor_get(v_toApplicative_2512_, 3);
v_toSeqRight_2519_ = lean_ctor_get(v_toApplicative_2512_, 4);
v_isSharedCheck_2561_ = !lean_is_exclusive(v_toApplicative_2512_);
if (v_isSharedCheck_2561_ == 0)
{
lean_object* v_unused_2562_; 
v_unused_2562_ = lean_ctor_get(v_toApplicative_2512_, 1);
lean_dec(v_unused_2562_);
v___x_2521_ = v_toApplicative_2512_;
v_isShared_2522_ = v_isSharedCheck_2561_;
goto v_resetjp_2520_;
}
else
{
lean_inc(v_toSeqRight_2519_);
lean_inc(v_toSeqLeft_2518_);
lean_inc(v_toSeq_2517_);
lean_inc(v_toFunctor_2516_);
lean_dec(v_toApplicative_2512_);
v___x_2521_ = lean_box(0);
v_isShared_2522_ = v_isSharedCheck_2561_;
goto v_resetjp_2520_;
}
v_resetjp_2520_:
{
lean_object* v___f_2523_; lean_object* v___f_2524_; lean_object* v___f_2525_; lean_object* v___f_2526_; lean_object* v___x_2527_; lean_object* v___f_2528_; lean_object* v___f_2529_; lean_object* v___f_2530_; lean_object* v___x_2532_; 
v___f_2523_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_2524_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_2516_);
v___f_2525_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2525_, 0, v_toFunctor_2516_);
v___f_2526_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2526_, 0, v_toFunctor_2516_);
v___x_2527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2527_, 0, v___f_2525_);
lean_ctor_set(v___x_2527_, 1, v___f_2526_);
v___f_2528_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2528_, 0, v_toSeqRight_2519_);
v___f_2529_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2529_, 0, v_toSeqLeft_2518_);
v___f_2530_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2530_, 0, v_toSeq_2517_);
if (v_isShared_2522_ == 0)
{
lean_ctor_set(v___x_2521_, 4, v___f_2528_);
lean_ctor_set(v___x_2521_, 3, v___f_2529_);
lean_ctor_set(v___x_2521_, 2, v___f_2530_);
lean_ctor_set(v___x_2521_, 1, v___f_2523_);
lean_ctor_set(v___x_2521_, 0, v___x_2527_);
v___x_2532_ = v___x_2521_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2560_; 
v_reuseFailAlloc_2560_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2560_, 0, v___x_2527_);
lean_ctor_set(v_reuseFailAlloc_2560_, 1, v___f_2523_);
lean_ctor_set(v_reuseFailAlloc_2560_, 2, v___f_2530_);
lean_ctor_set(v_reuseFailAlloc_2560_, 3, v___f_2529_);
lean_ctor_set(v_reuseFailAlloc_2560_, 4, v___f_2528_);
v___x_2532_ = v_reuseFailAlloc_2560_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
lean_object* v___x_2534_; 
if (v_isShared_2515_ == 0)
{
lean_ctor_set(v___x_2514_, 1, v___f_2524_);
lean_ctor_set(v___x_2514_, 0, v___x_2532_);
v___x_2534_ = v___x_2514_;
goto v_reusejp_2533_;
}
else
{
lean_object* v_reuseFailAlloc_2559_; 
v_reuseFailAlloc_2559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2559_, 0, v___x_2532_);
lean_ctor_set(v_reuseFailAlloc_2559_, 1, v___f_2524_);
v___x_2534_ = v_reuseFailAlloc_2559_;
goto v_reusejp_2533_;
}
v_reusejp_2533_:
{
lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v_toCold_2544_; lean_object* v_options_2545_; uint8_t v_hasTrace_2546_; 
v___x_2535_ = l_StateRefT_x27_instMonad___redArg(v___x_2534_);
v___x_2536_ = l_ReaderT_instMonad___redArg(v___x_2535_);
v___x_2537_ = l_StateRefT_x27_instMonad___redArg(v___x_2536_);
v___x_2538_ = l_ReaderT_instMonad___redArg(v___x_2537_);
v___x_2539_ = l_ReaderT_instMonad___redArg(v___x_2538_);
v___x_2540_ = l_StateRefT_x27_instMonad___redArg(v___x_2539_);
v___x_2541_ = l_ReaderT_instMonad___redArg(v___x_2540_);
v___x_2542_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10);
v___x_2543_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21);
v_toCold_2544_ = lean_ctor_get(v_a_2472_, 0);
v_options_2545_ = lean_ctor_get(v_toCold_2544_, 2);
v_hasTrace_2546_ = lean_ctor_get_uint8(v_options_2545_, sizeof(void*)*1);
if (v_hasTrace_2546_ == 0)
{
lean_dec_ref(v___x_2541_);
v___y_2476_ = v_a_2464_;
goto v___jp_2475_;
}
else
{
lean_object* v_toMonadRef_2547_; lean_object* v_inheritedTraceOptions_2548_; lean_object* v_cls_2549_; lean_object* v___x_2550_; uint8_t v___x_2551_; 
v_toMonadRef_2547_ = lean_ctor_get(v___x_2543_, 0);
v_inheritedTraceOptions_2548_ = lean_ctor_get(v_toCold_2544_, 11);
v_cls_2549_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_2550_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_2551_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2548_, v_options_2545_, v___x_2550_);
if (v___x_2551_ == 0)
{
lean_dec_ref(v___x_2541_);
v___y_2476_ = v_a_2464_;
goto v___jp_2475_;
}
else
{
lean_object* v_type_2552_; lean_object* v___f_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_4647__overap_2557_; lean_object* v___x_2558_; 
v_type_2552_ = lean_ctor_get(v_hyp_2462_, 1);
v___f_2553_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35);
v___x_2554_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37);
lean_inc_ref(v_type_2552_);
v___x_2555_ = l_Lean_MessageData_ofExpr(v_type_2552_);
v___x_2556_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2556_, 0, v___x_2554_);
lean_ctor_set(v___x_2556_, 1, v___x_2555_);
lean_inc_ref(v_toMonadRef_2547_);
v___x_4647__overap_2557_ = l_Lean_addTrace___redArg(v___x_2541_, v___x_2542_, v_toMonadRef_2547_, v___f_2553_, v_cls_2549_, v___x_2556_);
lean_inc(v_a_2473_);
lean_inc_ref(v_a_2472_);
lean_inc(v_a_2471_);
lean_inc_ref(v_a_2470_);
lean_inc(v_a_2469_);
lean_inc_ref(v_a_2468_);
lean_inc(v_a_2467_);
lean_inc_ref(v_a_2466_);
lean_inc(v_a_2465_);
lean_inc(v_a_2464_);
lean_inc_ref(v_a_2463_);
v___x_2558_ = lean_apply_12(v___x_4647__overap_2557_, v_a_2463_, v_a_2464_, v_a_2465_, v_a_2466_, v_a_2467_, v_a_2468_, v_a_2469_, v_a_2470_, v_a_2471_, v_a_2472_, v_a_2473_, lean_box(0));
if (lean_obj_tag(v___x_2558_) == 0)
{
lean_dec_ref_known(v___x_2558_, 1);
v___y_2476_ = v_a_2464_;
goto v___jp_2475_;
}
else
{
lean_dec_ref(v_hyp_2462_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2558_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2558_);
lean_dec_ref(v___x_2558_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___boxed(lean_object* v_hyp_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_){
_start:
{
lean_object* v_res_2578_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp(v_hyp_2565_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
v_res_2578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2578_, 0, _res.v0);
}
lean_dec(v_a_2576_);
lean_dec_ref(v_a_2575_);
lean_dec(v_a_2574_);
lean_dec_ref(v_a_2573_);
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2571_);
lean_dec(v_a_2570_);
lean_dec_ref(v_a_2569_);
lean_dec(v_a_2568_);
lean_dec(v_a_2567_);
lean_dec_ref(v_a_2566_);
return v_res_2578_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0(lean_object* v___x_2579_, lean_object* v___x_2580_, lean_object* v_toMonadRef_2581_, lean_object* v___f_2582_, lean_object* v_x_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_){
_start:
{
lean_object* v_toCold_2600_; lean_object* v_options_2601_; uint8_t v_hasTrace_2602_; 
v_toCold_2600_ = lean_ctor_get(v___y_2594_, 0);
v_options_2601_ = lean_ctor_get(v_toCold_2600_, 2);
v_hasTrace_2602_ = lean_ctor_get_uint8(v_options_2601_, sizeof(void*)*1);
if (v_hasTrace_2602_ == 0)
{
lean_dec_ref(v___y_2584_);
lean_dec(v___f_2582_);
lean_dec_ref(v_toMonadRef_2581_);
lean_dec_ref(v___x_2580_);
lean_dec_ref(v___x_2579_);
goto v___jp_2597_;
}
else
{
lean_object* v_inheritedTraceOptions_2603_; lean_object* v_cls_2604_; lean_object* v___x_2605_; uint8_t v___x_2606_; 
v_inheritedTraceOptions_2603_ = lean_ctor_get(v_toCold_2600_, 11);
v_cls_2604_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_2605_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_2606_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2603_, v_options_2601_, v___x_2605_);
if (v___x_2606_ == 0)
{
lean_dec_ref(v___y_2584_);
lean_dec(v___f_2582_);
lean_dec_ref(v_toMonadRef_2581_);
lean_dec_ref(v___x_2580_);
lean_dec_ref(v___x_2579_);
goto v___jp_2597_;
}
else
{
lean_object* v_type_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_4990__overap_2611_; lean_object* v___x_2612_; 
v_type_2607_ = lean_ctor_get(v___y_2584_, 1);
lean_inc_ref(v_type_2607_);
lean_dec_ref(v___y_2584_);
v___x_2608_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37);
v___x_2609_ = l_Lean_MessageData_ofExpr(v_type_2607_);
v___x_2610_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2610_, 0, v___x_2608_);
lean_ctor_set(v___x_2610_, 1, v___x_2609_);
v___x_4990__overap_2611_ = l_Lean_addTrace___redArg(v___x_2579_, v___x_2580_, v_toMonadRef_2581_, v___f_2582_, v_cls_2604_, v___x_2610_);
lean_inc(v___y_2595_);
lean_inc_ref(v___y_2594_);
lean_inc(v___y_2593_);
lean_inc_ref(v___y_2592_);
lean_inc(v___y_2591_);
lean_inc_ref(v___y_2590_);
lean_inc(v___y_2589_);
lean_inc_ref(v___y_2588_);
lean_inc(v___y_2587_);
lean_inc(v___y_2586_);
lean_inc_ref(v___y_2585_);
v___x_2612_ = lean_apply_12(v___x_4990__overap_2611_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2612_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2612_);
lean_dec_ref(v___x_2612_);
return _res;
}
}
v___jp_2597_:
{
lean_object* v___x_2598_; uint8_t v_tag_2599_; 
v___x_2598_ = lean_box(0);
v_tag_2599_ = 0;
struct lean_results_1 _res = {v___x_2598_, v_tag_2599_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0___boxed(lean_object** _args){
lean_object* v___x_2613_ = _args[0];
lean_object* v___x_2614_ = _args[1];
lean_object* v_toMonadRef_2615_ = _args[2];
lean_object* v___f_2616_ = _args[3];
lean_object* v_x_2617_ = _args[4];
lean_object* v___y_2618_ = _args[5];
lean_object* v___y_2619_ = _args[6];
lean_object* v___y_2620_ = _args[7];
lean_object* v___y_2621_ = _args[8];
lean_object* v___y_2622_ = _args[9];
lean_object* v___y_2623_ = _args[10];
lean_object* v___y_2624_ = _args[11];
lean_object* v___y_2625_ = _args[12];
lean_object* v___y_2626_ = _args[13];
lean_object* v___y_2627_ = _args[14];
lean_object* v___y_2628_ = _args[15];
lean_object* v___y_2629_ = _args[16];
lean_object* v___y_2630_ = _args[17];
_start:
{
lean_object* v_res_2631_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0(v___x_2613_, v___x_2614_, v_toMonadRef_2615_, v___f_2616_, v_x_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_);
v_res_2631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2631_, 0, _res.v0);
}
lean_dec(v___y_2629_);
lean_dec_ref(v___y_2628_);
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
lean_dec(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec(v___y_2623_);
lean_dec_ref(v___y_2622_);
lean_dec(v___y_2621_);
lean_dec(v___y_2620_);
lean_dec_ref(v___y_2619_);
return v_res_2631_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps(lean_object* v_hyps_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_){
_start:
{
lean_object* v___x_2664_; lean_object* v_toApplicative_2665_; lean_object* v_toFunctor_2666_; lean_object* v_toSeq_2667_; lean_object* v_toSeqLeft_2668_; lean_object* v_toSeqRight_2669_; lean_object* v___f_2670_; lean_object* v___f_2671_; lean_object* v___f_2672_; lean_object* v___f_2673_; lean_object* v___x_2674_; lean_object* v___f_2675_; lean_object* v___f_2676_; lean_object* v___f_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v_toApplicative_2681_; lean_object* v___x_2683_; uint8_t v_isShared_2684_; uint8_t v_isSharedCheck_2728_; 
v___x_2664_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_2665_ = lean_ctor_get(v___x_2664_, 0);
v_toFunctor_2666_ = lean_ctor_get(v_toApplicative_2665_, 0);
v_toSeq_2667_ = lean_ctor_get(v_toApplicative_2665_, 2);
v_toSeqLeft_2668_ = lean_ctor_get(v_toApplicative_2665_, 3);
v_toSeqRight_2669_ = lean_ctor_get(v_toApplicative_2665_, 4);
v___f_2670_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_2671_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_2666_, 2);
v___f_2672_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2672_, 0, v_toFunctor_2666_);
v___f_2673_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2673_, 0, v_toFunctor_2666_);
v___x_2674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2674_, 0, v___f_2672_);
lean_ctor_set(v___x_2674_, 1, v___f_2673_);
lean_inc(v_toSeqRight_2669_);
v___f_2675_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2675_, 0, v_toSeqRight_2669_);
lean_inc(v_toSeqLeft_2668_);
v___f_2676_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2676_, 0, v_toSeqLeft_2668_);
lean_inc(v_toSeq_2667_);
v___f_2677_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2677_, 0, v_toSeq_2667_);
v___x_2678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2678_, 0, v___x_2674_);
lean_ctor_set(v___x_2678_, 1, v___f_2670_);
lean_ctor_set(v___x_2678_, 2, v___f_2677_);
lean_ctor_set(v___x_2678_, 3, v___f_2676_);
lean_ctor_set(v___x_2678_, 4, v___f_2675_);
v___x_2679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2679_, 0, v___x_2678_);
lean_ctor_set(v___x_2679_, 1, v___f_2671_);
v___x_2680_ = l_StateRefT_x27_instMonad___redArg(v___x_2679_);
v_toApplicative_2681_ = lean_ctor_get(v___x_2680_, 0);
v_isSharedCheck_2728_ = !lean_is_exclusive(v___x_2680_);
if (v_isSharedCheck_2728_ == 0)
{
lean_object* v_unused_2729_; 
v_unused_2729_ = lean_ctor_get(v___x_2680_, 1);
lean_dec(v_unused_2729_);
v___x_2683_ = v___x_2680_;
v_isShared_2684_ = v_isSharedCheck_2728_;
goto v_resetjp_2682_;
}
else
{
lean_inc(v_toApplicative_2681_);
lean_dec(v___x_2680_);
v___x_2683_ = lean_box(0);
v_isShared_2684_ = v_isSharedCheck_2728_;
goto v_resetjp_2682_;
}
v___jp_2645_:
{
lean_object* v___x_2646_; lean_object* v_caches_2647_; lean_object* v_typeAnalysis_2648_; lean_object* v_target_2649_; lean_object* v_hypotheses_2650_; uint8_t v_didChange_2651_; lean_object* v_eprBvProblem_2652_; lean_object* v___x_2654_; uint8_t v_isShared_2655_; uint8_t v_isSharedCheck_2663_; 
v___x_2646_ = lean_st_ref_take(v_a_2634_);
v_caches_2647_ = lean_ctor_get(v___x_2646_, 0);
v_typeAnalysis_2648_ = lean_ctor_get(v___x_2646_, 1);
v_target_2649_ = lean_ctor_get(v___x_2646_, 2);
v_hypotheses_2650_ = lean_ctor_get(v___x_2646_, 3);
v_didChange_2651_ = lean_ctor_get_uint8(v___x_2646_, sizeof(void*)*5);
v_eprBvProblem_2652_ = lean_ctor_get(v___x_2646_, 4);
v_isSharedCheck_2663_ = !lean_is_exclusive(v___x_2646_);
if (v_isSharedCheck_2663_ == 0)
{
v___x_2654_ = v___x_2646_;
v_isShared_2655_ = v_isSharedCheck_2663_;
goto v_resetjp_2653_;
}
else
{
lean_inc(v_eprBvProblem_2652_);
lean_inc(v_hypotheses_2650_);
lean_inc(v_target_2649_);
lean_inc(v_typeAnalysis_2648_);
lean_inc(v_caches_2647_);
lean_dec(v___x_2646_);
v___x_2654_ = lean_box(0);
v_isShared_2655_ = v_isSharedCheck_2663_;
goto v_resetjp_2653_;
}
v_resetjp_2653_:
{
lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2659_; 
v___x_2656_ = lean_box(0);
v___x_2657_ = l_Array_append___redArg(v_hypotheses_2650_, v_hyps_2632_);
lean_dec_ref(v_hyps_2632_);
if (v_isShared_2655_ == 0)
{
lean_ctor_set(v___x_2654_, 3, v___x_2657_);
v___x_2659_ = v___x_2654_;
goto v_reusejp_2658_;
}
else
{
lean_object* v_reuseFailAlloc_2662_; 
v_reuseFailAlloc_2662_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2662_, 0, v_caches_2647_);
lean_ctor_set(v_reuseFailAlloc_2662_, 1, v_typeAnalysis_2648_);
lean_ctor_set(v_reuseFailAlloc_2662_, 2, v_target_2649_);
lean_ctor_set(v_reuseFailAlloc_2662_, 3, v___x_2657_);
lean_ctor_set(v_reuseFailAlloc_2662_, 4, v_eprBvProblem_2652_);
lean_ctor_set_uint8(v_reuseFailAlloc_2662_, sizeof(void*)*5, v_didChange_2651_);
v___x_2659_ = v_reuseFailAlloc_2662_;
goto v_reusejp_2658_;
}
v_reusejp_2658_:
{
lean_object* v___x_2660_; uint8_t v_tag_2661_; 
v___x_2660_ = lean_st_ref_put(v_a_2634_, v___x_2659_);
v_tag_2661_ = 0;
struct lean_results_1 _res = {v___x_2656_, v_tag_2661_};
return _res;
}
}
}
v_resetjp_2682_:
{
lean_object* v_toFunctor_2685_; lean_object* v_toSeq_2686_; lean_object* v_toSeqLeft_2687_; lean_object* v_toSeqRight_2688_; lean_object* v___x_2690_; uint8_t v_isShared_2691_; uint8_t v_isSharedCheck_2726_; 
v_toFunctor_2685_ = lean_ctor_get(v_toApplicative_2681_, 0);
v_toSeq_2686_ = lean_ctor_get(v_toApplicative_2681_, 2);
v_toSeqLeft_2687_ = lean_ctor_get(v_toApplicative_2681_, 3);
v_toSeqRight_2688_ = lean_ctor_get(v_toApplicative_2681_, 4);
v_isSharedCheck_2726_ = !lean_is_exclusive(v_toApplicative_2681_);
if (v_isSharedCheck_2726_ == 0)
{
lean_object* v_unused_2727_; 
v_unused_2727_ = lean_ctor_get(v_toApplicative_2681_, 1);
lean_dec(v_unused_2727_);
v___x_2690_ = v_toApplicative_2681_;
v_isShared_2691_ = v_isSharedCheck_2726_;
goto v_resetjp_2689_;
}
else
{
lean_inc(v_toSeqRight_2688_);
lean_inc(v_toSeqLeft_2687_);
lean_inc(v_toSeq_2686_);
lean_inc(v_toFunctor_2685_);
lean_dec(v_toApplicative_2681_);
v___x_2690_ = lean_box(0);
v_isShared_2691_ = v_isSharedCheck_2726_;
goto v_resetjp_2689_;
}
v_resetjp_2689_:
{
lean_object* v___f_2692_; lean_object* v___f_2693_; lean_object* v___f_2694_; lean_object* v___f_2695_; lean_object* v___x_2696_; lean_object* v___f_2697_; lean_object* v___f_2698_; lean_object* v___f_2699_; lean_object* v___x_2701_; 
v___f_2692_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_2693_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_2685_);
v___f_2694_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2694_, 0, v_toFunctor_2685_);
v___f_2695_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2695_, 0, v_toFunctor_2685_);
v___x_2696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2696_, 0, v___f_2694_);
lean_ctor_set(v___x_2696_, 1, v___f_2695_);
v___f_2697_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2697_, 0, v_toSeqRight_2688_);
v___f_2698_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2698_, 0, v_toSeqLeft_2687_);
v___f_2699_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2699_, 0, v_toSeq_2686_);
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v___f_2697_);
lean_ctor_set(v___x_2690_, 3, v___f_2698_);
lean_ctor_set(v___x_2690_, 2, v___f_2699_);
lean_ctor_set(v___x_2690_, 1, v___f_2692_);
lean_ctor_set(v___x_2690_, 0, v___x_2696_);
v___x_2701_ = v___x_2690_;
goto v_reusejp_2700_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v___x_2696_);
lean_ctor_set(v_reuseFailAlloc_2725_, 1, v___f_2692_);
lean_ctor_set(v_reuseFailAlloc_2725_, 2, v___f_2699_);
lean_ctor_set(v_reuseFailAlloc_2725_, 3, v___f_2698_);
lean_ctor_set(v_reuseFailAlloc_2725_, 4, v___f_2697_);
v___x_2701_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2700_;
}
v_reusejp_2700_:
{
lean_object* v___x_2703_; 
if (v_isShared_2684_ == 0)
{
lean_ctor_set(v___x_2683_, 1, v___f_2693_);
lean_ctor_set(v___x_2683_, 0, v___x_2701_);
v___x_2703_ = v___x_2683_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v___x_2701_);
lean_ctor_set(v_reuseFailAlloc_2724_, 1, v___f_2693_);
v___x_2703_ = v_reuseFailAlloc_2724_;
goto v_reusejp_2702_;
}
v_reusejp_2702_:
{
lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v_toMonadRef_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; uint8_t v___x_2716_; 
v___x_2704_ = l_StateRefT_x27_instMonad___redArg(v___x_2703_);
v___x_2705_ = l_ReaderT_instMonad___redArg(v___x_2704_);
v___x_2706_ = l_StateRefT_x27_instMonad___redArg(v___x_2705_);
v___x_2707_ = l_ReaderT_instMonad___redArg(v___x_2706_);
v___x_2708_ = l_ReaderT_instMonad___redArg(v___x_2707_);
v___x_2709_ = l_StateRefT_x27_instMonad___redArg(v___x_2708_);
v___x_2710_ = l_ReaderT_instMonad___redArg(v___x_2709_);
v___x_2711_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10);
v___x_2712_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21);
v_toMonadRef_2713_ = lean_ctor_get(v___x_2712_, 0);
v___x_2714_ = lean_unsigned_to_nat(0u);
v___x_2715_ = lean_array_get_size(v_hyps_2632_);
v___x_2716_ = lean_nat_dec_lt(v___x_2714_, v___x_2715_);
if (v___x_2716_ == 0)
{
lean_dec_ref(v___x_2710_);
goto v___jp_2645_;
}
else
{
lean_object* v___f_2717_; lean_object* v___f_2718_; lean_object* v___x_2719_; size_t v___x_2720_; size_t v___x_2721_; lean_object* v___x_4720__overap_2722_; lean_object* v___x_2723_; 
v___f_2717_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35);
lean_inc_ref(v_toMonadRef_2713_);
lean_inc_ref(v___x_2710_);
v___f_2718_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0___boxed), 18, 4);
lean_closure_set(v___f_2718_, 0, v___x_2710_);
lean_closure_set(v___f_2718_, 1, v___x_2711_);
lean_closure_set(v___f_2718_, 2, v_toMonadRef_2713_);
lean_closure_set(v___f_2718_, 3, v___f_2717_);
v___x_2719_ = lean_box(0);
v___x_2720_ = ((size_t)0ULL);
v___x_2721_ = lean_usize_of_nat(v___x_2715_);
lean_inc_ref(v_hyps_2632_);
v___x_4720__overap_2722_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2710_, v___f_2718_, v_hyps_2632_, v___x_2720_, v___x_2721_, v___x_2719_);
lean_inc(v_a_2643_);
lean_inc_ref(v_a_2642_);
lean_inc(v_a_2641_);
lean_inc_ref(v_a_2640_);
lean_inc(v_a_2639_);
lean_inc_ref(v_a_2638_);
lean_inc(v_a_2637_);
lean_inc_ref(v_a_2636_);
lean_inc(v_a_2635_);
lean_inc(v_a_2634_);
lean_inc_ref(v_a_2633_);
v___x_2723_ = lean_apply_12(v___x_4720__overap_2722_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_, v_a_2643_, lean_box(0));
if (lean_ptr_tag(v___x_2723_) == 0)
{
lean_dec_ref_known(v___x_2723_, 1);
goto v___jp_2645_;
}
else
{
lean_dec_ref(v_hyps_2632_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2723_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2723_);
lean_dec_ref(v___x_2723_);
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___boxed(lean_object* v_hyps_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_){
_start:
{
lean_object* v_res_2743_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps(v_hyps_2730_, v_a_2731_, v_a_2732_, v_a_2733_, v_a_2734_, v_a_2735_, v_a_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_);
v_res_2743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2743_, 0, _res.v0);
}
lean_dec(v_a_2741_);
lean_dec_ref(v_a_2740_);
lean_dec(v_a_2739_);
lean_dec_ref(v_a_2738_);
lean_dec(v_a_2737_);
lean_dec_ref(v_a_2736_);
lean_dec(v_a_2735_);
lean_dec_ref(v_a_2734_);
lean_dec(v_a_2733_);
lean_dec(v_a_2732_);
lean_dec_ref(v_a_2731_);
return v_res_2743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___redArg(lean_object* v_a_2744_){
_start:
{
lean_object* v___x_2746_; lean_object* v_hypotheses_2747_; uint8_t v_tag_2748_; 
v___x_2746_ = lean_st_ref_get(v_a_2744_);
v_hypotheses_2747_ = lean_ctor_get(v___x_2746_, 3);
lean_inc_ref(v_hypotheses_2747_);
lean_dec(v___x_2746_);
v_tag_2748_ = 0;
struct lean_results_1 _res = {v_hypotheses_2747_, v_tag_2748_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___redArg___boxed(lean_object* v_a_2749_, lean_object* v_a_2750_){
_start:
{
lean_object* v_res_2751_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___redArg(v_a_2749_);
v_res_2751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2751_, 0, _res.v0);
}
lean_dec(v_a_2749_);
return v_res_2751_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps(lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_, lean_object* v_a_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_){
_start:
{
lean_object* v___x_2764_; lean_object* v_hypotheses_2765_; uint8_t v_tag_2766_; 
v___x_2764_ = lean_st_ref_get(v_a_2753_);
v_hypotheses_2765_ = lean_ctor_get(v___x_2764_, 3);
lean_inc_ref(v_hypotheses_2765_);
lean_dec(v___x_2764_);
v_tag_2766_ = 0;
struct lean_results_1 _res = {v_hypotheses_2765_, v_tag_2766_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed(lean_object* v_a_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_){
_start:
{
lean_object* v_res_2779_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps(v_a_2767_, v_a_2768_, v_a_2769_, v_a_2770_, v_a_2771_, v_a_2772_, v_a_2773_, v_a_2774_, v_a_2775_, v_a_2776_, v_a_2777_);
v_res_2779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2779_, 0, _res.v0);
}
lean_dec(v_a_2777_);
lean_dec_ref(v_a_2776_);
lean_dec(v_a_2775_);
lean_dec_ref(v_a_2774_);
lean_dec(v_a_2773_);
lean_dec_ref(v_a_2772_);
lean_dec(v_a_2771_);
lean_dec_ref(v_a_2770_);
lean_dec(v_a_2769_);
lean_dec(v_a_2768_);
lean_dec_ref(v_a_2767_);
return v_res_2779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0(lean_object* v_hyps_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_){
_start:
{
lean_object* v___x_2793_; lean_object* v_caches_2794_; lean_object* v_typeAnalysis_2795_; lean_object* v_target_2796_; uint8_t v_didChange_2797_; lean_object* v_eprBvProblem_2798_; lean_object* v___x_2800_; uint8_t v_isShared_2801_; uint8_t v_isSharedCheck_2808_; 
v___x_2793_ = lean_st_ref_take(v___y_2782_);
v_caches_2794_ = lean_ctor_get(v___x_2793_, 0);
v_typeAnalysis_2795_ = lean_ctor_get(v___x_2793_, 1);
v_target_2796_ = lean_ctor_get(v___x_2793_, 2);
v_didChange_2797_ = lean_ctor_get_uint8(v___x_2793_, sizeof(void*)*5);
v_eprBvProblem_2798_ = lean_ctor_get(v___x_2793_, 4);
v_isSharedCheck_2808_ = !lean_is_exclusive(v___x_2793_);
if (v_isSharedCheck_2808_ == 0)
{
lean_object* v_unused_2809_; 
v_unused_2809_ = lean_ctor_get(v___x_2793_, 3);
lean_dec(v_unused_2809_);
v___x_2800_ = v___x_2793_;
v_isShared_2801_ = v_isSharedCheck_2808_;
goto v_resetjp_2799_;
}
else
{
lean_inc(v_eprBvProblem_2798_);
lean_inc(v_target_2796_);
lean_inc(v_typeAnalysis_2795_);
lean_inc(v_caches_2794_);
lean_dec(v___x_2793_);
v___x_2800_ = lean_box(0);
v_isShared_2801_ = v_isSharedCheck_2808_;
goto v_resetjp_2799_;
}
v_resetjp_2799_:
{
lean_object* v___x_2802_; lean_object* v___x_2804_; 
v___x_2802_ = lean_box(0);
if (v_isShared_2801_ == 0)
{
lean_ctor_set(v___x_2800_, 3, v_hyps_2780_);
v___x_2804_ = v___x_2800_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2807_; 
v_reuseFailAlloc_2807_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2807_, 0, v_caches_2794_);
lean_ctor_set(v_reuseFailAlloc_2807_, 1, v_typeAnalysis_2795_);
lean_ctor_set(v_reuseFailAlloc_2807_, 2, v_target_2796_);
lean_ctor_set(v_reuseFailAlloc_2807_, 3, v_hyps_2780_);
lean_ctor_set(v_reuseFailAlloc_2807_, 4, v_eprBvProblem_2798_);
lean_ctor_set_uint8(v_reuseFailAlloc_2807_, sizeof(void*)*5, v_didChange_2797_);
v___x_2804_ = v_reuseFailAlloc_2807_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
lean_object* v___x_2805_; uint8_t v_tag_2806_; 
v___x_2805_ = lean_st_ref_put(v___y_2782_, v___x_2804_);
v_tag_2806_ = 0;
struct lean_results_1 _res = {v___x_2802_, v_tag_2806_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0___boxed(lean_object* v_hyps_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_){
_start:
{
lean_object* v_res_2823_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0(v_hyps_2810_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_);
v_res_2823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2823_, 0, _res.v0);
}
lean_dec(v___y_2821_);
lean_dec_ref(v___y_2820_);
lean_dec(v___y_2819_);
lean_dec_ref(v___y_2818_);
lean_dec(v___y_2817_);
lean_dec_ref(v___y_2816_);
lean_dec(v___y_2815_);
lean_dec_ref(v___y_2814_);
lean_dec(v___y_2813_);
lean_dec(v___y_2812_);
lean_dec_ref(v___y_2811_);
return v_res_2823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__1(lean_object* v_inst_2824_, lean_object* v_hyps_2825_){
_start:
{
lean_object* v___f_2826_; lean_object* v___x_2827_; 
v___f_2826_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0___boxed), 13, 1);
lean_closure_set(v___f_2826_, 0, v_hyps_2825_);
v___x_2827_ = lean_apply_2(v_inst_2824_, lean_box(0), v___f_2826_);
return v___x_2827_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__2(lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_){
_start:
{
lean_object* v___x_2840_; lean_object* v_caches_2841_; lean_object* v_typeAnalysis_2842_; lean_object* v_target_2843_; uint8_t v_didChange_2844_; lean_object* v_eprBvProblem_2845_; lean_object* v___x_2847_; uint8_t v_isShared_2848_; uint8_t v_isSharedCheck_2856_; 
v___x_2840_ = lean_st_ref_take(v___y_2829_);
v_caches_2841_ = lean_ctor_get(v___x_2840_, 0);
v_typeAnalysis_2842_ = lean_ctor_get(v___x_2840_, 1);
v_target_2843_ = lean_ctor_get(v___x_2840_, 2);
v_didChange_2844_ = lean_ctor_get_uint8(v___x_2840_, sizeof(void*)*5);
v_eprBvProblem_2845_ = lean_ctor_get(v___x_2840_, 4);
v_isSharedCheck_2856_ = !lean_is_exclusive(v___x_2840_);
if (v_isSharedCheck_2856_ == 0)
{
lean_object* v_unused_2857_; 
v_unused_2857_ = lean_ctor_get(v___x_2840_, 3);
lean_dec(v_unused_2857_);
v___x_2847_ = v___x_2840_;
v_isShared_2848_ = v_isSharedCheck_2856_;
goto v_resetjp_2846_;
}
else
{
lean_inc(v_eprBvProblem_2845_);
lean_inc(v_target_2843_);
lean_inc(v_typeAnalysis_2842_);
lean_inc(v_caches_2841_);
lean_dec(v___x_2840_);
v___x_2847_ = lean_box(0);
v_isShared_2848_ = v_isSharedCheck_2856_;
goto v_resetjp_2846_;
}
v_resetjp_2846_:
{
lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2852_; 
v___x_2849_ = lean_box(0);
v___x_2850_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3));
if (v_isShared_2848_ == 0)
{
lean_ctor_set(v___x_2847_, 3, v___x_2850_);
v___x_2852_ = v___x_2847_;
goto v_reusejp_2851_;
}
else
{
lean_object* v_reuseFailAlloc_2855_; 
v_reuseFailAlloc_2855_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2855_, 0, v_caches_2841_);
lean_ctor_set(v_reuseFailAlloc_2855_, 1, v_typeAnalysis_2842_);
lean_ctor_set(v_reuseFailAlloc_2855_, 2, v_target_2843_);
lean_ctor_set(v_reuseFailAlloc_2855_, 3, v___x_2850_);
lean_ctor_set(v_reuseFailAlloc_2855_, 4, v_eprBvProblem_2845_);
lean_ctor_set_uint8(v_reuseFailAlloc_2855_, sizeof(void*)*5, v_didChange_2844_);
v___x_2852_ = v_reuseFailAlloc_2855_;
goto v_reusejp_2851_;
}
v_reusejp_2851_:
{
lean_object* v___x_2853_; uint8_t v_tag_2854_; 
v___x_2853_ = lean_st_ref_put(v___y_2829_, v___x_2852_);
v_tag_2854_ = 0;
struct lean_results_1 _res = {v___x_2849_, v_tag_2854_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__2___boxed(lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_){
_start:
{
lean_object* v_res_2870_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__2(v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_, v___y_2867_, v___y_2868_);
v_res_2870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2870_, 0, _res.v0);
}
lean_dec(v___y_2868_);
lean_dec_ref(v___y_2867_);
lean_dec(v___y_2866_);
lean_dec_ref(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec_ref(v___y_2863_);
lean_dec(v___y_2862_);
lean_dec_ref(v___y_2861_);
lean_dec(v___y_2860_);
lean_dec(v___y_2859_);
lean_dec_ref(v___y_2858_);
return v_res_2870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__3(lean_object* v_toPure_2871_, lean_object* v_cls_2872_, lean_object* v_____do__lift_2873_, lean_object* v_____do__lift_2874_){
_start:
{
uint8_t v_hasTrace_2875_; 
v_hasTrace_2875_ = lean_ctor_get_uint8(v_____do__lift_2874_, sizeof(void*)*1);
if (v_hasTrace_2875_ == 0)
{
lean_object* v___x_2876_; lean_object* v___x_2877_; 
lean_dec(v_cls_2872_);
v___x_2876_ = lean_box(v_hasTrace_2875_);
v___x_2877_ = lean_apply_2(v_toPure_2871_, lean_box(0), v___x_2876_);
return v___x_2877_;
}
else
{
lean_object* v___x_2878_; lean_object* v___x_2879_; uint8_t v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; 
v___x_2878_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__27));
v___x_2879_ = l_Lean_Name_append(v___x_2878_, v_cls_2872_);
v___x_2880_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_2873_, v_____do__lift_2874_, v___x_2879_);
lean_dec(v___x_2879_);
v___x_2881_ = lean_box(v___x_2880_);
v___x_2882_ = lean_apply_2(v_toPure_2871_, lean_box(0), v___x_2881_);
return v___x_2882_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__3___boxed(lean_object* v_toPure_2883_, lean_object* v_cls_2884_, lean_object* v_____do__lift_2885_, lean_object* v_____do__lift_2886_){
_start:
{
lean_object* v_res_2887_; 
v_res_2887_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__3(v_toPure_2883_, v_cls_2884_, v_____do__lift_2885_, v_____do__lift_2886_);
lean_dec_ref(v_____do__lift_2886_);
lean_dec_ref(v_____do__lift_2885_);
return v_res_2887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__4(lean_object* v_inst_2888_, lean_object* v_toPure_2889_, lean_object* v_cls_2890_, lean_object* v_toBind_2891_, lean_object* v_____do__lift_2892_){
_start:
{
lean_object* v_getOptionsUnrestricted_2893_; lean_object* v___f_2894_; lean_object* v___x_2895_; 
v_getOptionsUnrestricted_2893_ = lean_ctor_get(v_inst_2888_, 1);
lean_inc(v_getOptionsUnrestricted_2893_);
lean_dec_ref(v_inst_2888_);
v___f_2894_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_2894_, 0, v_toPure_2889_);
lean_closure_set(v___f_2894_, 1, v_cls_2890_);
lean_closure_set(v___f_2894_, 2, v_____do__lift_2892_);
v___x_2895_ = lean_apply_4(v_toBind_2891_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_2893_, v___f_2894_);
return v___x_2895_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1(void){
_start:
{
lean_object* v___x_2897_; lean_object* v___x_2898_; 
v___x_2897_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__0));
v___x_2898_ = l_Lean_stringToMessageData(v___x_2897_);
return v___x_2898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5(lean_object* v_toPure_2899_, lean_object* v_a_2900_, lean_object* v___y_2901_, lean_object* v_inst_2902_, lean_object* v_inst_2903_, lean_object* v_inst_2904_, lean_object* v_inst_2905_, lean_object* v_cls_2906_, uint8_t v_____do__lift_2907_){
_start:
{
if (v_____do__lift_2907_ == 0)
{
lean_object* v___x_2908_; lean_object* v___x_2909_; 
lean_dec(v_cls_2906_);
lean_dec(v_inst_2905_);
lean_dec_ref(v_inst_2904_);
lean_dec_ref(v_inst_2903_);
lean_dec_ref(v_inst_2902_);
lean_dec_ref(v___y_2901_);
lean_dec_ref(v_a_2900_);
v___x_2908_ = lean_box(0);
v___x_2909_ = lean_apply_2(v_toPure_2899_, lean_box(0), v___x_2908_);
return v___x_2909_;
}
else
{
lean_object* v_type_2910_; lean_object* v_type_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; 
lean_dec(v_toPure_2899_);
v_type_2910_ = lean_ctor_get(v_a_2900_, 1);
lean_inc_ref(v_type_2910_);
lean_dec_ref(v_a_2900_);
v_type_2911_ = lean_ctor_get(v___y_2901_, 1);
lean_inc_ref(v_type_2911_);
lean_dec_ref(v___y_2901_);
v___x_2912_ = l_Lean_MessageData_ofExpr(v_type_2910_);
v___x_2913_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
v___x_2914_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2914_, 0, v___x_2912_);
lean_ctor_set(v___x_2914_, 1, v___x_2913_);
v___x_2915_ = l_Lean_MessageData_ofExpr(v_type_2911_);
v___x_2916_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2914_);
lean_ctor_set(v___x_2916_, 1, v___x_2915_);
v___x_2917_ = l_Lean_addTrace___redArg(v_inst_2902_, v_inst_2903_, v_inst_2904_, v_inst_2905_, v_cls_2906_, v___x_2916_);
return v___x_2917_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___boxed(lean_object* v_toPure_2918_, lean_object* v_a_2919_, lean_object* v___y_2920_, lean_object* v_inst_2921_, lean_object* v_inst_2922_, lean_object* v_inst_2923_, lean_object* v_inst_2924_, lean_object* v_cls_2925_, lean_object* v_____do__lift_2926_){
_start:
{
uint8_t v_____do__lift_2982__boxed_2927_; lean_object* v_res_2928_; 
v_____do__lift_2982__boxed_2927_ = lean_unbox(v_____do__lift_2926_);
v_res_2928_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5(v_toPure_2918_, v_a_2919_, v___y_2920_, v_inst_2921_, v_inst_2922_, v_inst_2923_, v_inst_2924_, v_cls_2925_, v_____do__lift_2982__boxed_2927_);
return v_res_2928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__6(lean_object* v_inst_2929_, lean_object* v_inst_2930_, lean_object* v_toPure_2931_, lean_object* v_toBind_2932_, lean_object* v_a_2933_, lean_object* v_inst_2934_, lean_object* v_inst_2935_, lean_object* v_inst_2936_, lean_object* v_x_2937_, lean_object* v___y_2938_){
_start:
{
lean_object* v_getInheritedTraceOptions_2939_; lean_object* v_cls_2940_; lean_object* v___f_2941_; lean_object* v___f_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; 
v_getInheritedTraceOptions_2939_ = lean_ctor_get(v_inst_2929_, 2);
lean_inc(v_getInheritedTraceOptions_2939_);
v_cls_2940_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
lean_inc_n(v_toBind_2932_, 2);
lean_inc(v_toPure_2931_);
v___f_2941_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__4), 5, 4);
lean_closure_set(v___f_2941_, 0, v_inst_2930_);
lean_closure_set(v___f_2941_, 1, v_toPure_2931_);
lean_closure_set(v___f_2941_, 2, v_cls_2940_);
lean_closure_set(v___f_2941_, 3, v_toBind_2932_);
v___f_2942_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___boxed), 9, 8);
lean_closure_set(v___f_2942_, 0, v_toPure_2931_);
lean_closure_set(v___f_2942_, 1, v_a_2933_);
lean_closure_set(v___f_2942_, 2, v___y_2938_);
lean_closure_set(v___f_2942_, 3, v_inst_2934_);
lean_closure_set(v___f_2942_, 4, v_inst_2929_);
lean_closure_set(v___f_2942_, 5, v_inst_2935_);
lean_closure_set(v___f_2942_, 6, v_inst_2936_);
lean_closure_set(v___f_2942_, 7, v_cls_2940_);
v___x_2943_ = lean_apply_4(v_toBind_2932_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_2939_, v___f_2941_);
v___x_2944_ = lean_apply_4(v_toBind_2932_, lean_box(0), lean_box(0), v___x_2943_, v___f_2942_);
return v___x_2944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__11(lean_object* v_toPure_2945_, lean_object* v_res_2946_, lean_object* v_____r_2947_){
_start:
{
lean_object* v___x_2948_; 
v___x_2948_ = lean_apply_2(v_toPure_2945_, lean_box(0), v_res_2946_);
return v___x_2948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7(lean_object* v_inst_2949_, lean_object* v_toBind_2950_, lean_object* v___f_2951_, lean_object* v_____r_2952_){
_start:
{
lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; 
v___x_2953_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___boxed), 12, 0);
v___x_2954_ = lean_apply_2(v_inst_2949_, lean_box(0), v___x_2953_);
v___x_2955_ = lean_apply_4(v_toBind_2950_, lean_box(0), lean_box(0), v___x_2954_, v___f_2951_);
return v___x_2955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10(lean_object* v___f_2956_, lean_object* v_____r_2957_){
_start:
{
lean_object* v___x_2958_; 
v___x_2958_ = lean_apply_1(v___f_2956_, v_____r_2957_);
return v___x_2958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__12(lean_object* v___f_2959_, lean_object* v_type_2960_, lean_object* v_type_2961_, lean_object* v_inst_2962_, lean_object* v_inst_2963_, lean_object* v_inst_2964_, lean_object* v_inst_2965_, lean_object* v_cls_2966_, lean_object* v_toBind_2967_, lean_object* v___f_2968_, uint8_t v_____do__lift_2969_){
_start:
{
if (v_____do__lift_2969_ == 0)
{
lean_object* v___x_2970_; lean_object* v___x_2971_; 
lean_dec(v___f_2968_);
lean_dec(v_toBind_2967_);
lean_dec(v_cls_2966_);
lean_dec(v_inst_2965_);
lean_dec_ref(v_inst_2964_);
lean_dec_ref(v_inst_2963_);
lean_dec_ref(v_inst_2962_);
lean_dec_ref(v_type_2961_);
lean_dec_ref(v_type_2960_);
v___x_2970_ = lean_box(0);
v___x_2971_ = lean_apply_1(v___f_2959_, v___x_2970_);
return v___x_2971_;
}
else
{
lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; 
lean_dec(v___f_2959_);
v___x_2972_ = l_Lean_MessageData_ofExpr(v_type_2960_);
v___x_2973_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
v___x_2974_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2974_, 0, v___x_2972_);
lean_ctor_set(v___x_2974_, 1, v___x_2973_);
v___x_2975_ = l_Lean_MessageData_ofExpr(v_type_2961_);
v___x_2976_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2976_, 0, v___x_2974_);
lean_ctor_set(v___x_2976_, 1, v___x_2975_);
v___x_2977_ = l_Lean_addTrace___redArg(v_inst_2962_, v_inst_2963_, v_inst_2964_, v_inst_2965_, v_cls_2966_, v___x_2976_);
v___x_2978_ = lean_apply_4(v_toBind_2967_, lean_box(0), lean_box(0), v___x_2977_, v___f_2968_);
return v___x_2978_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__12___boxed(lean_object* v___f_2979_, lean_object* v_type_2980_, lean_object* v_type_2981_, lean_object* v_inst_2982_, lean_object* v_inst_2983_, lean_object* v_inst_2984_, lean_object* v_inst_2985_, lean_object* v_cls_2986_, lean_object* v_toBind_2987_, lean_object* v___f_2988_, lean_object* v_____do__lift_2989_){
_start:
{
uint8_t v_____do__lift_3082__boxed_2990_; lean_object* v_res_2991_; 
v_____do__lift_3082__boxed_2990_ = lean_unbox(v_____do__lift_2989_);
v_res_2991_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__12(v___f_2979_, v_type_2980_, v_type_2981_, v_inst_2982_, v_inst_2983_, v_inst_2984_, v_inst_2985_, v_cls_2986_, v_toBind_2987_, v___f_2988_, v_____do__lift_3082__boxed_2990_);
return v_res_2991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__13(lean_object* v_toPure_2992_, lean_object* v_inst_2993_, lean_object* v_toBind_2994_, lean_object* v_inst_2995_, lean_object* v___f_2996_, lean_object* v_a_2997_, lean_object* v_inst_2998_, lean_object* v_inst_2999_, lean_object* v_inst_3000_, lean_object* v_inst_3001_, lean_object* v___f_3002_, lean_object* v_res_3003_){
_start:
{
lean_object* v___x_3004_; lean_object* v_zero_3005_; uint8_t v_isZero_3006_; 
v___x_3004_ = lean_array_get_size(v_res_3003_);
v_zero_3005_ = lean_unsigned_to_nat(0u);
v_isZero_3006_ = lean_nat_dec_eq(v___x_3004_, v_zero_3005_);
if (v_isZero_3006_ == 1)
{
lean_object* v___f_3007_; lean_object* v___f_3008_; lean_object* v___x_3009_; uint8_t v___x_3010_; 
lean_dec(v___f_3002_);
lean_dec(v_inst_3001_);
lean_dec_ref(v_inst_3000_);
lean_dec_ref(v_inst_2999_);
lean_dec_ref(v_inst_2998_);
lean_dec_ref(v_a_2997_);
lean_inc_ref(v_res_3003_);
lean_inc(v_toPure_2992_);
v___f_3007_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__11), 3, 2);
lean_closure_set(v___f_3007_, 0, v_toPure_2992_);
lean_closure_set(v___f_3007_, 1, v_res_3003_);
lean_inc(v_toBind_2994_);
v___f_3008_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7), 4, 3);
lean_closure_set(v___f_3008_, 0, v_inst_2993_);
lean_closure_set(v___f_3008_, 1, v_toBind_2994_);
lean_closure_set(v___f_3008_, 2, v___f_3007_);
v___x_3009_ = lean_box(0);
v___x_3010_ = lean_nat_dec_lt(v_zero_3005_, v___x_3004_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; lean_object* v___x_3012_; 
lean_dec_ref(v_res_3003_);
lean_dec(v___f_2996_);
lean_dec_ref(v_inst_2995_);
v___x_3011_ = lean_apply_2(v_toPure_2992_, lean_box(0), v___x_3009_);
v___x_3012_ = lean_apply_4(v_toBind_2994_, lean_box(0), lean_box(0), v___x_3011_, v___f_3008_);
return v___x_3012_;
}
else
{
size_t v___x_3013_; size_t v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; 
lean_dec(v_toPure_2992_);
v___x_3013_ = ((size_t)0ULL);
v___x_3014_ = lean_usize_of_nat(v___x_3004_);
v___x_3015_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_2995_, v___f_2996_, v_res_3003_, v___x_3013_, v___x_3014_, v___x_3009_);
v___x_3016_ = lean_apply_4(v_toBind_2994_, lean_box(0), lean_box(0), v___x_3015_, v___f_3008_);
return v___x_3016_;
}
}
else
{
lean_object* v_one_3017_; lean_object* v_n_3018_; uint8_t v_isZero_3019_; 
lean_dec(v___f_2996_);
v_one_3017_ = lean_unsigned_to_nat(1u);
v_n_3018_ = lean_nat_sub(v___x_3004_, v_one_3017_);
v_isZero_3019_ = lean_nat_dec_eq(v_n_3018_, v_zero_3005_);
lean_dec(v_n_3018_);
if (v_isZero_3019_ == 1)
{
lean_object* v_newHyp_3020_; lean_object* v_type_3021_; lean_object* v_type_3022_; uint8_t v___x_3023_; 
lean_dec(v___f_3002_);
v_newHyp_3020_ = lean_array_fget_borrowed(v_res_3003_, v_zero_3005_);
v_type_3021_ = lean_ctor_get(v_newHyp_3020_, 1);
v_type_3022_ = lean_ctor_get(v_a_2997_, 1);
lean_inc_ref(v_type_3022_);
lean_dec_ref(v_a_2997_);
v___x_3023_ = lean_expr_eqv(v_type_3021_, v_type_3022_);
if (v___x_3023_ == 0)
{
lean_object* v_getInheritedTraceOptions_3024_; lean_object* v___f_3025_; lean_object* v___f_3026_; lean_object* v___f_3027_; lean_object* v_cls_3028_; lean_object* v___f_3029_; lean_object* v___f_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; 
lean_inc_ref(v_type_3021_);
v_getInheritedTraceOptions_3024_ = lean_ctor_get(v_inst_2998_, 2);
lean_inc(v_getInheritedTraceOptions_3024_);
lean_inc(v_toPure_2992_);
v___f_3025_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__11), 3, 2);
lean_closure_set(v___f_3025_, 0, v_toPure_2992_);
lean_closure_set(v___f_3025_, 1, v_res_3003_);
lean_inc_n(v_toBind_2994_, 4);
v___f_3026_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7), 4, 3);
lean_closure_set(v___f_3026_, 0, v_inst_2993_);
lean_closure_set(v___f_3026_, 1, v_toBind_2994_);
lean_closure_set(v___f_3026_, 2, v___f_3025_);
lean_inc_ref(v___f_3026_);
v___f_3027_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10), 2, 1);
lean_closure_set(v___f_3027_, 0, v___f_3026_);
v_cls_3028_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___f_3029_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__4), 5, 4);
lean_closure_set(v___f_3029_, 0, v_inst_2999_);
lean_closure_set(v___f_3029_, 1, v_toPure_2992_);
lean_closure_set(v___f_3029_, 2, v_cls_3028_);
lean_closure_set(v___f_3029_, 3, v_toBind_2994_);
v___f_3030_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__12___boxed), 11, 10);
lean_closure_set(v___f_3030_, 0, v___f_3026_);
lean_closure_set(v___f_3030_, 1, v_type_3022_);
lean_closure_set(v___f_3030_, 2, v_type_3021_);
lean_closure_set(v___f_3030_, 3, v_inst_2995_);
lean_closure_set(v___f_3030_, 4, v_inst_2998_);
lean_closure_set(v___f_3030_, 5, v_inst_3000_);
lean_closure_set(v___f_3030_, 6, v_inst_3001_);
lean_closure_set(v___f_3030_, 7, v_cls_3028_);
lean_closure_set(v___f_3030_, 8, v_toBind_2994_);
lean_closure_set(v___f_3030_, 9, v___f_3027_);
v___x_3031_ = lean_apply_4(v_toBind_2994_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_3024_, v___f_3029_);
v___x_3032_ = lean_apply_4(v_toBind_2994_, lean_box(0), lean_box(0), v___x_3031_, v___f_3030_);
return v___x_3032_;
}
else
{
lean_object* v___x_3033_; 
lean_dec_ref(v_type_3022_);
lean_dec(v_inst_3001_);
lean_dec_ref(v_inst_3000_);
lean_dec_ref(v_inst_2999_);
lean_dec_ref(v_inst_2998_);
lean_dec_ref(v_inst_2995_);
lean_dec(v_toBind_2994_);
lean_dec(v_inst_2993_);
v___x_3033_ = lean_apply_2(v_toPure_2992_, lean_box(0), v_res_3003_);
return v___x_3033_;
}
}
else
{
lean_object* v___f_3034_; lean_object* v___f_3035_; lean_object* v___x_3036_; uint8_t v___x_3037_; 
lean_dec(v_inst_3001_);
lean_dec_ref(v_inst_3000_);
lean_dec_ref(v_inst_2999_);
lean_dec_ref(v_inst_2998_);
lean_dec_ref(v_a_2997_);
lean_inc_ref(v_res_3003_);
lean_inc(v_toPure_2992_);
v___f_3034_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__11), 3, 2);
lean_closure_set(v___f_3034_, 0, v_toPure_2992_);
lean_closure_set(v___f_3034_, 1, v_res_3003_);
lean_inc(v_toBind_2994_);
v___f_3035_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7), 4, 3);
lean_closure_set(v___f_3035_, 0, v_inst_2993_);
lean_closure_set(v___f_3035_, 1, v_toBind_2994_);
lean_closure_set(v___f_3035_, 2, v___f_3034_);
v___x_3036_ = lean_box(0);
v___x_3037_ = lean_nat_dec_lt(v_zero_3005_, v___x_3004_);
if (v___x_3037_ == 0)
{
lean_object* v___x_3038_; lean_object* v___x_3039_; 
lean_dec_ref(v_res_3003_);
lean_dec(v___f_3002_);
lean_dec_ref(v_inst_2995_);
v___x_3038_ = lean_apply_2(v_toPure_2992_, lean_box(0), v___x_3036_);
v___x_3039_ = lean_apply_4(v_toBind_2994_, lean_box(0), lean_box(0), v___x_3038_, v___f_3035_);
return v___x_3039_;
}
else
{
size_t v___x_3040_; size_t v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; 
lean_dec(v_toPure_2992_);
v___x_3040_ = ((size_t)0ULL);
v___x_3041_ = lean_usize_of_nat(v___x_3004_);
v___x_3042_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_2995_, v___f_3002_, v_res_3003_, v___x_3040_, v___x_3041_, v___x_3036_);
v___x_3043_ = lean_apply_4(v_toBind_2994_, lean_box(0), lean_box(0), v___x_3042_, v___f_3035_);
return v___x_3043_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__8(lean_object* v_bs_3044_, lean_object* v_toPure_3045_, lean_object* v_____do__lift_3046_){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; 
v___x_3047_ = l_Array_append___redArg(v_bs_3044_, v_____do__lift_3046_);
v___x_3048_ = lean_apply_2(v_toPure_3045_, lean_box(0), v___x_3047_);
return v___x_3048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__8___boxed(lean_object* v_bs_3049_, lean_object* v_toPure_3050_, lean_object* v_____do__lift_3051_){
_start:
{
lean_object* v_res_3052_; 
v_res_3052_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__8(v_bs_3049_, v_toPure_3050_, v_____do__lift_3051_);
lean_dec_ref(v_____do__lift_3051_);
return v_res_3052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__9(lean_object* v_inst_3053_, lean_object* v_inst_3054_, lean_object* v_toPure_3055_, lean_object* v_toBind_3056_, lean_object* v_inst_3057_, lean_object* v_inst_3058_, lean_object* v_inst_3059_, lean_object* v_inst_3060_, lean_object* v_f_3061_, lean_object* v_bs_3062_, lean_object* v_a_3063_){
_start:
{
lean_object* v___f_3064_; lean_object* v___f_3065_; lean_object* v___f_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; 
lean_inc(v_inst_3059_);
lean_inc_ref(v_inst_3058_);
lean_inc_ref(v_inst_3057_);
lean_inc_ref_n(v_a_3063_, 2);
lean_inc_n(v_toBind_3056_, 3);
lean_inc_n(v_toPure_3055_, 2);
lean_inc_ref(v_inst_3054_);
lean_inc_ref(v_inst_3053_);
v___f_3064_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__6), 10, 8);
lean_closure_set(v___f_3064_, 0, v_inst_3053_);
lean_closure_set(v___f_3064_, 1, v_inst_3054_);
lean_closure_set(v___f_3064_, 2, v_toPure_3055_);
lean_closure_set(v___f_3064_, 3, v_toBind_3056_);
lean_closure_set(v___f_3064_, 4, v_a_3063_);
lean_closure_set(v___f_3064_, 5, v_inst_3057_);
lean_closure_set(v___f_3064_, 6, v_inst_3058_);
lean_closure_set(v___f_3064_, 7, v_inst_3059_);
lean_inc_ref(v___f_3064_);
v___f_3065_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__13), 12, 11);
lean_closure_set(v___f_3065_, 0, v_toPure_3055_);
lean_closure_set(v___f_3065_, 1, v_inst_3060_);
lean_closure_set(v___f_3065_, 2, v_toBind_3056_);
lean_closure_set(v___f_3065_, 3, v_inst_3057_);
lean_closure_set(v___f_3065_, 4, v___f_3064_);
lean_closure_set(v___f_3065_, 5, v_a_3063_);
lean_closure_set(v___f_3065_, 6, v_inst_3053_);
lean_closure_set(v___f_3065_, 7, v_inst_3054_);
lean_closure_set(v___f_3065_, 8, v_inst_3058_);
lean_closure_set(v___f_3065_, 9, v_inst_3059_);
lean_closure_set(v___f_3065_, 10, v___f_3064_);
v___f_3066_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__8___boxed), 3, 2);
lean_closure_set(v___f_3066_, 0, v_bs_3062_);
lean_closure_set(v___f_3066_, 1, v_toPure_3055_);
v___x_3067_ = lean_apply_1(v_f_3061_, v_a_3063_);
v___x_3068_ = lean_apply_4(v_toBind_3056_, lean_box(0), lean_box(0), v___x_3067_, v___f_3065_);
v___x_3069_ = lean_apply_4(v_toBind_3056_, lean_box(0), lean_box(0), v___x_3068_, v___f_3066_);
return v___x_3069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__14(lean_object* v_hyps_3070_, lean_object* v_toPure_3071_, lean_object* v_toBind_3072_, lean_object* v___f_3073_, lean_object* v_inst_3074_, lean_object* v___f_3075_, lean_object* v_____r_3076_){
_start:
{
lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; uint8_t v___x_3080_; 
v___x_3077_ = lean_unsigned_to_nat(0u);
v___x_3078_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__0));
v___x_3079_ = lean_array_get_size(v_hyps_3070_);
v___x_3080_ = lean_nat_dec_lt(v___x_3077_, v___x_3079_);
if (v___x_3080_ == 0)
{
lean_object* v___x_3081_; lean_object* v___x_3082_; 
lean_dec(v___f_3075_);
lean_dec_ref(v_inst_3074_);
lean_dec_ref(v_hyps_3070_);
v___x_3081_ = lean_apply_2(v_toPure_3071_, lean_box(0), v___x_3078_);
v___x_3082_ = lean_apply_4(v_toBind_3072_, lean_box(0), lean_box(0), v___x_3081_, v___f_3073_);
return v___x_3082_;
}
else
{
size_t v___x_3083_; size_t v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; 
lean_dec(v_toPure_3071_);
v___x_3083_ = ((size_t)0ULL);
v___x_3084_ = lean_usize_of_nat(v___x_3079_);
v___x_3085_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3074_, v___f_3075_, v_hyps_3070_, v___x_3083_, v___x_3084_, v___x_3078_);
v___x_3086_ = lean_apply_4(v_toBind_3072_, lean_box(0), lean_box(0), v___x_3085_, v___f_3073_);
return v___x_3086_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__15(lean_object* v_toPure_3087_, lean_object* v_toBind_3088_, lean_object* v___f_3089_, lean_object* v_inst_3090_, lean_object* v___f_3091_, lean_object* v_inst_3092_, lean_object* v___f_3093_, lean_object* v_hyps_3094_){
_start:
{
lean_object* v___f_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; 
lean_inc(v_toBind_3088_);
v___f_3095_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__14), 7, 6);
lean_closure_set(v___f_3095_, 0, v_hyps_3094_);
lean_closure_set(v___f_3095_, 1, v_toPure_3087_);
lean_closure_set(v___f_3095_, 2, v_toBind_3088_);
lean_closure_set(v___f_3095_, 3, v___f_3089_);
lean_closure_set(v___f_3095_, 4, v_inst_3090_);
lean_closure_set(v___f_3095_, 5, v___f_3091_);
v___x_3096_ = lean_apply_2(v_inst_3092_, lean_box(0), v___f_3093_);
v___x_3097_ = lean_apply_4(v_toBind_3088_, lean_box(0), lean_box(0), v___x_3096_, v___f_3095_);
return v___x_3097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg(lean_object* v_inst_3099_, lean_object* v_inst_3100_, lean_object* v_inst_3101_, lean_object* v_inst_3102_, lean_object* v_inst_3103_, lean_object* v_inst_3104_, lean_object* v_f_3105_){
_start:
{
lean_object* v_toApplicative_3106_; lean_object* v_toBind_3107_; lean_object* v_toPure_3108_; lean_object* v___f_3109_; lean_object* v___f_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___f_3113_; lean_object* v___f_3114_; lean_object* v___x_3115_; 
v_toApplicative_3106_ = lean_ctor_get(v_inst_3099_, 0);
v_toBind_3107_ = lean_ctor_get(v_inst_3099_, 1);
lean_inc_n(v_toBind_3107_, 3);
v_toPure_3108_ = lean_ctor_get(v_toApplicative_3106_, 1);
lean_inc_n(v_toPure_3108_, 2);
lean_inc_n(v_inst_3104_, 3);
v___f_3109_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__1), 2, 1);
lean_closure_set(v___f_3109_, 0, v_inst_3104_);
v___f_3110_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___closed__0));
v___x_3111_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
v___x_3112_ = lean_apply_2(v_inst_3104_, lean_box(0), v___x_3111_);
lean_inc_ref(v_inst_3099_);
v___f_3113_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__9), 11, 9);
lean_closure_set(v___f_3113_, 0, v_inst_3100_);
lean_closure_set(v___f_3113_, 1, v_inst_3101_);
lean_closure_set(v___f_3113_, 2, v_toPure_3108_);
lean_closure_set(v___f_3113_, 3, v_toBind_3107_);
lean_closure_set(v___f_3113_, 4, v_inst_3099_);
lean_closure_set(v___f_3113_, 5, v_inst_3103_);
lean_closure_set(v___f_3113_, 6, v_inst_3102_);
lean_closure_set(v___f_3113_, 7, v_inst_3104_);
lean_closure_set(v___f_3113_, 8, v_f_3105_);
v___f_3114_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__15), 8, 7);
lean_closure_set(v___f_3114_, 0, v_toPure_3108_);
lean_closure_set(v___f_3114_, 1, v_toBind_3107_);
lean_closure_set(v___f_3114_, 2, v___f_3109_);
lean_closure_set(v___f_3114_, 3, v_inst_3099_);
lean_closure_set(v___f_3114_, 4, v___f_3113_);
lean_closure_set(v___f_3114_, 5, v_inst_3104_);
lean_closure_set(v___f_3114_, 6, v___f_3110_);
v___x_3115_ = lean_apply_4(v_toBind_3107_, lean_box(0), lean_box(0), v___x_3112_, v___f_3114_);
return v___x_3115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps(lean_object* v_m_3116_, lean_object* v_inst_3117_, lean_object* v_inst_3118_, lean_object* v_inst_3119_, lean_object* v_inst_3120_, lean_object* v_inst_3121_, lean_object* v_inst_3122_, lean_object* v_f_3123_){
_start:
{
lean_object* v_toApplicative_3124_; lean_object* v_toBind_3125_; lean_object* v_toPure_3126_; lean_object* v___f_3127_; lean_object* v___f_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___f_3131_; lean_object* v___f_3132_; lean_object* v___x_3133_; 
v_toApplicative_3124_ = lean_ctor_get(v_inst_3117_, 0);
v_toBind_3125_ = lean_ctor_get(v_inst_3117_, 1);
lean_inc_n(v_toBind_3125_, 3);
v_toPure_3126_ = lean_ctor_get(v_toApplicative_3124_, 1);
lean_inc_n(v_toPure_3126_, 2);
lean_inc_n(v_inst_3122_, 3);
v___f_3127_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__1), 2, 1);
lean_closure_set(v___f_3127_, 0, v_inst_3122_);
v___f_3128_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___closed__0));
v___x_3129_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
v___x_3130_ = lean_apply_2(v_inst_3122_, lean_box(0), v___x_3129_);
lean_inc_ref(v_inst_3117_);
v___f_3131_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__9), 11, 9);
lean_closure_set(v___f_3131_, 0, v_inst_3118_);
lean_closure_set(v___f_3131_, 1, v_inst_3119_);
lean_closure_set(v___f_3131_, 2, v_toPure_3126_);
lean_closure_set(v___f_3131_, 3, v_toBind_3125_);
lean_closure_set(v___f_3131_, 4, v_inst_3117_);
lean_closure_set(v___f_3131_, 5, v_inst_3121_);
lean_closure_set(v___f_3131_, 6, v_inst_3120_);
lean_closure_set(v___f_3131_, 7, v_inst_3122_);
lean_closure_set(v___f_3131_, 8, v_f_3123_);
v___f_3132_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__15), 8, 7);
lean_closure_set(v___f_3132_, 0, v_toPure_3126_);
lean_closure_set(v___f_3132_, 1, v_toBind_3125_);
lean_closure_set(v___f_3132_, 2, v___f_3127_);
lean_closure_set(v___f_3132_, 3, v_inst_3117_);
lean_closure_set(v___f_3132_, 4, v___f_3131_);
lean_closure_set(v___f_3132_, 5, v_inst_3122_);
lean_closure_set(v___f_3132_, 6, v___f_3128_);
v___x_3133_ = lean_apply_4(v_toBind_3125_, lean_box(0), lean_box(0), v___x_3130_, v___f_3132_);
return v___x_3133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__0(lean_object* v_toPure_3134_, lean_object* v_____r_3135_){
_start:
{
uint8_t v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; 
v___x_3136_ = 0;
v___x_3137_ = lean_box(v___x_3136_);
v___x_3138_ = lean_apply_2(v_toPure_3134_, lean_box(0), v___x_3137_);
return v___x_3138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__1(lean_object* v_snd_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_){
_start:
{
lean_object* v___x_3152_; lean_object* v_caches_3153_; lean_object* v_typeAnalysis_3154_; lean_object* v_target_3155_; uint8_t v_didChange_3156_; lean_object* v_eprBvProblem_3157_; lean_object* v___x_3159_; uint8_t v_isShared_3160_; uint8_t v_isSharedCheck_3167_; 
v___x_3152_ = lean_st_ref_take(v___y_3141_);
v_caches_3153_ = lean_ctor_get(v___x_3152_, 0);
v_typeAnalysis_3154_ = lean_ctor_get(v___x_3152_, 1);
v_target_3155_ = lean_ctor_get(v___x_3152_, 2);
v_didChange_3156_ = lean_ctor_get_uint8(v___x_3152_, sizeof(void*)*5);
v_eprBvProblem_3157_ = lean_ctor_get(v___x_3152_, 4);
v_isSharedCheck_3167_ = !lean_is_exclusive(v___x_3152_);
if (v_isSharedCheck_3167_ == 0)
{
lean_object* v_unused_3168_; 
v_unused_3168_ = lean_ctor_get(v___x_3152_, 3);
lean_dec(v_unused_3168_);
v___x_3159_ = v___x_3152_;
v_isShared_3160_ = v_isSharedCheck_3167_;
goto v_resetjp_3158_;
}
else
{
lean_inc(v_eprBvProblem_3157_);
lean_inc(v_target_3155_);
lean_inc(v_typeAnalysis_3154_);
lean_inc(v_caches_3153_);
lean_dec(v___x_3152_);
v___x_3159_ = lean_box(0);
v_isShared_3160_ = v_isSharedCheck_3167_;
goto v_resetjp_3158_;
}
v_resetjp_3158_:
{
lean_object* v___x_3161_; lean_object* v___x_3163_; 
v___x_3161_ = lean_box(0);
if (v_isShared_3160_ == 0)
{
lean_ctor_set(v___x_3159_, 3, v_snd_3139_);
v___x_3163_ = v___x_3159_;
goto v_reusejp_3162_;
}
else
{
lean_object* v_reuseFailAlloc_3166_; 
v_reuseFailAlloc_3166_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3166_, 0, v_caches_3153_);
lean_ctor_set(v_reuseFailAlloc_3166_, 1, v_typeAnalysis_3154_);
lean_ctor_set(v_reuseFailAlloc_3166_, 2, v_target_3155_);
lean_ctor_set(v_reuseFailAlloc_3166_, 3, v_snd_3139_);
lean_ctor_set(v_reuseFailAlloc_3166_, 4, v_eprBvProblem_3157_);
lean_ctor_set_uint8(v_reuseFailAlloc_3166_, sizeof(void*)*5, v_didChange_3156_);
v___x_3163_ = v_reuseFailAlloc_3166_;
goto v_reusejp_3162_;
}
v_reusejp_3162_:
{
lean_object* v___x_3164_; uint8_t v_tag_3165_; 
v___x_3164_ = lean_st_ref_put(v___y_3141_, v___x_3163_);
v_tag_3165_ = 0;
struct lean_results_1 _res = {v___x_3161_, v_tag_3165_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__1___boxed(lean_object* v_snd_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_){
_start:
{
lean_object* v_res_3182_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__1(v_snd_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v_res_3182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3182_, 0, _res.v0);
}
lean_dec(v___y_3180_);
lean_dec_ref(v___y_3179_);
lean_dec(v___y_3178_);
lean_dec_ref(v___y_3177_);
lean_dec(v___y_3176_);
lean_dec_ref(v___y_3175_);
lean_dec(v___y_3174_);
lean_dec_ref(v___y_3173_);
lean_dec(v___y_3172_);
lean_dec(v___y_3171_);
lean_dec_ref(v___y_3170_);
return v_res_3182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__2(lean_object* v_inst_3183_, lean_object* v_toBind_3184_, lean_object* v___f_3185_, lean_object* v_toPure_3186_, lean_object* v_____s_3187_){
_start:
{
lean_object* v_fst_3188_; 
v_fst_3188_ = lean_ctor_get(v_____s_3187_, 0);
if (!lean_is_scalar(v_fst_3188_))
{
lean_object* v_val_3193_; lean_object* v___x_3194_; 
lean_inc_ref(v_fst_3188_);
lean_dec_ref(v_____s_3187_);
lean_dec(v___f_3185_);
lean_dec(v_toBind_3184_);
lean_dec(v_inst_3183_);
v_val_3193_ = lean_ctor_get(v_fst_3188_, 0);
lean_inc(v_val_3193_);
lean_dec_ref_known(v_fst_3188_, 1);
v___x_3194_ = lean_apply_2(v_toPure_3186_, lean_box(0), v_val_3193_);
return v___x_3194_;
}
else
{
lean_object* v_snd_3189_; lean_object* v___f_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; 
lean_dec(v_toPure_3186_);
v_snd_3189_ = lean_ctor_get(v_____s_3187_, 1);
lean_inc(v_snd_3189_);
lean_dec_ref(v_____s_3187_);
v___f_3190_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__1___boxed), 13, 1);
lean_closure_set(v___f_3190_, 0, v_snd_3189_);
v___x_3191_ = lean_apply_2(v_inst_3183_, lean_box(0), v___f_3190_);
v___x_3192_ = lean_apply_4(v_toBind_3184_, lean_box(0), lean_box(0), v___x_3191_, v___f_3185_);
return v___x_3192_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__3(lean_object* v_toPure_3195_, lean_object* v_____do__lift_3196_){
_start:
{
lean_object* v___x_3197_; 
v___x_3197_ = lean_apply_2(v_toPure_3195_, lean_box(0), v_____do__lift_3196_);
return v___x_3197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4(lean_object* v_toPure_3198_, lean_object* v_next_3199_, lean_object* v_G_3200_, lean_object* v_____do__lift_3201_){
_start:
{
if (lean_ptr_tag(v_____do__lift_3201_) == 0)
{
lean_object* v_a_3202_; lean_object* v___x_3203_; 
lean_dec(v_G_3200_);
v_a_3202_ = lean_ctor_get(v_____do__lift_3201_, 0);
lean_inc(v_a_3202_);
lean_dec_ref_known(v_____do__lift_3201_, 1);
v___x_3203_ = lean_apply_2(v_toPure_3198_, lean_box(0), v_a_3202_);
return v___x_3203_;
}
else
{
lean_object* v_a_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; 
lean_dec(v_toPure_3198_);
v_a_3204_ = lean_ctor_get(v_____do__lift_3201_, 0);
lean_inc(v_a_3204_);
lean_dec_ref_known(v_____do__lift_3201_, 1);
v___x_3205_ = lean_unsigned_to_nat(1u);
v___x_3206_ = lean_nat_add(v_next_3199_, v___x_3205_);
v___x_3207_ = lean_apply_4(v_G_3200_, v___x_3206_, v_a_3204_, lean_box(0), lean_box(0));
return v___x_3207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4___boxed(lean_object* v_toPure_3208_, lean_object* v_next_3209_, lean_object* v_G_3210_, lean_object* v_____do__lift_3211_){
_start:
{
lean_object* v_res_3212_; 
v_res_3212_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4(v_toPure_3208_, v_next_3209_, v_G_3210_, v_____do__lift_3211_);
lean_dec(v_next_3209_);
return v_res_3212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5(uint8_t v___x_3213_, lean_object* v_snd_3214_, lean_object* v_toPure_3215_, lean_object* v_____r_3216_){
_start:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; 
v___x_3217_ = lean_box(v___x_3213_);
v___x_3218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3218_, 0, v___x_3217_);
v___x_3219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3219_, 0, v___x_3218_);
lean_ctor_set(v___x_3219_, 1, v_snd_3214_);
v___x_3220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3220_, 0, v___x_3219_);
v___x_3221_ = lean_apply_2(v_toPure_3215_, lean_box(0), v___x_3220_);
return v___x_3221_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5___boxed(lean_object* v___x_3222_, lean_object* v_snd_3223_, lean_object* v_toPure_3224_, lean_object* v_____r_3225_){
_start:
{
uint8_t v___x_1711__boxed_3226_; lean_object* v_res_3227_; 
v___x_1711__boxed_3226_ = lean_unbox(v___x_3222_);
v_res_3227_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5(v___x_1711__boxed_3226_, v_snd_3223_, v_toPure_3224_, v_____r_3225_);
return v_res_3227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__6(lean_object* v_snd_3228_, lean_object* v_newHyp_3229_, lean_object* v___x_3230_, lean_object* v_toPure_3231_, lean_object* v_____r_3232_){
_start:
{
lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; 
v___x_3233_ = lean_array_push(v_snd_3228_, v_newHyp_3229_);
v___x_3234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3234_, 0, v___x_3230_);
lean_ctor_set(v___x_3234_, 1, v___x_3233_);
v___x_3235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3235_, 0, v___x_3234_);
v___x_3236_ = lean_apply_2(v_toPure_3231_, lean_box(0), v___x_3235_);
return v___x_3236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__10(lean_object* v_toPure_3237_, lean_object* v___x_3238_, lean_object* v_____do__lift_3239_, lean_object* v_____do__lift_3240_){
_start:
{
uint8_t v_hasTrace_3241_; 
v_hasTrace_3241_ = lean_ctor_get_uint8(v_____do__lift_3240_, sizeof(void*)*1);
if (v_hasTrace_3241_ == 0)
{
lean_object* v___x_3242_; lean_object* v___x_3243_; 
lean_dec(v___x_3238_);
v___x_3242_ = lean_box(v_hasTrace_3241_);
v___x_3243_ = lean_apply_2(v_toPure_3237_, lean_box(0), v___x_3242_);
return v___x_3243_;
}
else
{
lean_object* v___x_3244_; lean_object* v___x_3245_; uint8_t v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; 
v___x_3244_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__27));
v___x_3245_ = l_Lean_Name_append(v___x_3244_, v___x_3238_);
v___x_3246_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_3239_, v_____do__lift_3240_, v___x_3245_);
lean_dec(v___x_3245_);
v___x_3247_ = lean_box(v___x_3246_);
v___x_3248_ = lean_apply_2(v_toPure_3237_, lean_box(0), v___x_3247_);
return v___x_3248_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__10___boxed(lean_object* v_toPure_3249_, lean_object* v___x_3250_, lean_object* v_____do__lift_3251_, lean_object* v_____do__lift_3252_){
_start:
{
lean_object* v_res_3253_; 
v_res_3253_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__10(v_toPure_3249_, v___x_3250_, v_____do__lift_3251_, v_____do__lift_3252_);
lean_dec_ref(v_____do__lift_3252_);
lean_dec_ref(v_____do__lift_3251_);
return v_res_3253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__7(lean_object* v_inst_3254_, lean_object* v_toPure_3255_, lean_object* v___x_3256_, lean_object* v_toBind_3257_, lean_object* v_____do__lift_3258_){
_start:
{
lean_object* v_getOptionsUnrestricted_3259_; lean_object* v___f_3260_; lean_object* v___x_3261_; 
v_getOptionsUnrestricted_3259_ = lean_ctor_get(v_inst_3254_, 1);
lean_inc(v_getOptionsUnrestricted_3259_);
lean_dec_ref(v_inst_3254_);
v___f_3260_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__10___boxed), 4, 3);
lean_closure_set(v___f_3260_, 0, v_toPure_3255_);
lean_closure_set(v___f_3260_, 1, v___x_3256_);
lean_closure_set(v___f_3260_, 2, v_____do__lift_3258_);
v___x_3261_ = lean_apply_4(v_toBind_3257_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_3259_, v___f_3260_);
return v___x_3261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8(lean_object* v___f_3262_, lean_object* v_type_3263_, lean_object* v_type_3264_, lean_object* v_inst_3265_, lean_object* v_inst_3266_, lean_object* v_toMonadRef_3267_, lean_object* v_inst_3268_, lean_object* v___x_3269_, lean_object* v_toBind_3270_, lean_object* v___f_3271_, uint8_t v_____do__lift_3272_){
_start:
{
if (v_____do__lift_3272_ == 0)
{
lean_object* v___x_3273_; lean_object* v___x_3274_; 
lean_dec(v___f_3271_);
lean_dec(v_toBind_3270_);
lean_dec(v___x_3269_);
lean_dec(v_inst_3268_);
lean_dec_ref(v_toMonadRef_3267_);
lean_dec_ref(v_inst_3266_);
lean_dec_ref(v_inst_3265_);
lean_dec_ref(v_type_3264_);
lean_dec_ref(v_type_3263_);
v___x_3273_ = lean_box(0);
v___x_3274_ = lean_apply_1(v___f_3262_, v___x_3273_);
return v___x_3274_;
}
else
{
lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; 
lean_dec(v___f_3262_);
v___x_3275_ = l_Lean_MessageData_ofExpr(v_type_3263_);
v___x_3276_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
v___x_3277_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3277_, 0, v___x_3275_);
lean_ctor_set(v___x_3277_, 1, v___x_3276_);
v___x_3278_ = l_Lean_MessageData_ofExpr(v_type_3264_);
v___x_3279_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3279_, 0, v___x_3277_);
lean_ctor_set(v___x_3279_, 1, v___x_3278_);
v___x_3280_ = l_Lean_addTrace___redArg(v_inst_3265_, v_inst_3266_, v_toMonadRef_3267_, v_inst_3268_, v___x_3269_, v___x_3279_);
v___x_3281_ = lean_apply_4(v_toBind_3270_, lean_box(0), lean_box(0), v___x_3280_, v___f_3271_);
return v___x_3281_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8___boxed(lean_object* v___f_3282_, lean_object* v_type_3283_, lean_object* v_type_3284_, lean_object* v_inst_3285_, lean_object* v_inst_3286_, lean_object* v_toMonadRef_3287_, lean_object* v_inst_3288_, lean_object* v___x_3289_, lean_object* v_toBind_3290_, lean_object* v___f_3291_, lean_object* v_____do__lift_3292_){
_start:
{
uint8_t v_____do__lift_1785__boxed_3293_; lean_object* v_res_3294_; 
v_____do__lift_1785__boxed_3293_ = lean_unbox(v_____do__lift_3292_);
v_res_3294_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8(v___f_3282_, v_type_3283_, v_type_3284_, v_inst_3285_, v_inst_3286_, v_toMonadRef_3287_, v_inst_3288_, v___x_3289_, v_toBind_3290_, v___f_3291_, v_____do__lift_1785__boxed_3293_);
return v_res_3294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__9(lean_object* v___x_3295_, lean_object* v_snd_3296_, lean_object* v___x_3297_, lean_object* v_toPure_3298_, lean_object* v_inst_3299_, lean_object* v_inst_3300_, lean_object* v_toBind_3301_, lean_object* v_inst_3302_, lean_object* v_inst_3303_, lean_object* v_toMonadRef_3304_, lean_object* v_inst_3305_, lean_object* v___f_3306_, lean_object* v_newHyp_3307_){
_start:
{
lean_object* v_type_3308_; lean_object* v_value_3309_; uint8_t v___x_3310_; 
v_type_3308_ = lean_ctor_get(v_newHyp_3307_, 1);
v_value_3309_ = lean_ctor_get(v_newHyp_3307_, 2);
v___x_3310_ = l_Lean_Expr_isFalse(v_type_3308_);
if (v___x_3310_ == 0)
{
lean_object* v_type_3311_; lean_object* v___f_3312_; uint8_t v___x_3313_; 
lean_dec(v___f_3306_);
v_type_3311_ = lean_ctor_get(v___x_3295_, 1);
lean_inc_ref(v_type_3311_);
lean_dec_ref(v___x_3295_);
lean_inc(v_toPure_3298_);
lean_inc(v___x_3297_);
lean_inc_ref(v_newHyp_3307_);
lean_inc(v_snd_3296_);
v___f_3312_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__6), 5, 4);
lean_closure_set(v___f_3312_, 0, v_snd_3296_);
lean_closure_set(v___f_3312_, 1, v_newHyp_3307_);
lean_closure_set(v___f_3312_, 2, v___x_3297_);
lean_closure_set(v___f_3312_, 3, v_toPure_3298_);
v___x_3313_ = lean_expr_eqv(v_type_3311_, v_type_3308_);
if (v___x_3313_ == 0)
{
lean_object* v_getInheritedTraceOptions_3314_; lean_object* v___f_3315_; lean_object* v___f_3316_; lean_object* v___f_3317_; lean_object* v___x_3318_; lean_object* v___f_3319_; lean_object* v___f_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; 
lean_inc_ref(v_type_3308_);
lean_dec_ref(v_newHyp_3307_);
lean_dec(v___x_3297_);
lean_dec(v_snd_3296_);
v_getInheritedTraceOptions_3314_ = lean_ctor_get(v_inst_3299_, 2);
lean_inc(v_getInheritedTraceOptions_3314_);
v___f_3315_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10), 2, 1);
lean_closure_set(v___f_3315_, 0, v___f_3312_);
lean_inc_n(v_toBind_3301_, 4);
v___f_3316_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7), 4, 3);
lean_closure_set(v___f_3316_, 0, v_inst_3300_);
lean_closure_set(v___f_3316_, 1, v_toBind_3301_);
lean_closure_set(v___f_3316_, 2, v___f_3315_);
lean_inc_ref(v___f_3316_);
v___f_3317_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10), 2, 1);
lean_closure_set(v___f_3317_, 0, v___f_3316_);
v___x_3318_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___f_3319_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__7), 5, 4);
lean_closure_set(v___f_3319_, 0, v_inst_3302_);
lean_closure_set(v___f_3319_, 1, v_toPure_3298_);
lean_closure_set(v___f_3319_, 2, v___x_3318_);
lean_closure_set(v___f_3319_, 3, v_toBind_3301_);
v___f_3320_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8___boxed), 11, 10);
lean_closure_set(v___f_3320_, 0, v___f_3316_);
lean_closure_set(v___f_3320_, 1, v_type_3311_);
lean_closure_set(v___f_3320_, 2, v_type_3308_);
lean_closure_set(v___f_3320_, 3, v_inst_3303_);
lean_closure_set(v___f_3320_, 4, v_inst_3299_);
lean_closure_set(v___f_3320_, 5, v_toMonadRef_3304_);
lean_closure_set(v___f_3320_, 6, v_inst_3305_);
lean_closure_set(v___f_3320_, 7, v___x_3318_);
lean_closure_set(v___f_3320_, 8, v_toBind_3301_);
lean_closure_set(v___f_3320_, 9, v___f_3317_);
v___x_3321_ = lean_apply_4(v_toBind_3301_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_3314_, v___f_3319_);
v___x_3322_ = lean_apply_4(v_toBind_3301_, lean_box(0), lean_box(0), v___x_3321_, v___f_3320_);
return v___x_3322_;
}
else
{
lean_object* v___x_3323_; lean_object* v___x_3324_; 
lean_dec_ref(v___f_3312_);
lean_dec_ref(v_type_3311_);
lean_dec(v_inst_3305_);
lean_dec_ref(v_toMonadRef_3304_);
lean_dec_ref(v_inst_3303_);
lean_dec_ref(v_inst_3302_);
lean_dec(v_toBind_3301_);
lean_dec(v_inst_3300_);
lean_dec_ref(v_inst_3299_);
v___x_3323_ = lean_box(0);
v___x_3324_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__6(v_snd_3296_, v_newHyp_3307_, v___x_3297_, v_toPure_3298_, v___x_3323_);
return v___x_3324_;
}
}
else
{
lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; 
lean_inc_ref(v_value_3309_);
lean_dec_ref(v_newHyp_3307_);
lean_dec(v_inst_3305_);
lean_dec_ref(v_toMonadRef_3304_);
lean_dec_ref(v_inst_3303_);
lean_dec_ref(v_inst_3302_);
lean_dec_ref(v_inst_3299_);
lean_dec(v_toPure_3298_);
lean_dec(v___x_3297_);
lean_dec(v_snd_3296_);
lean_dec_ref(v___x_3295_);
v___x_3325_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___boxed), 13, 1);
lean_closure_set(v___x_3325_, 0, v_value_3309_);
v___x_3326_ = lean_apply_2(v_inst_3300_, lean_box(0), v___x_3325_);
v___x_3327_ = lean_apply_4(v_toBind_3301_, lean_box(0), lean_box(0), v___x_3326_, v___f_3306_);
return v___x_3327_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__11(lean_object* v___x_3328_, lean_object* v_toPure_3329_, lean_object* v_hyps_3330_, lean_object* v___x_3331_, lean_object* v_inst_3332_, lean_object* v_inst_3333_, lean_object* v_toBind_3334_, lean_object* v_inst_3335_, lean_object* v_inst_3336_, lean_object* v_toMonadRef_3337_, lean_object* v_inst_3338_, lean_object* v_f_3339_, lean_object* v___f_3340_, lean_object* v_next_3341_, lean_object* v_acc_3342_, lean_object* v_h_3343_, lean_object* v_G_3344_){
_start:
{
uint8_t v___x_3345_; 
v___x_3345_ = lean_nat_dec_lt(v_next_3341_, v___x_3328_);
if (v___x_3345_ == 0)
{
lean_object* v___x_3346_; 
lean_dec(v_G_3344_);
lean_dec(v_next_3341_);
lean_dec(v___f_3340_);
lean_dec(v_f_3339_);
lean_dec(v_inst_3338_);
lean_dec_ref(v_toMonadRef_3337_);
lean_dec_ref(v_inst_3336_);
lean_dec_ref(v_inst_3335_);
lean_dec(v_toBind_3334_);
lean_dec(v_inst_3333_);
lean_dec_ref(v_inst_3332_);
lean_dec(v___x_3331_);
v___x_3346_ = lean_apply_2(v_toPure_3329_, lean_box(0), v_acc_3342_);
return v___x_3346_;
}
else
{
lean_object* v_snd_3347_; lean_object* v___f_3348_; lean_object* v___x_3349_; lean_object* v___f_3350_; lean_object* v___x_3351_; lean_object* v___f_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; 
v_snd_3347_ = lean_ctor_get(v_acc_3342_, 1);
lean_inc_n(v_snd_3347_, 2);
lean_dec_ref(v_acc_3342_);
lean_inc(v_next_3341_);
lean_inc_n(v_toPure_3329_, 2);
v___f_3348_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_3348_, 0, v_toPure_3329_);
lean_closure_set(v___f_3348_, 1, v_next_3341_);
lean_closure_set(v___f_3348_, 2, v_G_3344_);
v___x_3349_ = lean_box(v___x_3345_);
v___f_3350_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_3350_, 0, v___x_3349_);
lean_closure_set(v___f_3350_, 1, v_snd_3347_);
lean_closure_set(v___f_3350_, 2, v_toPure_3329_);
v___x_3351_ = lean_array_fget_borrowed(v_hyps_3330_, v_next_3341_);
lean_inc_n(v_toBind_3334_, 3);
lean_inc_n(v___x_3351_, 2);
v___f_3352_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__9), 13, 12);
lean_closure_set(v___f_3352_, 0, v___x_3351_);
lean_closure_set(v___f_3352_, 1, v_snd_3347_);
lean_closure_set(v___f_3352_, 2, v___x_3331_);
lean_closure_set(v___f_3352_, 3, v_toPure_3329_);
lean_closure_set(v___f_3352_, 4, v_inst_3332_);
lean_closure_set(v___f_3352_, 5, v_inst_3333_);
lean_closure_set(v___f_3352_, 6, v_toBind_3334_);
lean_closure_set(v___f_3352_, 7, v_inst_3335_);
lean_closure_set(v___f_3352_, 8, v_inst_3336_);
lean_closure_set(v___f_3352_, 9, v_toMonadRef_3337_);
lean_closure_set(v___f_3352_, 10, v_inst_3338_);
lean_closure_set(v___f_3352_, 11, v___f_3350_);
v___x_3353_ = lean_apply_2(v_f_3339_, v_next_3341_, v___x_3351_);
v___x_3354_ = lean_apply_4(v_toBind_3334_, lean_box(0), lean_box(0), v___x_3353_, v___f_3352_);
v___x_3355_ = lean_apply_4(v_toBind_3334_, lean_box(0), lean_box(0), v___x_3354_, v___f_3340_);
v___x_3356_ = lean_apply_4(v_toBind_3334_, lean_box(0), lean_box(0), v___x_3355_, v___f_3348_);
return v___x_3356_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__11___boxed(lean_object** _args){
lean_object* v___x_3357_ = _args[0];
lean_object* v_toPure_3358_ = _args[1];
lean_object* v_hyps_3359_ = _args[2];
lean_object* v___x_3360_ = _args[3];
lean_object* v_inst_3361_ = _args[4];
lean_object* v_inst_3362_ = _args[5];
lean_object* v_toBind_3363_ = _args[6];
lean_object* v_inst_3364_ = _args[7];
lean_object* v_inst_3365_ = _args[8];
lean_object* v_toMonadRef_3366_ = _args[9];
lean_object* v_inst_3367_ = _args[10];
lean_object* v_f_3368_ = _args[11];
lean_object* v___f_3369_ = _args[12];
lean_object* v_next_3370_ = _args[13];
lean_object* v_acc_3371_ = _args[14];
lean_object* v_h_3372_ = _args[15];
lean_object* v_G_3373_ = _args[16];
_start:
{
lean_object* v_res_3374_; 
v_res_3374_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__11(v___x_3357_, v_toPure_3358_, v_hyps_3359_, v___x_3360_, v_inst_3361_, v_inst_3362_, v_toBind_3363_, v_inst_3364_, v_inst_3365_, v_toMonadRef_3366_, v_inst_3367_, v_f_3368_, v___f_3369_, v_next_3370_, v_acc_3371_, v_h_3372_, v_G_3373_);
lean_dec_ref(v_hyps_3359_);
lean_dec(v___x_3357_);
return v_res_3374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__12(lean_object* v_toPure_3375_, lean_object* v_inst_3376_, lean_object* v_inst_3377_, lean_object* v_toBind_3378_, lean_object* v_inst_3379_, lean_object* v_inst_3380_, lean_object* v_toMonadRef_3381_, lean_object* v_inst_3382_, lean_object* v_f_3383_, lean_object* v___f_3384_, lean_object* v___f_3385_, lean_object* v_hyps_3386_){
_start:
{
lean_object* v___x_3387_; lean_object* v_newHyps_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___f_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; 
v___x_3387_ = lean_array_get_size(v_hyps_3386_);
v_newHyps_3388_ = lean_mk_empty_array_with_capacity(v___x_3387_);
v___x_3389_ = lean_unsigned_to_nat(0u);
v___x_3390_ = lean_box(0);
lean_inc(v_toBind_3378_);
v___f_3391_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__11___boxed), 17, 13);
lean_closure_set(v___f_3391_, 0, v___x_3387_);
lean_closure_set(v___f_3391_, 1, v_toPure_3375_);
lean_closure_set(v___f_3391_, 2, v_hyps_3386_);
lean_closure_set(v___f_3391_, 3, v___x_3390_);
lean_closure_set(v___f_3391_, 4, v_inst_3376_);
lean_closure_set(v___f_3391_, 5, v_inst_3377_);
lean_closure_set(v___f_3391_, 6, v_toBind_3378_);
lean_closure_set(v___f_3391_, 7, v_inst_3379_);
lean_closure_set(v___f_3391_, 8, v_inst_3380_);
lean_closure_set(v___f_3391_, 9, v_toMonadRef_3381_);
lean_closure_set(v___f_3391_, 10, v_inst_3382_);
lean_closure_set(v___f_3391_, 11, v_f_3383_);
lean_closure_set(v___f_3391_, 12, v___f_3384_);
v___x_3392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3392_, 0, v___x_3390_);
lean_ctor_set(v___x_3392_, 1, v_newHyps_3388_);
v___x_3393_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_3391_, v___x_3389_, v___x_3392_, lean_box(0));
v___x_3394_ = lean_apply_4(v_toBind_3378_, lean_box(0), lean_box(0), v___x_3393_, v___f_3385_);
return v___x_3394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg(lean_object* v_inst_3395_, lean_object* v_inst_3396_, lean_object* v_inst_3397_, lean_object* v_inst_3398_, lean_object* v_inst_3399_, lean_object* v_inst_3400_, lean_object* v_f_3401_){
_start:
{
lean_object* v_toApplicative_3402_; lean_object* v_toBind_3403_; lean_object* v_toPure_3404_; lean_object* v_toMonadRef_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___f_3408_; lean_object* v___f_3409_; lean_object* v___f_3410_; lean_object* v___f_3411_; lean_object* v___x_3412_; 
v_toApplicative_3402_ = lean_ctor_get(v_inst_3395_, 0);
v_toBind_3403_ = lean_ctor_get(v_inst_3395_, 1);
lean_inc_n(v_toBind_3403_, 3);
v_toPure_3404_ = lean_ctor_get(v_toApplicative_3402_, 1);
lean_inc_n(v_toPure_3404_, 4);
v_toMonadRef_3405_ = lean_ctor_get(v_inst_3397_, 1);
lean_inc_ref(v_toMonadRef_3405_);
lean_dec_ref(v_inst_3397_);
v___x_3406_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
lean_inc_n(v_inst_3396_, 2);
v___x_3407_ = lean_apply_2(v_inst_3396_, lean_box(0), v___x_3406_);
v___f_3408_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3408_, 0, v_toPure_3404_);
v___f_3409_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3409_, 0, v_inst_3396_);
lean_closure_set(v___f_3409_, 1, v_toBind_3403_);
lean_closure_set(v___f_3409_, 2, v___f_3408_);
lean_closure_set(v___f_3409_, 3, v_toPure_3404_);
v___f_3410_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3410_, 0, v_toPure_3404_);
v___f_3411_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__12), 12, 11);
lean_closure_set(v___f_3411_, 0, v_toPure_3404_);
lean_closure_set(v___f_3411_, 1, v_inst_3398_);
lean_closure_set(v___f_3411_, 2, v_inst_3396_);
lean_closure_set(v___f_3411_, 3, v_toBind_3403_);
lean_closure_set(v___f_3411_, 4, v_inst_3399_);
lean_closure_set(v___f_3411_, 5, v_inst_3395_);
lean_closure_set(v___f_3411_, 6, v_toMonadRef_3405_);
lean_closure_set(v___f_3411_, 7, v_inst_3400_);
lean_closure_set(v___f_3411_, 8, v_f_3401_);
lean_closure_set(v___f_3411_, 9, v___f_3410_);
lean_closure_set(v___f_3411_, 10, v___f_3409_);
v___x_3412_ = lean_apply_4(v_toBind_3403_, lean_box(0), lean_box(0), v___x_3407_, v___f_3411_);
return v___x_3412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps(lean_object* v_m_3413_, lean_object* v_inst_3414_, lean_object* v_inst_3415_, lean_object* v_inst_3416_, lean_object* v_inst_3417_, lean_object* v_inst_3418_, lean_object* v_inst_3419_, lean_object* v_inst_3420_, lean_object* v_inst_3421_, lean_object* v_f_3422_){
_start:
{
lean_object* v_toApplicative_3423_; lean_object* v_toBind_3424_; lean_object* v_toPure_3425_; lean_object* v_toMonadRef_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___f_3429_; lean_object* v___f_3430_; lean_object* v___f_3431_; lean_object* v___f_3432_; lean_object* v___x_3433_; 
v_toApplicative_3423_ = lean_ctor_get(v_inst_3414_, 0);
v_toBind_3424_ = lean_ctor_get(v_inst_3414_, 1);
lean_inc_n(v_toBind_3424_, 3);
v_toPure_3425_ = lean_ctor_get(v_toApplicative_3423_, 1);
lean_inc_n(v_toPure_3425_, 4);
v_toMonadRef_3426_ = lean_ctor_get(v_inst_3416_, 1);
lean_inc_ref(v_toMonadRef_3426_);
lean_dec_ref(v_inst_3416_);
v___x_3427_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
lean_inc_n(v_inst_3415_, 2);
v___x_3428_ = lean_apply_2(v_inst_3415_, lean_box(0), v___x_3427_);
v___f_3429_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3429_, 0, v_toPure_3425_);
v___f_3430_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3430_, 0, v_inst_3415_);
lean_closure_set(v___f_3430_, 1, v_toBind_3424_);
lean_closure_set(v___f_3430_, 2, v___f_3429_);
lean_closure_set(v___f_3430_, 3, v_toPure_3425_);
v___f_3431_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3431_, 0, v_toPure_3425_);
v___f_3432_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__12), 12, 11);
lean_closure_set(v___f_3432_, 0, v_toPure_3425_);
lean_closure_set(v___f_3432_, 1, v_inst_3418_);
lean_closure_set(v___f_3432_, 2, v_inst_3415_);
lean_closure_set(v___f_3432_, 3, v_toBind_3424_);
lean_closure_set(v___f_3432_, 4, v_inst_3419_);
lean_closure_set(v___f_3432_, 5, v_inst_3414_);
lean_closure_set(v___f_3432_, 6, v_toMonadRef_3426_);
lean_closure_set(v___f_3432_, 7, v_inst_3420_);
lean_closure_set(v___f_3432_, 8, v_f_3422_);
lean_closure_set(v___f_3432_, 9, v___f_3431_);
lean_closure_set(v___f_3432_, 10, v___f_3430_);
v___x_3433_ = lean_apply_4(v_toBind_3424_, lean_box(0), lean_box(0), v___x_3428_, v___f_3432_);
return v___x_3433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___boxed(lean_object* v_m_3434_, lean_object* v_inst_3435_, lean_object* v_inst_3436_, lean_object* v_inst_3437_, lean_object* v_inst_3438_, lean_object* v_inst_3439_, lean_object* v_inst_3440_, lean_object* v_inst_3441_, lean_object* v_inst_3442_, lean_object* v_f_3443_){
_start:
{
lean_object* v_res_3444_; 
v_res_3444_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps(v_m_3434_, v_inst_3435_, v_inst_3436_, v_inst_3437_, v_inst_3438_, v_inst_3439_, v_inst_3440_, v_inst_3441_, v_inst_3442_, v_f_3443_);
lean_dec_ref(v_inst_3442_);
lean_dec_ref(v_inst_3438_);
return v_res_3444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__13(lean_object* v___x_3445_, lean_object* v_snd_3446_, lean_object* v___x_3447_, lean_object* v_toPure_3448_, lean_object* v_inst_3449_, lean_object* v_inst_3450_, lean_object* v_toBind_3451_, lean_object* v_inst_3452_, lean_object* v_toMonadRef_3453_, lean_object* v_inst_3454_, lean_object* v_inst_3455_, lean_object* v___f_3456_, lean_object* v_newHyp_3457_){
_start:
{
lean_object* v_type_3458_; lean_object* v_value_3459_; uint8_t v___x_3460_; 
v_type_3458_ = lean_ctor_get(v_newHyp_3457_, 1);
v_value_3459_ = lean_ctor_get(v_newHyp_3457_, 2);
v___x_3460_ = l_Lean_Expr_isFalse(v_type_3458_);
if (v___x_3460_ == 0)
{
lean_object* v_type_3461_; lean_object* v___f_3462_; uint8_t v___x_3463_; 
lean_dec(v___f_3456_);
v_type_3461_ = lean_ctor_get(v___x_3445_, 1);
lean_inc_ref(v_type_3461_);
lean_dec_ref(v___x_3445_);
lean_inc(v_toPure_3448_);
lean_inc(v___x_3447_);
lean_inc_ref(v_newHyp_3457_);
lean_inc(v_snd_3446_);
v___f_3462_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__6), 5, 4);
lean_closure_set(v___f_3462_, 0, v_snd_3446_);
lean_closure_set(v___f_3462_, 1, v_newHyp_3457_);
lean_closure_set(v___f_3462_, 2, v___x_3447_);
lean_closure_set(v___f_3462_, 3, v_toPure_3448_);
v___x_3463_ = lean_expr_eqv(v_type_3461_, v_type_3458_);
if (v___x_3463_ == 0)
{
lean_object* v_getInheritedTraceOptions_3464_; lean_object* v___f_3465_; lean_object* v___f_3466_; lean_object* v___f_3467_; lean_object* v___x_3468_; lean_object* v___f_3469_; lean_object* v___f_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; 
lean_inc_ref(v_type_3458_);
lean_dec_ref(v_newHyp_3457_);
lean_dec(v___x_3447_);
lean_dec(v_snd_3446_);
v_getInheritedTraceOptions_3464_ = lean_ctor_get(v_inst_3449_, 2);
lean_inc(v_getInheritedTraceOptions_3464_);
v___f_3465_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10), 2, 1);
lean_closure_set(v___f_3465_, 0, v___f_3462_);
lean_inc_n(v_toBind_3451_, 4);
v___f_3466_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7), 4, 3);
lean_closure_set(v___f_3466_, 0, v_inst_3450_);
lean_closure_set(v___f_3466_, 1, v_toBind_3451_);
lean_closure_set(v___f_3466_, 2, v___f_3465_);
lean_inc_ref(v___f_3466_);
v___f_3467_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10), 2, 1);
lean_closure_set(v___f_3467_, 0, v___f_3466_);
v___x_3468_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___f_3469_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8___boxed), 11, 10);
lean_closure_set(v___f_3469_, 0, v___f_3466_);
lean_closure_set(v___f_3469_, 1, v_type_3461_);
lean_closure_set(v___f_3469_, 2, v_type_3458_);
lean_closure_set(v___f_3469_, 3, v_inst_3452_);
lean_closure_set(v___f_3469_, 4, v_inst_3449_);
lean_closure_set(v___f_3469_, 5, v_toMonadRef_3453_);
lean_closure_set(v___f_3469_, 6, v_inst_3454_);
lean_closure_set(v___f_3469_, 7, v___x_3468_);
lean_closure_set(v___f_3469_, 8, v_toBind_3451_);
lean_closure_set(v___f_3469_, 9, v___f_3467_);
v___f_3470_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__7), 5, 4);
lean_closure_set(v___f_3470_, 0, v_inst_3455_);
lean_closure_set(v___f_3470_, 1, v_toPure_3448_);
lean_closure_set(v___f_3470_, 2, v___x_3468_);
lean_closure_set(v___f_3470_, 3, v_toBind_3451_);
v___x_3471_ = lean_apply_4(v_toBind_3451_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_3464_, v___f_3470_);
v___x_3472_ = lean_apply_4(v_toBind_3451_, lean_box(0), lean_box(0), v___x_3471_, v___f_3469_);
return v___x_3472_;
}
else
{
lean_object* v___x_3473_; lean_object* v___x_3474_; 
lean_dec_ref(v___f_3462_);
lean_dec_ref(v_type_3461_);
lean_dec_ref(v_inst_3455_);
lean_dec(v_inst_3454_);
lean_dec_ref(v_toMonadRef_3453_);
lean_dec_ref(v_inst_3452_);
lean_dec(v_toBind_3451_);
lean_dec(v_inst_3450_);
lean_dec_ref(v_inst_3449_);
v___x_3473_ = lean_box(0);
v___x_3474_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__6(v_snd_3446_, v_newHyp_3457_, v___x_3447_, v_toPure_3448_, v___x_3473_);
return v___x_3474_;
}
}
else
{
lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; 
lean_inc_ref(v_value_3459_);
lean_dec_ref(v_newHyp_3457_);
lean_dec_ref(v_inst_3455_);
lean_dec(v_inst_3454_);
lean_dec_ref(v_toMonadRef_3453_);
lean_dec_ref(v_inst_3452_);
lean_dec_ref(v_inst_3449_);
lean_dec(v_toPure_3448_);
lean_dec(v___x_3447_);
lean_dec(v_snd_3446_);
lean_dec_ref(v___x_3445_);
v___x_3475_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___boxed), 13, 1);
lean_closure_set(v___x_3475_, 0, v_value_3459_);
v___x_3476_ = lean_apply_2(v_inst_3450_, lean_box(0), v___x_3475_);
v___x_3477_ = lean_apply_4(v_toBind_3451_, lean_box(0), lean_box(0), v___x_3476_, v___f_3456_);
return v___x_3477_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__0(lean_object* v___x_3478_, lean_object* v_toPure_3479_, lean_object* v_hyps_3480_, lean_object* v___x_3481_, lean_object* v_inst_3482_, lean_object* v_inst_3483_, lean_object* v_toBind_3484_, lean_object* v_inst_3485_, lean_object* v_toMonadRef_3486_, lean_object* v_inst_3487_, lean_object* v_inst_3488_, lean_object* v_f_3489_, lean_object* v___f_3490_, lean_object* v_next_3491_, lean_object* v_acc_3492_, lean_object* v_h_3493_, lean_object* v_G_3494_){
_start:
{
uint8_t v___x_3495_; 
v___x_3495_ = lean_nat_dec_lt(v_next_3491_, v___x_3478_);
if (v___x_3495_ == 0)
{
lean_object* v___x_3496_; 
lean_dec(v_G_3494_);
lean_dec(v_next_3491_);
lean_dec(v___f_3490_);
lean_dec(v_f_3489_);
lean_dec_ref(v_inst_3488_);
lean_dec(v_inst_3487_);
lean_dec_ref(v_toMonadRef_3486_);
lean_dec_ref(v_inst_3485_);
lean_dec(v_toBind_3484_);
lean_dec(v_inst_3483_);
lean_dec_ref(v_inst_3482_);
lean_dec(v___x_3481_);
v___x_3496_ = lean_apply_2(v_toPure_3479_, lean_box(0), v_acc_3492_);
return v___x_3496_;
}
else
{
lean_object* v_snd_3497_; lean_object* v___f_3498_; lean_object* v___x_3499_; lean_object* v___f_3500_; lean_object* v___x_3501_; lean_object* v___f_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; 
v_snd_3497_ = lean_ctor_get(v_acc_3492_, 1);
lean_inc_n(v_snd_3497_, 2);
lean_dec_ref(v_acc_3492_);
lean_inc(v_next_3491_);
lean_inc_n(v_toPure_3479_, 2);
v___f_3498_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_3498_, 0, v_toPure_3479_);
lean_closure_set(v___f_3498_, 1, v_next_3491_);
lean_closure_set(v___f_3498_, 2, v_G_3494_);
v___x_3499_ = lean_box(v___x_3495_);
v___f_3500_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_3500_, 0, v___x_3499_);
lean_closure_set(v___f_3500_, 1, v_snd_3497_);
lean_closure_set(v___f_3500_, 2, v_toPure_3479_);
v___x_3501_ = lean_array_fget_borrowed(v_hyps_3480_, v_next_3491_);
lean_dec(v_next_3491_);
lean_inc_n(v_toBind_3484_, 3);
lean_inc_n(v___x_3501_, 2);
v___f_3502_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__13), 13, 12);
lean_closure_set(v___f_3502_, 0, v___x_3501_);
lean_closure_set(v___f_3502_, 1, v_snd_3497_);
lean_closure_set(v___f_3502_, 2, v___x_3481_);
lean_closure_set(v___f_3502_, 3, v_toPure_3479_);
lean_closure_set(v___f_3502_, 4, v_inst_3482_);
lean_closure_set(v___f_3502_, 5, v_inst_3483_);
lean_closure_set(v___f_3502_, 6, v_toBind_3484_);
lean_closure_set(v___f_3502_, 7, v_inst_3485_);
lean_closure_set(v___f_3502_, 8, v_toMonadRef_3486_);
lean_closure_set(v___f_3502_, 9, v_inst_3487_);
lean_closure_set(v___f_3502_, 10, v_inst_3488_);
lean_closure_set(v___f_3502_, 11, v___f_3500_);
v___x_3503_ = lean_apply_1(v_f_3489_, v___x_3501_);
v___x_3504_ = lean_apply_4(v_toBind_3484_, lean_box(0), lean_box(0), v___x_3503_, v___f_3502_);
v___x_3505_ = lean_apply_4(v_toBind_3484_, lean_box(0), lean_box(0), v___x_3504_, v___f_3490_);
v___x_3506_ = lean_apply_4(v_toBind_3484_, lean_box(0), lean_box(0), v___x_3505_, v___f_3498_);
return v___x_3506_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_3507_ = _args[0];
lean_object* v_toPure_3508_ = _args[1];
lean_object* v_hyps_3509_ = _args[2];
lean_object* v___x_3510_ = _args[3];
lean_object* v_inst_3511_ = _args[4];
lean_object* v_inst_3512_ = _args[5];
lean_object* v_toBind_3513_ = _args[6];
lean_object* v_inst_3514_ = _args[7];
lean_object* v_toMonadRef_3515_ = _args[8];
lean_object* v_inst_3516_ = _args[9];
lean_object* v_inst_3517_ = _args[10];
lean_object* v_f_3518_ = _args[11];
lean_object* v___f_3519_ = _args[12];
lean_object* v_next_3520_ = _args[13];
lean_object* v_acc_3521_ = _args[14];
lean_object* v_h_3522_ = _args[15];
lean_object* v_G_3523_ = _args[16];
_start:
{
lean_object* v_res_3524_; 
v_res_3524_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__0(v___x_3507_, v_toPure_3508_, v_hyps_3509_, v___x_3510_, v_inst_3511_, v_inst_3512_, v_toBind_3513_, v_inst_3514_, v_toMonadRef_3515_, v_inst_3516_, v_inst_3517_, v_f_3518_, v___f_3519_, v_next_3520_, v_acc_3521_, v_h_3522_, v_G_3523_);
lean_dec_ref(v_hyps_3509_);
lean_dec(v___x_3507_);
return v_res_3524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__1(lean_object* v_toPure_3525_, lean_object* v_inst_3526_, lean_object* v_inst_3527_, lean_object* v_toBind_3528_, lean_object* v_inst_3529_, lean_object* v_toMonadRef_3530_, lean_object* v_inst_3531_, lean_object* v_inst_3532_, lean_object* v_f_3533_, lean_object* v___f_3534_, lean_object* v___f_3535_, lean_object* v_hyps_3536_){
_start:
{
lean_object* v___x_3537_; lean_object* v_newHyps_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___f_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; 
v___x_3537_ = lean_array_get_size(v_hyps_3536_);
v_newHyps_3538_ = lean_mk_empty_array_with_capacity(v___x_3537_);
v___x_3539_ = lean_unsigned_to_nat(0u);
v___x_3540_ = lean_box(0);
lean_inc(v_toBind_3528_);
v___f_3541_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__0___boxed), 17, 13);
lean_closure_set(v___f_3541_, 0, v___x_3537_);
lean_closure_set(v___f_3541_, 1, v_toPure_3525_);
lean_closure_set(v___f_3541_, 2, v_hyps_3536_);
lean_closure_set(v___f_3541_, 3, v___x_3540_);
lean_closure_set(v___f_3541_, 4, v_inst_3526_);
lean_closure_set(v___f_3541_, 5, v_inst_3527_);
lean_closure_set(v___f_3541_, 6, v_toBind_3528_);
lean_closure_set(v___f_3541_, 7, v_inst_3529_);
lean_closure_set(v___f_3541_, 8, v_toMonadRef_3530_);
lean_closure_set(v___f_3541_, 9, v_inst_3531_);
lean_closure_set(v___f_3541_, 10, v_inst_3532_);
lean_closure_set(v___f_3541_, 11, v_f_3533_);
lean_closure_set(v___f_3541_, 12, v___f_3534_);
v___x_3542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3542_, 0, v___x_3540_);
lean_ctor_set(v___x_3542_, 1, v_newHyps_3538_);
v___x_3543_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_3541_, v___x_3539_, v___x_3542_, lean_box(0));
v___x_3544_ = lean_apply_4(v_toBind_3528_, lean_box(0), lean_box(0), v___x_3543_, v___f_3535_);
return v___x_3544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg(lean_object* v_inst_3545_, lean_object* v_inst_3546_, lean_object* v_inst_3547_, lean_object* v_inst_3548_, lean_object* v_inst_3549_, lean_object* v_inst_3550_, lean_object* v_f_3551_){
_start:
{
lean_object* v_toApplicative_3552_; lean_object* v_toBind_3553_; lean_object* v_toPure_3554_; lean_object* v_toMonadRef_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___f_3558_; lean_object* v___f_3559_; lean_object* v___f_3560_; lean_object* v___f_3561_; lean_object* v___x_3562_; 
v_toApplicative_3552_ = lean_ctor_get(v_inst_3545_, 0);
v_toBind_3553_ = lean_ctor_get(v_inst_3545_, 1);
lean_inc_n(v_toBind_3553_, 3);
v_toPure_3554_ = lean_ctor_get(v_toApplicative_3552_, 1);
lean_inc_n(v_toPure_3554_, 4);
v_toMonadRef_3555_ = lean_ctor_get(v_inst_3547_, 1);
lean_inc_ref(v_toMonadRef_3555_);
lean_dec_ref(v_inst_3547_);
v___x_3556_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
lean_inc_n(v_inst_3546_, 2);
v___x_3557_ = lean_apply_2(v_inst_3546_, lean_box(0), v___x_3556_);
v___f_3558_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3558_, 0, v_toPure_3554_);
v___f_3559_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3559_, 0, v_inst_3546_);
lean_closure_set(v___f_3559_, 1, v_toBind_3553_);
lean_closure_set(v___f_3559_, 2, v___f_3558_);
lean_closure_set(v___f_3559_, 3, v_toPure_3554_);
v___f_3560_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3560_, 0, v_toPure_3554_);
v___f_3561_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__1), 12, 11);
lean_closure_set(v___f_3561_, 0, v_toPure_3554_);
lean_closure_set(v___f_3561_, 1, v_inst_3548_);
lean_closure_set(v___f_3561_, 2, v_inst_3546_);
lean_closure_set(v___f_3561_, 3, v_toBind_3553_);
lean_closure_set(v___f_3561_, 4, v_inst_3545_);
lean_closure_set(v___f_3561_, 5, v_toMonadRef_3555_);
lean_closure_set(v___f_3561_, 6, v_inst_3550_);
lean_closure_set(v___f_3561_, 7, v_inst_3549_);
lean_closure_set(v___f_3561_, 8, v_f_3551_);
lean_closure_set(v___f_3561_, 9, v___f_3560_);
lean_closure_set(v___f_3561_, 10, v___f_3559_);
v___x_3562_ = lean_apply_4(v_toBind_3553_, lean_box(0), lean_box(0), v___x_3557_, v___f_3561_);
return v___x_3562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps(lean_object* v_m_3563_, lean_object* v_inst_3564_, lean_object* v_inst_3565_, lean_object* v_inst_3566_, lean_object* v_inst_3567_, lean_object* v_inst_3568_, lean_object* v_inst_3569_, lean_object* v_inst_3570_, lean_object* v_inst_3571_, lean_object* v_f_3572_){
_start:
{
lean_object* v_toApplicative_3573_; lean_object* v_toBind_3574_; lean_object* v_toPure_3575_; lean_object* v_toMonadRef_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___f_3579_; lean_object* v___f_3580_; lean_object* v___f_3581_; lean_object* v___f_3582_; lean_object* v___x_3583_; 
v_toApplicative_3573_ = lean_ctor_get(v_inst_3564_, 0);
v_toBind_3574_ = lean_ctor_get(v_inst_3564_, 1);
lean_inc_n(v_toBind_3574_, 3);
v_toPure_3575_ = lean_ctor_get(v_toApplicative_3573_, 1);
lean_inc_n(v_toPure_3575_, 4);
v_toMonadRef_3576_ = lean_ctor_get(v_inst_3566_, 1);
lean_inc_ref(v_toMonadRef_3576_);
lean_dec_ref(v_inst_3566_);
v___x_3577_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
lean_inc_n(v_inst_3565_, 2);
v___x_3578_ = lean_apply_2(v_inst_3565_, lean_box(0), v___x_3577_);
v___f_3579_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3579_, 0, v_toPure_3575_);
v___f_3580_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3580_, 0, v_inst_3565_);
lean_closure_set(v___f_3580_, 1, v_toBind_3574_);
lean_closure_set(v___f_3580_, 2, v___f_3579_);
lean_closure_set(v___f_3580_, 3, v_toPure_3575_);
v___f_3581_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3581_, 0, v_toPure_3575_);
v___f_3582_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__1), 12, 11);
lean_closure_set(v___f_3582_, 0, v_toPure_3575_);
lean_closure_set(v___f_3582_, 1, v_inst_3568_);
lean_closure_set(v___f_3582_, 2, v_inst_3565_);
lean_closure_set(v___f_3582_, 3, v_toBind_3574_);
lean_closure_set(v___f_3582_, 4, v_inst_3564_);
lean_closure_set(v___f_3582_, 5, v_toMonadRef_3576_);
lean_closure_set(v___f_3582_, 6, v_inst_3570_);
lean_closure_set(v___f_3582_, 7, v_inst_3569_);
lean_closure_set(v___f_3582_, 8, v_f_3572_);
lean_closure_set(v___f_3582_, 9, v___f_3581_);
lean_closure_set(v___f_3582_, 10, v___f_3580_);
v___x_3583_ = lean_apply_4(v_toBind_3574_, lean_box(0), lean_box(0), v___x_3578_, v___f_3582_);
return v___x_3583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___boxed(lean_object* v_m_3584_, lean_object* v_inst_3585_, lean_object* v_inst_3586_, lean_object* v_inst_3587_, lean_object* v_inst_3588_, lean_object* v_inst_3589_, lean_object* v_inst_3590_, lean_object* v_inst_3591_, lean_object* v_inst_3592_, lean_object* v_f_3593_){
_start:
{
lean_object* v_res_3594_; 
v_res_3594_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps(v_m_3584_, v_inst_3585_, v_inst_3586_, v_inst_3587_, v_inst_3588_, v_inst_3589_, v_inst_3590_, v_inst_3591_, v_inst_3592_, v_f_3593_);
lean_dec_ref(v_inst_3592_);
lean_dec_ref(v_inst_3588_);
return v_res_3594_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__0(lean_object* v_f_3595_, lean_object* v_x_3596_, lean_object* v___y_3597_){
_start:
{
lean_object* v___x_3598_; 
v___x_3598_ = lean_apply_1(v_f_3595_, v___y_3597_);
return v___x_3598_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__1(lean_object* v_toApplicative_3599_, lean_object* v_inst_3600_, lean_object* v___f_3601_, lean_object* v_hyps_3602_){
_start:
{
lean_object* v_toPure_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; uint8_t v___x_3607_; 
v_toPure_3603_ = lean_ctor_get(v_toApplicative_3599_, 1);
lean_inc(v_toPure_3603_);
lean_dec_ref(v_toApplicative_3599_);
v___x_3604_ = lean_unsigned_to_nat(0u);
v___x_3605_ = lean_array_get_size(v_hyps_3602_);
v___x_3606_ = lean_box(0);
v___x_3607_ = lean_nat_dec_lt(v___x_3604_, v___x_3605_);
if (v___x_3607_ == 0)
{
lean_object* v___x_3608_; 
lean_dec_ref(v_hyps_3602_);
lean_dec(v___f_3601_);
lean_dec_ref(v_inst_3600_);
v___x_3608_ = lean_apply_2(v_toPure_3603_, lean_box(0), v___x_3606_);
return v___x_3608_;
}
else
{
size_t v___x_3609_; size_t v___x_3610_; lean_object* v___x_3611_; 
lean_dec(v_toPure_3603_);
v___x_3609_ = ((size_t)0ULL);
v___x_3610_ = lean_usize_of_nat(v___x_3605_);
v___x_3611_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3600_, v___f_3601_, v_hyps_3602_, v___x_3609_, v___x_3610_, v___x_3606_);
return v___x_3611_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg(lean_object* v_inst_3612_, lean_object* v_inst_3613_, lean_object* v_f_3614_){
_start:
{
lean_object* v_toApplicative_3615_; lean_object* v_toBind_3616_; lean_object* v___f_3617_; lean_object* v___f_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; 
v_toApplicative_3615_ = lean_ctor_get(v_inst_3612_, 0);
lean_inc_ref(v_toApplicative_3615_);
v_toBind_3616_ = lean_ctor_get(v_inst_3612_, 1);
lean_inc(v_toBind_3616_);
v___f_3617_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3617_, 0, v_f_3614_);
v___f_3618_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__1), 4, 3);
lean_closure_set(v___f_3618_, 0, v_toApplicative_3615_);
lean_closure_set(v___f_3618_, 1, v_inst_3612_);
lean_closure_set(v___f_3618_, 2, v___f_3617_);
v___x_3619_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
v___x_3620_ = lean_apply_2(v_inst_3613_, lean_box(0), v___x_3619_);
v___x_3621_ = lean_apply_4(v_toBind_3616_, lean_box(0), lean_box(0), v___x_3620_, v___f_3618_);
return v___x_3621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps(lean_object* v_m_3622_, lean_object* v_inst_3623_, lean_object* v_inst_3624_, lean_object* v_inst_3625_, lean_object* v_f_3626_){
_start:
{
lean_object* v_toApplicative_3627_; lean_object* v_toBind_3628_; lean_object* v___f_3629_; lean_object* v___f_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; 
v_toApplicative_3627_ = lean_ctor_get(v_inst_3623_, 0);
lean_inc_ref(v_toApplicative_3627_);
v_toBind_3628_ = lean_ctor_get(v_inst_3623_, 1);
lean_inc(v_toBind_3628_);
v___f_3629_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3629_, 0, v_f_3626_);
v___f_3630_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__1), 4, 3);
lean_closure_set(v___f_3630_, 0, v_toApplicative_3627_);
lean_closure_set(v___f_3630_, 1, v_inst_3623_);
lean_closure_set(v___f_3630_, 2, v___f_3629_);
v___x_3631_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
v___x_3632_ = lean_apply_2(v_inst_3624_, lean_box(0), v___x_3631_);
v___x_3633_ = lean_apply_4(v_toBind_3628_, lean_box(0), lean_box(0), v___x_3632_, v___f_3630_);
return v___x_3633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___boxed(lean_object* v_m_3634_, lean_object* v_inst_3635_, lean_object* v_inst_3636_, lean_object* v_inst_3637_, lean_object* v_f_3638_){
_start:
{
lean_object* v_res_3639_; 
v_res_3639_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps(v_m_3634_, v_inst_3635_, v_inst_3636_, v_inst_3637_, v_f_3638_);
lean_dec_ref(v_inst_3637_);
return v_res_3639_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0(void){
_start:
{
lean_object* v___x_3640_; lean_object* v___x_3641_; 
v___x_3640_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0);
v___x_3641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3641_, 0, v___x_3640_);
return v___x_3641_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(uint8_t v_cacheId_3642_, lean_object* v_methods_3643_, lean_object* v_config_3644_, lean_object* v_e_3645_, lean_object* v_a_3646_, lean_object* v_a_3647_, lean_object* v_a_3648_, lean_object* v_a_3649_, lean_object* v_a_3650_, lean_object* v_a_3651_, lean_object* v_a_3652_){
_start:
{
lean_object* v___x_3654_; lean_object* v_caches_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v_typeAnalysis_3662_; lean_object* v_target_3663_; lean_object* v_hypotheses_3664_; uint8_t v_didChange_3665_; lean_object* v_eprBvProblem_3666_; lean_object* v___x_3668_; uint8_t v_isShared_3669_; uint8_t v_isSharedCheck_3700_; 
v___x_3654_ = lean_st_ref_get(v_a_3646_);
v_caches_3655_ = lean_ctor_get(v___x_3654_, 0);
lean_inc_ref(v_caches_3655_);
lean_dec(v___x_3654_);
v___x_3656_ = lean_unsigned_to_nat(0u);
v___x_3657_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_get(v_cacheId_3642_, v_caches_3655_);
v___x_3658_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0);
v___x_3659_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3659_, 0, v___x_3656_);
lean_ctor_set(v___x_3659_, 1, v___x_3657_);
lean_ctor_set(v___x_3659_, 2, v___x_3658_);
lean_ctor_set(v___x_3659_, 3, v___x_3658_);
v___x_3660_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_set(v_cacheId_3642_, v___x_3658_, v_caches_3655_);
v___x_3661_ = lean_st_ref_take(v_a_3646_);
v_typeAnalysis_3662_ = lean_ctor_get(v___x_3661_, 1);
v_target_3663_ = lean_ctor_get(v___x_3661_, 2);
v_hypotheses_3664_ = lean_ctor_get(v___x_3661_, 3);
v_didChange_3665_ = lean_ctor_get_uint8(v___x_3661_, sizeof(void*)*5);
v_eprBvProblem_3666_ = lean_ctor_get(v___x_3661_, 4);
v_isSharedCheck_3700_ = !lean_is_exclusive(v___x_3661_);
if (v_isSharedCheck_3700_ == 0)
{
lean_object* v_unused_3701_; 
v_unused_3701_ = lean_ctor_get(v___x_3661_, 0);
lean_dec(v_unused_3701_);
v___x_3668_ = v___x_3661_;
v_isShared_3669_ = v_isSharedCheck_3700_;
goto v_resetjp_3667_;
}
else
{
lean_inc(v_eprBvProblem_3666_);
lean_inc(v_hypotheses_3664_);
lean_inc(v_target_3663_);
lean_inc(v_typeAnalysis_3662_);
lean_dec(v___x_3661_);
v___x_3668_ = lean_box(0);
v_isShared_3669_ = v_isSharedCheck_3700_;
goto v_resetjp_3667_;
}
v_resetjp_3667_:
{
lean_object* v___x_3671_; 
if (v_isShared_3669_ == 0)
{
lean_ctor_set(v___x_3668_, 0, v___x_3660_);
v___x_3671_ = v___x_3668_;
goto v_reusejp_3670_;
}
else
{
lean_object* v_reuseFailAlloc_3699_; 
v_reuseFailAlloc_3699_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3699_, 0, v___x_3660_);
lean_ctor_set(v_reuseFailAlloc_3699_, 1, v_typeAnalysis_3662_);
lean_ctor_set(v_reuseFailAlloc_3699_, 2, v_target_3663_);
lean_ctor_set(v_reuseFailAlloc_3699_, 3, v_hypotheses_3664_);
lean_ctor_set(v_reuseFailAlloc_3699_, 4, v_eprBvProblem_3666_);
lean_ctor_set_uint8(v_reuseFailAlloc_3699_, sizeof(void*)*5, v_didChange_3665_);
v___x_3671_ = v_reuseFailAlloc_3699_;
goto v_reusejp_3670_;
}
v_reusejp_3670_:
{
lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___y_3674_; uint8_t v___y_3675_; 
v___x_3672_ = lean_st_ref_put(v_a_3646_, v___x_3671_);
v___x_3673_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_3673_, 0, v_e_3645_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_SimpM_run___redArg(v___x_3673_, v_methods_3643_, v_config_3644_, v___x_3659_, v_a_3647_, v_a_3648_, v_a_3649_, v_a_3650_, v_a_3651_, v_a_3652_);
v___y_3674_ = _res.v0;
v___y_3675_ = _res.v1;
}
if (v___y_3675_ == 0)
{
lean_object* v_fst_3676_; lean_object* v_snd_3677_; lean_object* v___x_3678_; lean_object* v_caches_3679_; lean_object* v_persistentCache_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v_typeAnalysis_3683_; lean_object* v_target_3684_; lean_object* v_hypotheses_3685_; uint8_t v_didChange_3686_; lean_object* v_eprBvProblem_3687_; lean_object* v___x_3689_; uint8_t v_isShared_3690_; uint8_t v_isSharedCheck_3696_; 
v_fst_3676_ = lean_ctor_get(v___y_3674_, 0);
lean_inc(v_fst_3676_);
v_snd_3677_ = lean_ctor_get(v___y_3674_, 1);
lean_inc(v_snd_3677_);
lean_dec(v___y_3674_);
v___x_3678_ = lean_st_ref_get(v_a_3646_);
v_caches_3679_ = lean_ctor_get(v___x_3678_, 0);
lean_inc_ref(v_caches_3679_);
lean_dec(v___x_3678_);
v_persistentCache_3680_ = lean_ctor_get(v_snd_3677_, 1);
lean_inc_ref(v_persistentCache_3680_);
lean_dec(v_snd_3677_);
v___x_3681_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_set(v_cacheId_3642_, v_persistentCache_3680_, v_caches_3679_);
v___x_3682_ = lean_st_ref_take(v_a_3646_);
v_typeAnalysis_3683_ = lean_ctor_get(v___x_3682_, 1);
v_target_3684_ = lean_ctor_get(v___x_3682_, 2);
v_hypotheses_3685_ = lean_ctor_get(v___x_3682_, 3);
v_didChange_3686_ = lean_ctor_get_uint8(v___x_3682_, sizeof(void*)*5);
v_eprBvProblem_3687_ = lean_ctor_get(v___x_3682_, 4);
v_isSharedCheck_3696_ = !lean_is_exclusive(v___x_3682_);
if (v_isSharedCheck_3696_ == 0)
{
lean_object* v_unused_3697_; 
v_unused_3697_ = lean_ctor_get(v___x_3682_, 0);
lean_dec(v_unused_3697_);
v___x_3689_ = v___x_3682_;
v_isShared_3690_ = v_isSharedCheck_3696_;
goto v_resetjp_3688_;
}
else
{
lean_inc(v_eprBvProblem_3687_);
lean_inc(v_hypotheses_3685_);
lean_inc(v_target_3684_);
lean_inc(v_typeAnalysis_3683_);
lean_dec(v___x_3682_);
v___x_3689_ = lean_box(0);
v_isShared_3690_ = v_isSharedCheck_3696_;
goto v_resetjp_3688_;
}
v_resetjp_3688_:
{
lean_object* v___x_3692_; 
if (v_isShared_3690_ == 0)
{
lean_ctor_set(v___x_3689_, 0, v___x_3681_);
v___x_3692_ = v___x_3689_;
goto v_reusejp_3691_;
}
else
{
lean_object* v_reuseFailAlloc_3695_; 
v_reuseFailAlloc_3695_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3695_, 0, v___x_3681_);
lean_ctor_set(v_reuseFailAlloc_3695_, 1, v_typeAnalysis_3683_);
lean_ctor_set(v_reuseFailAlloc_3695_, 2, v_target_3684_);
lean_ctor_set(v_reuseFailAlloc_3695_, 3, v_hypotheses_3685_);
lean_ctor_set(v_reuseFailAlloc_3695_, 4, v_eprBvProblem_3687_);
lean_ctor_set_uint8(v_reuseFailAlloc_3695_, sizeof(void*)*5, v_didChange_3686_);
v___x_3692_ = v_reuseFailAlloc_3695_;
goto v_reusejp_3691_;
}
v_reusejp_3691_:
{
lean_object* v___x_3693_; uint8_t v_tag_3694_; 
v___x_3693_ = lean_st_ref_put(v_a_3646_, v___x_3692_);
v_tag_3694_ = 0;
struct lean_results_1 _res = {v_fst_3676_, v_tag_3694_};
return _res;
}
}
}
else
{
uint8_t v_tag_3698_; 
v_tag_3698_ = 1;
struct lean_results_1 _res = {v___y_3674_, v_tag_3698_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___boxed(lean_object* v_cacheId_3702_, lean_object* v_methods_3703_, lean_object* v_config_3704_, lean_object* v_e_3705_, lean_object* v_a_3706_, lean_object* v_a_3707_, lean_object* v_a_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_){
_start:
{
uint8_t v_cacheId_boxed_3714_; lean_object* v_res_3715_; 
v_cacheId_boxed_3714_ = lean_unbox(v_cacheId_3702_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(v_cacheId_boxed_3714_, v_methods_3703_, v_config_3704_, v_e_3705_, v_a_3706_, v_a_3707_, v_a_3708_, v_a_3709_, v_a_3710_, v_a_3711_, v_a_3712_);
v_res_3715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3715_, 0, _res.v0);
}
lean_dec(v_a_3712_);
lean_dec_ref(v_a_3711_);
lean_dec(v_a_3710_);
lean_dec_ref(v_a_3709_);
lean_dec(v_a_3708_);
lean_dec_ref(v_a_3707_);
lean_dec(v_a_3706_);
return v_res_3715_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr(uint8_t v_cacheId_3716_, lean_object* v_methods_3717_, lean_object* v_config_3718_, lean_object* v_e_3719_, lean_object* v_a_3720_, lean_object* v_a_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_, lean_object* v_a_3725_, lean_object* v_a_3726_, lean_object* v_a_3727_, lean_object* v_a_3728_, lean_object* v_a_3729_, lean_object* v_a_3730_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(v_cacheId_3716_, v_methods_3717_, v_config_3718_, v_e_3719_, v_a_3721_, v_a_3725_, v_a_3726_, v_a_3727_, v_a_3728_, v_a_3729_, v_a_3730_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___boxed(lean_object* v_cacheId_3734_, lean_object* v_methods_3735_, lean_object* v_config_3736_, lean_object* v_e_3737_, lean_object* v_a_3738_, lean_object* v_a_3739_, lean_object* v_a_3740_, lean_object* v_a_3741_, lean_object* v_a_3742_, lean_object* v_a_3743_, lean_object* v_a_3744_, lean_object* v_a_3745_, lean_object* v_a_3746_, lean_object* v_a_3747_, lean_object* v_a_3748_, lean_object* v_a_3749_){
_start:
{
uint8_t v_cacheId_boxed_3750_; lean_object* v_res_3751_; 
v_cacheId_boxed_3750_ = lean_unbox(v_cacheId_3734_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr(v_cacheId_boxed_3750_, v_methods_3735_, v_config_3736_, v_e_3737_, v_a_3738_, v_a_3739_, v_a_3740_, v_a_3741_, v_a_3742_, v_a_3743_, v_a_3744_, v_a_3745_, v_a_3746_, v_a_3747_, v_a_3748_);
v_res_3751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3751_, 0, _res.v0);
}
lean_dec(v_a_3748_);
lean_dec_ref(v_a_3747_);
lean_dec(v_a_3746_);
lean_dec_ref(v_a_3745_);
lean_dec(v_a_3744_);
lean_dec_ref(v_a_3743_);
lean_dec(v_a_3742_);
lean_dec_ref(v_a_3741_);
lean_dec(v_a_3740_);
lean_dec(v_a_3739_);
lean_dec_ref(v_a_3738_);
return v_res_3751_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(uint8_t v_cacheId_3752_, lean_object* v_methods_3753_, lean_object* v_config_3754_, lean_object* v_hyp_3755_, lean_object* v_a_3756_, lean_object* v_a_3757_, lean_object* v_a_3758_, lean_object* v_a_3759_, lean_object* v_a_3760_, lean_object* v_a_3761_, lean_object* v_a_3762_){
_start:
{
lean_object* v_type_3764_; lean_object* v___y_3765_; uint8_t v___y_3766_; 
v_type_3764_ = lean_ctor_get(v_hyp_3755_, 1);
lean_inc_ref(v_type_3764_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(v_cacheId_3752_, v_methods_3753_, v_config_3754_, v_type_3764_, v_a_3756_, v_a_3757_, v_a_3758_, v_a_3759_, v_a_3760_, v_a_3761_, v_a_3762_);
v___y_3765_ = _res.v0;
v___y_3766_ = _res.v1;
}
if (v___y_3766_ == 0)
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_3755_, v___y_3765_, v_a_3758_, v_a_3759_, v_a_3760_, v_a_3761_, v_a_3762_);
}
else
{
uint8_t v_tag_3769_; 
lean_dec_ref(v_hyp_3755_);
v_tag_3769_ = 1;
struct lean_results_1 _res = {v___y_3765_, v_tag_3769_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg___boxed(lean_object* v_cacheId_3770_, lean_object* v_methods_3771_, lean_object* v_config_3772_, lean_object* v_hyp_3773_, lean_object* v_a_3774_, lean_object* v_a_3775_, lean_object* v_a_3776_, lean_object* v_a_3777_, lean_object* v_a_3778_, lean_object* v_a_3779_, lean_object* v_a_3780_, lean_object* v_a_3781_){
_start:
{
uint8_t v_cacheId_boxed_3782_; lean_object* v_res_3783_; 
v_cacheId_boxed_3782_ = lean_unbox(v_cacheId_3770_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(v_cacheId_boxed_3782_, v_methods_3771_, v_config_3772_, v_hyp_3773_, v_a_3774_, v_a_3775_, v_a_3776_, v_a_3777_, v_a_3778_, v_a_3779_, v_a_3780_);
v_res_3783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3783_, 0, _res.v0);
}
lean_dec(v_a_3780_);
lean_dec_ref(v_a_3779_);
lean_dec(v_a_3778_);
lean_dec_ref(v_a_3777_);
lean_dec(v_a_3776_);
lean_dec_ref(v_a_3775_);
lean_dec(v_a_3774_);
return v_res_3783_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp(uint8_t v_cacheId_3784_, lean_object* v_methods_3785_, lean_object* v_config_3786_, lean_object* v_hyp_3787_, lean_object* v_a_3788_, lean_object* v_a_3789_, lean_object* v_a_3790_, lean_object* v_a_3791_, lean_object* v_a_3792_, lean_object* v_a_3793_, lean_object* v_a_3794_, lean_object* v_a_3795_, lean_object* v_a_3796_, lean_object* v_a_3797_, lean_object* v_a_3798_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(v_cacheId_3784_, v_methods_3785_, v_config_3786_, v_hyp_3787_, v_a_3789_, v_a_3793_, v_a_3794_, v_a_3795_, v_a_3796_, v_a_3797_, v_a_3798_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___boxed(lean_object* v_cacheId_3802_, lean_object* v_methods_3803_, lean_object* v_config_3804_, lean_object* v_hyp_3805_, lean_object* v_a_3806_, lean_object* v_a_3807_, lean_object* v_a_3808_, lean_object* v_a_3809_, lean_object* v_a_3810_, lean_object* v_a_3811_, lean_object* v_a_3812_, lean_object* v_a_3813_, lean_object* v_a_3814_, lean_object* v_a_3815_, lean_object* v_a_3816_, lean_object* v_a_3817_){
_start:
{
uint8_t v_cacheId_boxed_3818_; lean_object* v_res_3819_; 
v_cacheId_boxed_3818_ = lean_unbox(v_cacheId_3802_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp(v_cacheId_boxed_3818_, v_methods_3803_, v_config_3804_, v_hyp_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_, v_a_3811_, v_a_3812_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_);
v_res_3819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3819_, 0, _res.v0);
}
lean_dec(v_a_3816_);
lean_dec_ref(v_a_3815_);
lean_dec(v_a_3814_);
lean_dec_ref(v_a_3813_);
lean_dec(v_a_3812_);
lean_dec_ref(v_a_3811_);
lean_dec(v_a_3810_);
lean_dec_ref(v_a_3809_);
lean_dec(v_a_3808_);
lean_dec(v_a_3807_);
lean_dec_ref(v_a_3806_);
return v_res_3819_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(uint8_t v_cacheId_3820_, lean_object* v_methods_3821_, lean_object* v_config_3822_, lean_object* v_hyp_3823_, lean_object* v_a_3824_, lean_object* v_a_3825_, lean_object* v_a_3826_, lean_object* v_a_3827_, lean_object* v_a_3828_, lean_object* v_a_3829_, lean_object* v_a_3830_){
_start:
{
lean_object* v___x_3832_; lean_object* v_caches_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v_typeAnalysis_3840_; lean_object* v_target_3841_; lean_object* v_hypotheses_3842_; uint8_t v_didChange_3843_; lean_object* v_eprBvProblem_3844_; lean_object* v___x_3846_; uint8_t v_isShared_3847_; uint8_t v_isSharedCheck_3880_; 
v___x_3832_ = lean_st_ref_get(v_a_3824_);
v_caches_3833_ = lean_ctor_get(v___x_3832_, 0);
lean_inc_ref(v_caches_3833_);
lean_dec(v___x_3832_);
v___x_3834_ = lean_unsigned_to_nat(0u);
v___x_3835_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_get(v_cacheId_3820_, v_caches_3833_);
v___x_3836_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1);
v___x_3837_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3837_, 0, v___x_3834_);
lean_ctor_set(v___x_3837_, 1, v___x_3835_);
lean_ctor_set(v___x_3837_, 2, v___x_3836_);
v___x_3838_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_set(v_cacheId_3820_, v___x_3836_, v_caches_3833_);
v___x_3839_ = lean_st_ref_take(v_a_3824_);
v_typeAnalysis_3840_ = lean_ctor_get(v___x_3839_, 1);
v_target_3841_ = lean_ctor_get(v___x_3839_, 2);
v_hypotheses_3842_ = lean_ctor_get(v___x_3839_, 3);
v_didChange_3843_ = lean_ctor_get_uint8(v___x_3839_, sizeof(void*)*5);
v_eprBvProblem_3844_ = lean_ctor_get(v___x_3839_, 4);
v_isSharedCheck_3880_ = !lean_is_exclusive(v___x_3839_);
if (v_isSharedCheck_3880_ == 0)
{
lean_object* v_unused_3881_; 
v_unused_3881_ = lean_ctor_get(v___x_3839_, 0);
lean_dec(v_unused_3881_);
v___x_3846_ = v___x_3839_;
v_isShared_3847_ = v_isSharedCheck_3880_;
goto v_resetjp_3845_;
}
else
{
lean_inc(v_eprBvProblem_3844_);
lean_inc(v_hypotheses_3842_);
lean_inc(v_target_3841_);
lean_inc(v_typeAnalysis_3840_);
lean_dec(v___x_3839_);
v___x_3846_ = lean_box(0);
v_isShared_3847_ = v_isSharedCheck_3880_;
goto v_resetjp_3845_;
}
v_resetjp_3845_:
{
lean_object* v___x_3849_; 
if (v_isShared_3847_ == 0)
{
lean_ctor_set(v___x_3846_, 0, v___x_3838_);
v___x_3849_ = v___x_3846_;
goto v_reusejp_3848_;
}
else
{
lean_object* v_reuseFailAlloc_3879_; 
v_reuseFailAlloc_3879_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3879_, 0, v___x_3838_);
lean_ctor_set(v_reuseFailAlloc_3879_, 1, v_typeAnalysis_3840_);
lean_ctor_set(v_reuseFailAlloc_3879_, 2, v_target_3841_);
lean_ctor_set(v_reuseFailAlloc_3879_, 3, v_hypotheses_3842_);
lean_ctor_set(v_reuseFailAlloc_3879_, 4, v_eprBvProblem_3844_);
lean_ctor_set_uint8(v_reuseFailAlloc_3879_, sizeof(void*)*5, v_didChange_3843_);
v___x_3849_ = v_reuseFailAlloc_3879_;
goto v_reusejp_3848_;
}
v_reusejp_3848_:
{
lean_object* v___x_3850_; lean_object* v_type_3851_; lean_object* v___x_3852_; lean_object* v___y_3853_; uint8_t v___y_3854_; 
v___x_3850_ = lean_st_ref_put(v_a_3824_, v___x_3849_);
v_type_3851_ = lean_ctor_get(v_hyp_3823_, 1);
lean_inc_ref(v_type_3851_);
v___x_3852_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_DSimp_dsimp___boxed), 11, 1);
lean_closure_set(v___x_3852_, 0, v_type_3851_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_DSimpM_run___redArg(v___x_3852_, v_methods_3821_, v_config_3822_, v___x_3837_, v_a_3825_, v_a_3826_, v_a_3827_, v_a_3828_, v_a_3829_, v_a_3830_);
v___y_3853_ = _res.v0;
v___y_3854_ = _res.v1;
}
if (v___y_3854_ == 0)
{
lean_object* v_fst_3855_; lean_object* v_snd_3856_; lean_object* v___x_3857_; lean_object* v_caches_3858_; lean_object* v_cache_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v_typeAnalysis_3862_; lean_object* v_target_3863_; lean_object* v_hypotheses_3864_; uint8_t v_didChange_3865_; lean_object* v_eprBvProblem_3866_; lean_object* v___x_3868_; uint8_t v_isShared_3869_; uint8_t v_isSharedCheck_3876_; 
v_fst_3855_ = lean_ctor_get(v___y_3853_, 0);
lean_inc(v_fst_3855_);
v_snd_3856_ = lean_ctor_get(v___y_3853_, 1);
lean_inc(v_snd_3856_);
lean_dec(v___y_3853_);
v___x_3857_ = lean_st_ref_get(v_a_3824_);
v_caches_3858_ = lean_ctor_get(v___x_3857_, 0);
lean_inc_ref(v_caches_3858_);
lean_dec(v___x_3857_);
v_cache_3859_ = lean_ctor_get(v_snd_3856_, 1);
lean_inc_ref(v_cache_3859_);
lean_dec(v_snd_3856_);
v___x_3860_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_set(v_cacheId_3820_, v_cache_3859_, v_caches_3858_);
v___x_3861_ = lean_st_ref_take(v_a_3824_);
v_typeAnalysis_3862_ = lean_ctor_get(v___x_3861_, 1);
v_target_3863_ = lean_ctor_get(v___x_3861_, 2);
v_hypotheses_3864_ = lean_ctor_get(v___x_3861_, 3);
v_didChange_3865_ = lean_ctor_get_uint8(v___x_3861_, sizeof(void*)*5);
v_eprBvProblem_3866_ = lean_ctor_get(v___x_3861_, 4);
v_isSharedCheck_3876_ = !lean_is_exclusive(v___x_3861_);
if (v_isSharedCheck_3876_ == 0)
{
lean_object* v_unused_3877_; 
v_unused_3877_ = lean_ctor_get(v___x_3861_, 0);
lean_dec(v_unused_3877_);
v___x_3868_ = v___x_3861_;
v_isShared_3869_ = v_isSharedCheck_3876_;
goto v_resetjp_3867_;
}
else
{
lean_inc(v_eprBvProblem_3866_);
lean_inc(v_hypotheses_3864_);
lean_inc(v_target_3863_);
lean_inc(v_typeAnalysis_3862_);
lean_dec(v___x_3861_);
v___x_3868_ = lean_box(0);
v_isShared_3869_ = v_isSharedCheck_3876_;
goto v_resetjp_3867_;
}
v_resetjp_3867_:
{
lean_object* v___x_3871_; 
if (v_isShared_3869_ == 0)
{
lean_ctor_set(v___x_3868_, 0, v___x_3860_);
v___x_3871_ = v___x_3868_;
goto v_reusejp_3870_;
}
else
{
lean_object* v_reuseFailAlloc_3875_; 
v_reuseFailAlloc_3875_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3875_, 0, v___x_3860_);
lean_ctor_set(v_reuseFailAlloc_3875_, 1, v_typeAnalysis_3862_);
lean_ctor_set(v_reuseFailAlloc_3875_, 2, v_target_3863_);
lean_ctor_set(v_reuseFailAlloc_3875_, 3, v_hypotheses_3864_);
lean_ctor_set(v_reuseFailAlloc_3875_, 4, v_eprBvProblem_3866_);
lean_ctor_set_uint8(v_reuseFailAlloc_3875_, sizeof(void*)*5, v_didChange_3865_);
v___x_3871_ = v_reuseFailAlloc_3875_;
goto v_reusejp_3870_;
}
v_reusejp_3870_:
{
lean_object* v___x_3872_; lean_object* v___y_3873_; uint8_t v___y_3874_; 
v___x_3872_ = lean_st_ref_put(v_a_3824_, v___x_3871_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(v_hyp_3823_, v_fst_3855_);
v___y_3873_ = _res.v0;
v___y_3874_ = _res.v1;
}
lean_dec(v_fst_3855_);
struct lean_results_1 _res = {v___y_3873_, v___y_3874_};
return _res;
}
}
}
else
{
uint8_t v_tag_3878_; 
lean_dec_ref(v_hyp_3823_);
v_tag_3878_ = 1;
struct lean_results_1 _res = {v___y_3853_, v_tag_3878_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg___boxed(lean_object* v_cacheId_3882_, lean_object* v_methods_3883_, lean_object* v_config_3884_, lean_object* v_hyp_3885_, lean_object* v_a_3886_, lean_object* v_a_3887_, lean_object* v_a_3888_, lean_object* v_a_3889_, lean_object* v_a_3890_, lean_object* v_a_3891_, lean_object* v_a_3892_, lean_object* v_a_3893_){
_start:
{
uint8_t v_cacheId_boxed_3894_; lean_object* v_res_3895_; 
v_cacheId_boxed_3894_ = lean_unbox(v_cacheId_3882_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v_cacheId_boxed_3894_, v_methods_3883_, v_config_3884_, v_hyp_3885_, v_a_3886_, v_a_3887_, v_a_3888_, v_a_3889_, v_a_3890_, v_a_3891_, v_a_3892_);
v_res_3895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3895_, 0, _res.v0);
}
lean_dec(v_a_3892_);
lean_dec_ref(v_a_3891_);
lean_dec(v_a_3890_);
lean_dec_ref(v_a_3889_);
lean_dec(v_a_3888_);
lean_dec_ref(v_a_3887_);
lean_dec(v_a_3886_);
return v_res_3895_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp(uint8_t v_cacheId_3896_, lean_object* v_methods_3897_, lean_object* v_config_3898_, lean_object* v_hyp_3899_, lean_object* v_a_3900_, lean_object* v_a_3901_, lean_object* v_a_3902_, lean_object* v_a_3903_, lean_object* v_a_3904_, lean_object* v_a_3905_, lean_object* v_a_3906_, lean_object* v_a_3907_, lean_object* v_a_3908_, lean_object* v_a_3909_, lean_object* v_a_3910_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v_cacheId_3896_, v_methods_3897_, v_config_3898_, v_hyp_3899_, v_a_3901_, v_a_3905_, v_a_3906_, v_a_3907_, v_a_3908_, v_a_3909_, v_a_3910_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___boxed(lean_object* v_cacheId_3914_, lean_object* v_methods_3915_, lean_object* v_config_3916_, lean_object* v_hyp_3917_, lean_object* v_a_3918_, lean_object* v_a_3919_, lean_object* v_a_3920_, lean_object* v_a_3921_, lean_object* v_a_3922_, lean_object* v_a_3923_, lean_object* v_a_3924_, lean_object* v_a_3925_, lean_object* v_a_3926_, lean_object* v_a_3927_, lean_object* v_a_3928_, lean_object* v_a_3929_){
_start:
{
uint8_t v_cacheId_boxed_3930_; lean_object* v_res_3931_; 
v_cacheId_boxed_3930_ = lean_unbox(v_cacheId_3914_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp(v_cacheId_boxed_3930_, v_methods_3915_, v_config_3916_, v_hyp_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_, v_a_3922_, v_a_3923_, v_a_3924_, v_a_3925_, v_a_3926_, v_a_3927_, v_a_3928_);
v_res_3931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3931_, 0, _res.v0);
}
lean_dec(v_a_3928_);
lean_dec_ref(v_a_3927_);
lean_dec(v_a_3926_);
lean_dec_ref(v_a_3925_);
lean_dec(v_a_3924_);
lean_dec_ref(v_a_3923_);
lean_dec(v_a_3922_);
lean_dec_ref(v_a_3921_);
lean_dec(v_a_3920_);
lean_dec(v_a_3919_);
lean_dec_ref(v_a_3918_);
return v_res_3931_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0(lean_object* v_snd_3932_, lean_object* v_a_3933_, lean_object* v___x_3934_, lean_object* v_____r_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_, lean_object* v___y_3946_){
_start:
{
lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; uint8_t v_tag_3951_; 
v___x_3948_ = lean_array_push(v_snd_3932_, v_a_3933_);
v___x_3949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3949_, 0, v___x_3934_);
lean_ctor_set(v___x_3949_, 1, v___x_3948_);
v___x_3950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3950_, 0, v___x_3949_);
v_tag_3951_ = 0;
struct lean_results_1 _res = {v___x_3950_, v_tag_3951_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0___boxed(lean_object* v_snd_3952_, lean_object* v_a_3953_, lean_object* v___x_3954_, lean_object* v_____r_3955_, lean_object* v___y_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_, lean_object* v___y_3960_, lean_object* v___y_3961_, lean_object* v___y_3962_, lean_object* v___y_3963_, lean_object* v___y_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_){
_start:
{
lean_object* v_res_3968_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0(v_snd_3952_, v_a_3953_, v___x_3954_, v_____r_3955_, v___y_3956_, v___y_3957_, v___y_3958_, v___y_3959_, v___y_3960_, v___y_3961_, v___y_3962_, v___y_3963_, v___y_3964_, v___y_3965_, v___y_3966_);
v_res_3968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3968_, 0, _res.v0);
}
lean_dec(v___y_3966_);
lean_dec_ref(v___y_3965_);
lean_dec(v___y_3964_);
lean_dec_ref(v___y_3963_);
lean_dec(v___y_3962_);
lean_dec_ref(v___y_3961_);
lean_dec(v___y_3960_);
lean_dec_ref(v___y_3959_);
lean_dec(v___y_3958_);
lean_dec(v___y_3957_);
lean_dec_ref(v___y_3956_);
return v_res_3968_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(uint8_t v___x_3969_, lean_object* v___f_3970_, lean_object* v_____r_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_){
_start:
{
lean_object* v___x_3984_; lean_object* v_caches_3985_; lean_object* v_typeAnalysis_3986_; lean_object* v_target_3987_; lean_object* v_hypotheses_3988_; lean_object* v_eprBvProblem_3989_; lean_object* v___x_3991_; uint8_t v_isShared_3992_; uint8_t v_isSharedCheck_3999_; 
v___x_3984_ = lean_st_ref_take(v___y_3973_);
v_caches_3985_ = lean_ctor_get(v___x_3984_, 0);
v_typeAnalysis_3986_ = lean_ctor_get(v___x_3984_, 1);
v_target_3987_ = lean_ctor_get(v___x_3984_, 2);
v_hypotheses_3988_ = lean_ctor_get(v___x_3984_, 3);
v_eprBvProblem_3989_ = lean_ctor_get(v___x_3984_, 4);
v_isSharedCheck_3999_ = !lean_is_exclusive(v___x_3984_);
if (v_isSharedCheck_3999_ == 0)
{
v___x_3991_ = v___x_3984_;
v_isShared_3992_ = v_isSharedCheck_3999_;
goto v_resetjp_3990_;
}
else
{
lean_inc(v_eprBvProblem_3989_);
lean_inc(v_hypotheses_3988_);
lean_inc(v_target_3987_);
lean_inc(v_typeAnalysis_3986_);
lean_inc(v_caches_3985_);
lean_dec(v___x_3984_);
v___x_3991_ = lean_box(0);
v_isShared_3992_ = v_isSharedCheck_3999_;
goto v_resetjp_3990_;
}
v_resetjp_3990_:
{
lean_object* v___x_3993_; lean_object* v___x_3995_; 
v___x_3993_ = lean_box(0);
if (v_isShared_3992_ == 0)
{
v___x_3995_ = v___x_3991_;
goto v_reusejp_3994_;
}
else
{
lean_object* v_reuseFailAlloc_3998_; 
v_reuseFailAlloc_3998_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3998_, 0, v_caches_3985_);
lean_ctor_set(v_reuseFailAlloc_3998_, 1, v_typeAnalysis_3986_);
lean_ctor_set(v_reuseFailAlloc_3998_, 2, v_target_3987_);
lean_ctor_set(v_reuseFailAlloc_3998_, 3, v_hypotheses_3988_);
lean_ctor_set(v_reuseFailAlloc_3998_, 4, v_eprBvProblem_3989_);
v___x_3995_ = v_reuseFailAlloc_3998_;
goto v_reusejp_3994_;
}
v_reusejp_3994_:
{
lean_object* v___x_3996_; lean_object* v___x_3997_; 
lean_ctor_set_uint8(v___x_3995_, sizeof(void*)*5, v___x_3969_);
v___x_3996_ = lean_st_ref_put(v___y_3973_, v___x_3995_);
lean_inc(v___y_3982_);
lean_inc_ref(v___y_3981_);
lean_inc(v___y_3980_);
lean_inc_ref(v___y_3979_);
lean_inc(v___y_3978_);
lean_inc_ref(v___y_3977_);
lean_inc(v___y_3976_);
lean_inc_ref(v___y_3975_);
lean_inc(v___y_3974_);
lean_inc(v___y_3973_);
lean_inc_ref(v___y_3972_);
v___x_3997_ = lean_apply_13(v___f_3970_, v___x_3993_, v___y_3972_, v___y_3973_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3997_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3997_);
lean_dec_ref(v___x_3997_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1___boxed(lean_object* v___x_4000_, lean_object* v___f_4001_, lean_object* v_____r_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_, lean_object* v___y_4005_, lean_object* v___y_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_){
_start:
{
uint8_t v___x_19085__boxed_4015_; lean_object* v_res_4016_; 
v___x_19085__boxed_4015_ = lean_unbox(v___x_4000_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(v___x_19085__boxed_4015_, v___f_4001_, v_____r_4002_, v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_, v___y_4007_, v___y_4008_, v___y_4009_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_);
v_res_4016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4016_, 0, _res.v0);
}
lean_dec(v___y_4013_);
lean_dec_ref(v___y_4012_);
lean_dec(v___y_4011_);
lean_dec_ref(v___y_4010_);
lean_dec(v___y_4009_);
lean_dec_ref(v___y_4008_);
lean_dec(v___y_4007_);
lean_dec_ref(v___y_4006_);
lean_dec(v___y_4005_);
lean_dec(v___y_4004_);
lean_dec_ref(v___y_4003_);
return v_res_4016_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2(lean_object* v___x_4017_, lean_object* v_hypotheses_4018_, uint8_t v_cacheId_4019_, lean_object* v_methods_4020_, lean_object* v_config_4021_, lean_object* v___x_4022_, lean_object* v___x_4023_, lean_object* v___x_4024_, lean_object* v_toMonadRef_4025_, lean_object* v___f_4026_, lean_object* v_next_4027_, lean_object* v_acc_4028_, lean_object* v_h_4029_, lean_object* v_G_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_){
_start:
{
lean_object* v___y_4044_; uint8_t v___x_4054_; 
v___x_4054_ = lean_nat_dec_lt(v_next_4027_, v___x_4017_);
if (v___x_4054_ == 0)
{
uint8_t v_tag_4055_; 
lean_dec_ref(v_G_4030_);
lean_dec(v___f_4026_);
lean_dec_ref(v_toMonadRef_4025_);
lean_dec_ref(v___x_4024_);
lean_dec_ref(v___x_4023_);
lean_dec(v___x_4022_);
lean_dec_ref(v_config_4021_);
lean_dec_ref(v_methods_4020_);
v_tag_4055_ = 0;
struct lean_results_1 _res = {v_acc_4028_, v_tag_4055_};
return _res;
}
else
{
lean_object* v_snd_4056_; lean_object* v___x_4058_; uint8_t v_isShared_4059_; uint8_t v_isSharedCheck_4102_; 
v_snd_4056_ = lean_ctor_get(v_acc_4028_, 1);
v_isSharedCheck_4102_ = !lean_is_exclusive(v_acc_4028_);
if (v_isSharedCheck_4102_ == 0)
{
lean_object* v_unused_4103_; 
v_unused_4103_ = lean_ctor_get(v_acc_4028_, 0);
lean_dec(v_unused_4103_);
v___x_4058_ = v_acc_4028_;
v_isShared_4059_ = v_isSharedCheck_4102_;
goto v_resetjp_4057_;
}
else
{
lean_inc(v_snd_4056_);
lean_dec(v_acc_4028_);
v___x_4058_ = lean_box(0);
v_isShared_4059_ = v_isSharedCheck_4102_;
goto v_resetjp_4057_;
}
v_resetjp_4057_:
{
lean_object* v___x_4060_; lean_object* v___y_4061_; uint8_t v___y_4062_; 
v___x_4060_ = lean_array_fget_borrowed(v_hypotheses_4018_, v_next_4027_);
lean_inc(v___x_4060_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(v_cacheId_4019_, v_methods_4020_, v_config_4021_, v___x_4060_, v___y_4032_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_);
v___y_4061_ = _res.v0;
v___y_4062_ = _res.v1;
}
if (v___y_4062_ == 0)
{
lean_object* v_type_4063_; lean_object* v_value_4064_; uint8_t v___x_4065_; 
v_type_4063_ = lean_ctor_get(v___y_4061_, 1);
v_value_4064_ = lean_ctor_get(v___y_4061_, 2);
v___x_4065_ = l_Lean_Expr_isFalse(v_type_4063_);
if (v___x_4065_ == 0)
{
lean_object* v_type_4066_; lean_object* v___f_4067_; uint8_t v___x_4068_; 
lean_del_object(v___x_4058_);
v_type_4066_ = lean_ctor_get(v___x_4060_, 1);
lean_inc(v___x_4022_);
lean_inc(v___y_4061_);
lean_inc(v_snd_4056_);
v___f_4067_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0___boxed), 16, 3);
lean_closure_set(v___f_4067_, 0, v_snd_4056_);
lean_closure_set(v___f_4067_, 1, v___y_4061_);
lean_closure_set(v___f_4067_, 2, v___x_4022_);
v___x_4068_ = lean_expr_eqv(v_type_4066_, v_type_4063_);
if (v___x_4068_ == 0)
{
lean_object* v_toCold_4069_; lean_object* v_options_4070_; lean_object* v_inheritedTraceOptions_4071_; uint8_t v_hasTrace_4072_; 
lean_inc_ref(v_type_4063_);
lean_dec(v___y_4061_);
lean_dec(v_snd_4056_);
lean_dec(v___x_4022_);
v_toCold_4069_ = lean_ctor_get(v___y_4040_, 0);
v_options_4070_ = lean_ctor_get(v_toCold_4069_, 2);
v_inheritedTraceOptions_4071_ = lean_ctor_get(v_toCold_4069_, 11);
v_hasTrace_4072_ = lean_ctor_get_uint8(v_options_4070_, sizeof(void*)*1);
if (v_hasTrace_4072_ == 0)
{
lean_dec_ref(v_type_4063_);
lean_dec(v___f_4026_);
lean_dec_ref(v_toMonadRef_4025_);
lean_dec_ref(v___x_4024_);
lean_dec_ref(v___x_4023_);
goto v___jp_4073_;
}
else
{
lean_object* v___x_4076_; lean_object* v___x_4077_; uint8_t v___x_4078_; 
v___x_4076_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_4077_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_4078_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4071_, v_options_4070_, v___x_4077_);
if (v___x_4078_ == 0)
{
lean_dec_ref(v_type_4063_);
lean_dec(v___f_4026_);
lean_dec_ref(v_toMonadRef_4025_);
lean_dec_ref(v___x_4024_);
lean_dec_ref(v___x_4023_);
goto v___jp_4073_;
}
else
{
lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; lean_object* v___x_19010__overap_4084_; lean_object* v___x_4085_; 
lean_inc_ref(v_type_4066_);
v___x_4079_ = l_Lean_MessageData_ofExpr(v_type_4066_);
v___x_4080_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
v___x_4081_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4081_, 0, v___x_4079_);
lean_ctor_set(v___x_4081_, 1, v___x_4080_);
v___x_4082_ = l_Lean_MessageData_ofExpr(v_type_4063_);
v___x_4083_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4083_, 0, v___x_4081_);
lean_ctor_set(v___x_4083_, 1, v___x_4082_);
v___x_19010__overap_4084_ = l_Lean_addTrace___redArg(v___x_4023_, v___x_4024_, v_toMonadRef_4025_, v___f_4026_, v___x_4076_, v___x_4083_);
lean_inc(v___y_4041_);
lean_inc_ref(v___y_4040_);
lean_inc(v___y_4039_);
lean_inc_ref(v___y_4038_);
lean_inc(v___y_4037_);
lean_inc_ref(v___y_4036_);
lean_inc(v___y_4035_);
lean_inc_ref(v___y_4034_);
lean_inc(v___y_4033_);
lean_inc(v___y_4032_);
lean_inc_ref(v___y_4031_);
v___x_4085_ = lean_apply_12(v___x_19010__overap_4084_, v___y_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_, lean_box(0));
if (lean_obj_tag(v___x_4085_) == 0)
{
lean_object* v_a_4086_; lean_object* v___x_4087_; 
v_a_4086_ = lean_ctor_get(v___x_4085_, 0);
lean_inc(v_a_4086_);
lean_dec_ref_known(v___x_4085_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(v___x_4054_, v___f_4067_, v_a_4086_, v___y_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_);
v___x_4087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4087_, 0, _res.v0);
}
v___y_4044_ = v___x_4087_;
goto v___jp_4043_;
}
else
{
lean_object* v_a_4088_; uint8_t v_tag_4089_; 
lean_dec_ref(v___f_4067_);
lean_dec_ref(v_G_4030_);
v_a_4088_ = lean_ctor_get(v___x_4085_, 0);
lean_inc(v_a_4088_);
lean_dec_ref_known(v___x_4085_, 1);
v_tag_4089_ = 1;
struct lean_results_1 _res = {v_a_4088_, v_tag_4089_};
return _res;
}
}
}
v___jp_4073_:
{
lean_object* v___x_4074_; lean_object* v___x_4075_; 
v___x_4074_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(v___x_4054_, v___f_4067_, v___x_4074_, v___y_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_);
v___x_4075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4075_, 0, _res.v0);
}
v___y_4044_ = v___x_4075_;
goto v___jp_4043_;
}
}
else
{
lean_object* v___x_4090_; lean_object* v___x_4091_; 
lean_dec_ref(v___f_4067_);
lean_dec(v___f_4026_);
lean_dec_ref(v_toMonadRef_4025_);
lean_dec_ref(v___x_4024_);
lean_dec_ref(v___x_4023_);
v___x_4090_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0(v_snd_4056_, v___y_4061_, v___x_4022_, v___x_4090_, v___y_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_);
v___x_4091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4091_, 0, _res.v0);
}
v___y_4044_ = v___x_4091_;
goto v___jp_4043_;
}
}
else
{
lean_object* v___y_4092_; uint8_t v___y_4093_; 
lean_inc_ref(v_value_4064_);
lean_dec(v___y_4061_);
lean_dec_ref(v_G_4030_);
lean_dec(v___f_4026_);
lean_dec_ref(v_toMonadRef_4025_);
lean_dec_ref(v___x_4024_);
lean_dec_ref(v___x_4023_);
lean_dec(v___x_4022_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_4064_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_);
v___y_4092_ = _res.v0;
v___y_4093_ = _res.v1;
}
if (v___y_4093_ == 0)
{
lean_object* v___x_4094_; lean_object* v___x_4095_; lean_object* v___x_4097_; 
lean_dec(v___y_4092_);
v___x_4094_ = lean_box(v___x_4054_);
v___x_4095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4095_, 0, v___x_4094_);
if (v_isShared_4059_ == 0)
{
lean_ctor_set(v___x_4058_, 0, v___x_4095_);
v___x_4097_ = v___x_4058_;
goto v_reusejp_4096_;
}
else
{
lean_object* v_reuseFailAlloc_4099_; 
v_reuseFailAlloc_4099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4099_, 0, v___x_4095_);
lean_ctor_set(v_reuseFailAlloc_4099_, 1, v_snd_4056_);
v___x_4097_ = v_reuseFailAlloc_4099_;
goto v_reusejp_4096_;
}
v_reusejp_4096_:
{
uint8_t v_tag_4098_; 
v_tag_4098_ = 0;
struct lean_results_1 _res = {v___x_4097_, v_tag_4098_};
return _res;
}
}
else
{
uint8_t v_tag_4100_; 
lean_del_object(v___x_4058_);
lean_dec(v_snd_4056_);
v_tag_4100_ = 1;
struct lean_results_1 _res = {v___y_4092_, v_tag_4100_};
return _res;
}
}
}
else
{
uint8_t v_tag_4101_; 
lean_del_object(v___x_4058_);
lean_dec(v_snd_4056_);
lean_dec_ref(v_G_4030_);
lean_dec(v___f_4026_);
lean_dec_ref(v_toMonadRef_4025_);
lean_dec_ref(v___x_4024_);
lean_dec_ref(v___x_4023_);
lean_dec(v___x_4022_);
v_tag_4101_ = 1;
struct lean_results_1 _res = {v___y_4061_, v_tag_4101_};
return _res;
}
}
}
v___jp_4043_:
{
if (lean_ptr_tag(v___y_4044_) == 0)
{
lean_object* v_a_4045_; 
v_a_4045_ = lean_ctor_get(v___y_4044_, 0);
lean_inc(v_a_4045_);
lean_dec_ref_known(v___y_4044_, 1);
if (lean_obj_tag(v_a_4045_) == 0)
{
lean_object* v_a_4046_; uint8_t v_tag_4047_; 
lean_dec_ref(v_G_4030_);
v_a_4046_ = lean_ctor_get(v_a_4045_, 0);
lean_inc(v_a_4046_);
lean_dec_ref_known(v_a_4045_, 1);
v_tag_4047_ = 0;
struct lean_results_1 _res = {v_a_4046_, v_tag_4047_};
return _res;
}
else
{
lean_object* v_a_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; 
v_a_4048_ = lean_ctor_get(v_a_4045_, 0);
lean_inc(v_a_4048_);
lean_dec_ref_known(v_a_4045_, 1);
v___x_4049_ = lean_unsigned_to_nat(1u);
v___x_4050_ = lean_nat_add(v_next_4027_, v___x_4049_);
lean_inc(v___y_4041_);
lean_inc_ref(v___y_4040_);
lean_inc(v___y_4039_);
lean_inc_ref(v___y_4038_);
lean_inc(v___y_4037_);
lean_inc_ref(v___y_4036_);
lean_inc(v___y_4035_);
lean_inc_ref(v___y_4034_);
lean_inc(v___y_4033_);
lean_inc(v___y_4032_);
lean_inc_ref(v___y_4031_);
v___x_4051_ = lean_apply_16(v_G_4030_, v___x_4050_, v_a_4048_, lean_box(0), lean_box(0), v___y_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4051_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4051_);
lean_dec_ref(v___x_4051_);
return _res;
}
}
else
{
lean_object* v_a_4052_; uint8_t v_tag_4053_; 
lean_dec_ref(v_G_4030_);
v_a_4052_ = lean_ctor_get(v___y_4044_, 0);
lean_inc(v_a_4052_);
lean_dec_ref_known(v___y_4044_, 1);
v_tag_4053_ = 1;
struct lean_results_1 _res = {v_a_4052_, v_tag_4053_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2___boxed(lean_object** _args){
lean_object* v___x_4104_ = _args[0];
lean_object* v_hypotheses_4105_ = _args[1];
lean_object* v_cacheId_4106_ = _args[2];
lean_object* v_methods_4107_ = _args[3];
lean_object* v_config_4108_ = _args[4];
lean_object* v___x_4109_ = _args[5];
lean_object* v___x_4110_ = _args[6];
lean_object* v___x_4111_ = _args[7];
lean_object* v_toMonadRef_4112_ = _args[8];
lean_object* v___f_4113_ = _args[9];
lean_object* v_next_4114_ = _args[10];
lean_object* v_acc_4115_ = _args[11];
lean_object* v_h_4116_ = _args[12];
lean_object* v_G_4117_ = _args[13];
lean_object* v___y_4118_ = _args[14];
lean_object* v___y_4119_ = _args[15];
lean_object* v___y_4120_ = _args[16];
lean_object* v___y_4121_ = _args[17];
lean_object* v___y_4122_ = _args[18];
lean_object* v___y_4123_ = _args[19];
lean_object* v___y_4124_ = _args[20];
lean_object* v___y_4125_ = _args[21];
lean_object* v___y_4126_ = _args[22];
lean_object* v___y_4127_ = _args[23];
lean_object* v___y_4128_ = _args[24];
lean_object* v___y_4129_ = _args[25];
_start:
{
uint8_t v_cacheId_boxed_4130_; lean_object* v_res_4131_; 
v_cacheId_boxed_4130_ = lean_unbox(v_cacheId_4106_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2(v___x_4104_, v_hypotheses_4105_, v_cacheId_boxed_4130_, v_methods_4107_, v_config_4108_, v___x_4109_, v___x_4110_, v___x_4111_, v_toMonadRef_4112_, v___f_4113_, v_next_4114_, v_acc_4115_, v_h_4116_, v_G_4117_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_, v___y_4128_);
v_res_4131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4131_, 0, _res.v0);
}
lean_dec(v___y_4128_);
lean_dec_ref(v___y_4127_);
lean_dec(v___y_4126_);
lean_dec_ref(v___y_4125_);
lean_dec(v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec(v___y_4122_);
lean_dec_ref(v___y_4121_);
lean_dec(v___y_4120_);
lean_dec(v___y_4119_);
lean_dec_ref(v___y_4118_);
lean_dec(v_next_4114_);
lean_dec_ref(v_hypotheses_4105_);
lean_dec(v___x_4104_);
return v_res_4131_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps(uint8_t v_cacheId_4132_, lean_object* v_methods_4133_, lean_object* v_config_4134_, lean_object* v_a_4135_, lean_object* v_a_4136_, lean_object* v_a_4137_, lean_object* v_a_4138_, lean_object* v_a_4139_, lean_object* v_a_4140_, lean_object* v_a_4141_, lean_object* v_a_4142_, lean_object* v_a_4143_, lean_object* v_a_4144_, lean_object* v_a_4145_){
_start:
{
lean_object* v___x_4147_; lean_object* v_toApplicative_4148_; lean_object* v_toFunctor_4149_; lean_object* v_toSeq_4150_; lean_object* v_toSeqLeft_4151_; lean_object* v_toSeqRight_4152_; lean_object* v___f_4153_; lean_object* v___f_4154_; lean_object* v___f_4155_; lean_object* v___f_4156_; lean_object* v___x_4157_; lean_object* v___f_4158_; lean_object* v___f_4159_; lean_object* v___f_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v_toApplicative_4164_; lean_object* v___x_4166_; uint8_t v_isShared_4167_; uint8_t v_isSharedCheck_4238_; 
v___x_4147_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_4148_ = lean_ctor_get(v___x_4147_, 0);
v_toFunctor_4149_ = lean_ctor_get(v_toApplicative_4148_, 0);
v_toSeq_4150_ = lean_ctor_get(v_toApplicative_4148_, 2);
v_toSeqLeft_4151_ = lean_ctor_get(v_toApplicative_4148_, 3);
v_toSeqRight_4152_ = lean_ctor_get(v_toApplicative_4148_, 4);
v___f_4153_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_4154_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_4149_, 2);
v___f_4155_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4155_, 0, v_toFunctor_4149_);
v___f_4156_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4156_, 0, v_toFunctor_4149_);
v___x_4157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4157_, 0, v___f_4155_);
lean_ctor_set(v___x_4157_, 1, v___f_4156_);
lean_inc(v_toSeqRight_4152_);
v___f_4158_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4158_, 0, v_toSeqRight_4152_);
lean_inc(v_toSeqLeft_4151_);
v___f_4159_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4159_, 0, v_toSeqLeft_4151_);
lean_inc(v_toSeq_4150_);
v___f_4160_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4160_, 0, v_toSeq_4150_);
v___x_4161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4161_, 0, v___x_4157_);
lean_ctor_set(v___x_4161_, 1, v___f_4153_);
lean_ctor_set(v___x_4161_, 2, v___f_4160_);
lean_ctor_set(v___x_4161_, 3, v___f_4159_);
lean_ctor_set(v___x_4161_, 4, v___f_4158_);
v___x_4162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4162_, 0, v___x_4161_);
lean_ctor_set(v___x_4162_, 1, v___f_4154_);
v___x_4163_ = l_StateRefT_x27_instMonad___redArg(v___x_4162_);
v_toApplicative_4164_ = lean_ctor_get(v___x_4163_, 0);
v_isSharedCheck_4238_ = !lean_is_exclusive(v___x_4163_);
if (v_isSharedCheck_4238_ == 0)
{
lean_object* v_unused_4239_; 
v_unused_4239_ = lean_ctor_get(v___x_4163_, 1);
lean_dec(v_unused_4239_);
v___x_4166_ = v___x_4163_;
v_isShared_4167_ = v_isSharedCheck_4238_;
goto v_resetjp_4165_;
}
else
{
lean_inc(v_toApplicative_4164_);
lean_dec(v___x_4163_);
v___x_4166_ = lean_box(0);
v_isShared_4167_ = v_isSharedCheck_4238_;
goto v_resetjp_4165_;
}
v_resetjp_4165_:
{
lean_object* v_toFunctor_4168_; lean_object* v_toSeq_4169_; lean_object* v_toSeqLeft_4170_; lean_object* v_toSeqRight_4171_; lean_object* v___x_4173_; uint8_t v_isShared_4174_; uint8_t v_isSharedCheck_4236_; 
v_toFunctor_4168_ = lean_ctor_get(v_toApplicative_4164_, 0);
v_toSeq_4169_ = lean_ctor_get(v_toApplicative_4164_, 2);
v_toSeqLeft_4170_ = lean_ctor_get(v_toApplicative_4164_, 3);
v_toSeqRight_4171_ = lean_ctor_get(v_toApplicative_4164_, 4);
v_isSharedCheck_4236_ = !lean_is_exclusive(v_toApplicative_4164_);
if (v_isSharedCheck_4236_ == 0)
{
lean_object* v_unused_4237_; 
v_unused_4237_ = lean_ctor_get(v_toApplicative_4164_, 1);
lean_dec(v_unused_4237_);
v___x_4173_ = v_toApplicative_4164_;
v_isShared_4174_ = v_isSharedCheck_4236_;
goto v_resetjp_4172_;
}
else
{
lean_inc(v_toSeqRight_4171_);
lean_inc(v_toSeqLeft_4170_);
lean_inc(v_toSeq_4169_);
lean_inc(v_toFunctor_4168_);
lean_dec(v_toApplicative_4164_);
v___x_4173_ = lean_box(0);
v_isShared_4174_ = v_isSharedCheck_4236_;
goto v_resetjp_4172_;
}
v_resetjp_4172_:
{
lean_object* v___f_4175_; lean_object* v___f_4176_; lean_object* v___f_4177_; lean_object* v___f_4178_; lean_object* v___x_4179_; lean_object* v___f_4180_; lean_object* v___f_4181_; lean_object* v___f_4182_; lean_object* v___x_4184_; 
v___f_4175_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_4176_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_4168_);
v___f_4177_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4177_, 0, v_toFunctor_4168_);
v___f_4178_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4178_, 0, v_toFunctor_4168_);
v___x_4179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4179_, 0, v___f_4177_);
lean_ctor_set(v___x_4179_, 1, v___f_4178_);
v___f_4180_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4180_, 0, v_toSeqRight_4171_);
v___f_4181_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4181_, 0, v_toSeqLeft_4170_);
v___f_4182_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4182_, 0, v_toSeq_4169_);
if (v_isShared_4174_ == 0)
{
lean_ctor_set(v___x_4173_, 4, v___f_4180_);
lean_ctor_set(v___x_4173_, 3, v___f_4181_);
lean_ctor_set(v___x_4173_, 2, v___f_4182_);
lean_ctor_set(v___x_4173_, 1, v___f_4175_);
lean_ctor_set(v___x_4173_, 0, v___x_4179_);
v___x_4184_ = v___x_4173_;
goto v_reusejp_4183_;
}
else
{
lean_object* v_reuseFailAlloc_4235_; 
v_reuseFailAlloc_4235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4235_, 0, v___x_4179_);
lean_ctor_set(v_reuseFailAlloc_4235_, 1, v___f_4175_);
lean_ctor_set(v_reuseFailAlloc_4235_, 2, v___f_4182_);
lean_ctor_set(v_reuseFailAlloc_4235_, 3, v___f_4181_);
lean_ctor_set(v_reuseFailAlloc_4235_, 4, v___f_4180_);
v___x_4184_ = v_reuseFailAlloc_4235_;
goto v_reusejp_4183_;
}
v_reusejp_4183_:
{
lean_object* v___x_4186_; 
if (v_isShared_4167_ == 0)
{
lean_ctor_set(v___x_4166_, 1, v___f_4176_);
lean_ctor_set(v___x_4166_, 0, v___x_4184_);
v___x_4186_ = v___x_4166_;
goto v_reusejp_4185_;
}
else
{
lean_object* v_reuseFailAlloc_4234_; 
v_reuseFailAlloc_4234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4234_, 0, v___x_4184_);
lean_ctor_set(v_reuseFailAlloc_4234_, 1, v___f_4176_);
v___x_4186_ = v_reuseFailAlloc_4234_;
goto v_reusejp_4185_;
}
v_reusejp_4185_:
{
lean_object* v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v_toMonadRef_4195_; lean_object* v___f_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; lean_object* v_hypotheses_4199_; lean_object* v___x_4200_; lean_object* v_newHyps_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___f_4205_; lean_object* v___x_4206_; lean_object* v___x_18908__overap_4207_; lean_object* v___x_4208_; 
v___x_4187_ = l_StateRefT_x27_instMonad___redArg(v___x_4186_);
v___x_4188_ = l_ReaderT_instMonad___redArg(v___x_4187_);
v___x_4189_ = l_StateRefT_x27_instMonad___redArg(v___x_4188_);
v___x_4190_ = l_ReaderT_instMonad___redArg(v___x_4189_);
v___x_4191_ = l_ReaderT_instMonad___redArg(v___x_4190_);
v___x_4192_ = l_StateRefT_x27_instMonad___redArg(v___x_4191_);
v___x_4193_ = l_ReaderT_instMonad___redArg(v___x_4192_);
v___x_4194_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21);
v_toMonadRef_4195_ = lean_ctor_get(v___x_4194_, 0);
v___f_4196_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35);
v___x_4197_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10);
v___x_4198_ = lean_st_ref_get(v_a_4136_);
v_hypotheses_4199_ = lean_ctor_get(v___x_4198_, 3);
lean_inc_ref(v_hypotheses_4199_);
lean_dec(v___x_4198_);
v___x_4200_ = lean_array_get_size(v_hypotheses_4199_);
v_newHyps_4201_ = lean_mk_empty_array_with_capacity(v___x_4200_);
v___x_4202_ = lean_unsigned_to_nat(0u);
v___x_4203_ = lean_box(0);
v___x_4204_ = lean_box(v_cacheId_4132_);
lean_inc_ref(v_toMonadRef_4195_);
v___f_4205_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2___boxed), 26, 10);
lean_closure_set(v___f_4205_, 0, v___x_4200_);
lean_closure_set(v___f_4205_, 1, v_hypotheses_4199_);
lean_closure_set(v___f_4205_, 2, v___x_4204_);
lean_closure_set(v___f_4205_, 3, v_methods_4133_);
lean_closure_set(v___f_4205_, 4, v_config_4134_);
lean_closure_set(v___f_4205_, 5, v___x_4203_);
lean_closure_set(v___f_4205_, 6, v___x_4193_);
lean_closure_set(v___f_4205_, 7, v___x_4197_);
lean_closure_set(v___f_4205_, 8, v_toMonadRef_4195_);
lean_closure_set(v___f_4205_, 9, v___f_4196_);
v___x_4206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4206_, 0, v___x_4203_);
lean_ctor_set(v___x_4206_, 1, v_newHyps_4201_);
v___x_18908__overap_4207_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_4205_, v___x_4202_, v___x_4206_, lean_box(0));
lean_inc(v_a_4145_);
lean_inc_ref(v_a_4144_);
lean_inc(v_a_4143_);
lean_inc_ref(v_a_4142_);
lean_inc(v_a_4141_);
lean_inc_ref(v_a_4140_);
lean_inc(v_a_4139_);
lean_inc_ref(v_a_4138_);
lean_inc(v_a_4137_);
lean_inc(v_a_4136_);
lean_inc_ref(v_a_4135_);
v___x_4208_ = lean_apply_12(v___x_18908__overap_4207_, v_a_4135_, v_a_4136_, v_a_4137_, v_a_4138_, v_a_4139_, v_a_4140_, v_a_4141_, v_a_4142_, v_a_4143_, v_a_4144_, v_a_4145_, lean_box(0));
if (lean_obj_tag(v___x_4208_) == 0)
{
lean_object* v_a_4209_; lean_object* v_fst_4210_; 
v_a_4209_ = lean_ctor_get(v___x_4208_, 0);
lean_inc(v_a_4209_);
lean_dec_ref_known(v___x_4208_, 1);
v_fst_4210_ = lean_ctor_get(v_a_4209_, 0);
if (!lean_is_scalar(v_fst_4210_))
{
lean_object* v_val_4230_; uint8_t v_tag_4231_; 
lean_inc_ref(v_fst_4210_);
lean_dec(v_a_4209_);
v_val_4230_ = lean_ctor_get(v_fst_4210_, 0);
lean_inc(v_val_4230_);
lean_dec_ref_known(v_fst_4210_, 1);
v_tag_4231_ = 0;
struct lean_results_1 _res = {v_val_4230_, v_tag_4231_};
return _res;
}
else
{
lean_object* v_snd_4211_; lean_object* v___x_4212_; lean_object* v_caches_4213_; lean_object* v_typeAnalysis_4214_; lean_object* v_target_4215_; uint8_t v_didChange_4216_; lean_object* v_eprBvProblem_4217_; lean_object* v___x_4219_; uint8_t v_isShared_4220_; uint8_t v_isSharedCheck_4228_; 
v_snd_4211_ = lean_ctor_get(v_a_4209_, 1);
lean_inc(v_snd_4211_);
lean_dec(v_a_4209_);
v___x_4212_ = lean_st_ref_take(v_a_4136_);
v_caches_4213_ = lean_ctor_get(v___x_4212_, 0);
v_typeAnalysis_4214_ = lean_ctor_get(v___x_4212_, 1);
v_target_4215_ = lean_ctor_get(v___x_4212_, 2);
v_didChange_4216_ = lean_ctor_get_uint8(v___x_4212_, sizeof(void*)*5);
v_eprBvProblem_4217_ = lean_ctor_get(v___x_4212_, 4);
v_isSharedCheck_4228_ = !lean_is_exclusive(v___x_4212_);
if (v_isSharedCheck_4228_ == 0)
{
lean_object* v_unused_4229_; 
v_unused_4229_ = lean_ctor_get(v___x_4212_, 3);
lean_dec(v_unused_4229_);
v___x_4219_ = v___x_4212_;
v_isShared_4220_ = v_isSharedCheck_4228_;
goto v_resetjp_4218_;
}
else
{
lean_inc(v_eprBvProblem_4217_);
lean_inc(v_target_4215_);
lean_inc(v_typeAnalysis_4214_);
lean_inc(v_caches_4213_);
lean_dec(v___x_4212_);
v___x_4219_ = lean_box(0);
v_isShared_4220_ = v_isSharedCheck_4228_;
goto v_resetjp_4218_;
}
v_resetjp_4218_:
{
lean_object* v___x_4222_; 
if (v_isShared_4220_ == 0)
{
lean_ctor_set(v___x_4219_, 3, v_snd_4211_);
v___x_4222_ = v___x_4219_;
goto v_reusejp_4221_;
}
else
{
lean_object* v_reuseFailAlloc_4227_; 
v_reuseFailAlloc_4227_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4227_, 0, v_caches_4213_);
lean_ctor_set(v_reuseFailAlloc_4227_, 1, v_typeAnalysis_4214_);
lean_ctor_set(v_reuseFailAlloc_4227_, 2, v_target_4215_);
lean_ctor_set(v_reuseFailAlloc_4227_, 3, v_snd_4211_);
lean_ctor_set(v_reuseFailAlloc_4227_, 4, v_eprBvProblem_4217_);
lean_ctor_set_uint8(v_reuseFailAlloc_4227_, sizeof(void*)*5, v_didChange_4216_);
v___x_4222_ = v_reuseFailAlloc_4227_;
goto v_reusejp_4221_;
}
v_reusejp_4221_:
{
lean_object* v___x_4223_; uint8_t v___x_4224_; uint8_t v_tag_4225_; lean_object* v___x_4226_; 
v___x_4223_ = lean_st_ref_put(v_a_4136_, v___x_4222_);
v___x_4224_ = 0;
v_tag_4225_ = 0;
v___x_4226_ = lean_box(v___x_4224_);
struct lean_results_1 _res = {v___x_4226_, v_tag_4225_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4232_; uint8_t v_tag_4233_; 
v_a_4232_ = lean_ctor_get(v___x_4208_, 0);
lean_inc(v_a_4232_);
lean_dec_ref_known(v___x_4208_, 1);
v_tag_4233_ = 1;
struct lean_results_1 _res = {v_a_4232_, v_tag_4233_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___boxed(lean_object* v_cacheId_4240_, lean_object* v_methods_4241_, lean_object* v_config_4242_, lean_object* v_a_4243_, lean_object* v_a_4244_, lean_object* v_a_4245_, lean_object* v_a_4246_, lean_object* v_a_4247_, lean_object* v_a_4248_, lean_object* v_a_4249_, lean_object* v_a_4250_, lean_object* v_a_4251_, lean_object* v_a_4252_, lean_object* v_a_4253_, lean_object* v_a_4254_){
_start:
{
uint8_t v_cacheId_boxed_4255_; lean_object* v_res_4256_; 
v_cacheId_boxed_4255_ = lean_unbox(v_cacheId_4240_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps(v_cacheId_boxed_4255_, v_methods_4241_, v_config_4242_, v_a_4243_, v_a_4244_, v_a_4245_, v_a_4246_, v_a_4247_, v_a_4248_, v_a_4249_, v_a_4250_, v_a_4251_, v_a_4252_, v_a_4253_);
v_res_4256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4256_, 0, _res.v0);
}
lean_dec(v_a_4253_);
lean_dec_ref(v_a_4252_);
lean_dec(v_a_4251_);
lean_dec_ref(v_a_4250_);
lean_dec(v_a_4249_);
lean_dec_ref(v_a_4248_);
lean_dec(v_a_4247_);
lean_dec_ref(v_a_4246_);
lean_dec(v_a_4245_);
lean_dec(v_a_4244_);
lean_dec_ref(v_a_4243_);
return v_res_4256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2(lean_object* v___x_4257_, lean_object* v_hypotheses_4258_, uint8_t v_cacheId_4259_, lean_object* v_methods_4260_, lean_object* v_config_4261_, lean_object* v___x_4262_, lean_object* v___x_4263_, lean_object* v___x_4264_, lean_object* v_toMonadRef_4265_, lean_object* v___f_4266_, lean_object* v_next_4267_, lean_object* v_acc_4268_, lean_object* v_h_4269_, lean_object* v_G_4270_, lean_object* v___y_4271_, lean_object* v___y_4272_, lean_object* v___y_4273_, lean_object* v___y_4274_, lean_object* v___y_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_, lean_object* v___y_4281_){
_start:
{
lean_object* v___y_4284_; uint8_t v___x_4294_; 
v___x_4294_ = lean_nat_dec_lt(v_next_4267_, v___x_4257_);
if (v___x_4294_ == 0)
{
uint8_t v_tag_4295_; 
lean_dec_ref(v_G_4270_);
lean_dec(v___f_4266_);
lean_dec_ref(v_toMonadRef_4265_);
lean_dec_ref(v___x_4264_);
lean_dec_ref(v___x_4263_);
lean_dec(v___x_4262_);
lean_dec_ref(v_config_4261_);
lean_dec_ref(v_methods_4260_);
v_tag_4295_ = 0;
struct lean_results_1 _res = {v_acc_4268_, v_tag_4295_};
return _res;
}
else
{
lean_object* v_snd_4296_; lean_object* v___x_4298_; uint8_t v_isShared_4299_; uint8_t v_isSharedCheck_4342_; 
v_snd_4296_ = lean_ctor_get(v_acc_4268_, 1);
v_isSharedCheck_4342_ = !lean_is_exclusive(v_acc_4268_);
if (v_isSharedCheck_4342_ == 0)
{
lean_object* v_unused_4343_; 
v_unused_4343_ = lean_ctor_get(v_acc_4268_, 0);
lean_dec(v_unused_4343_);
v___x_4298_ = v_acc_4268_;
v_isShared_4299_ = v_isSharedCheck_4342_;
goto v_resetjp_4297_;
}
else
{
lean_inc(v_snd_4296_);
lean_dec(v_acc_4268_);
v___x_4298_ = lean_box(0);
v_isShared_4299_ = v_isSharedCheck_4342_;
goto v_resetjp_4297_;
}
v_resetjp_4297_:
{
lean_object* v___x_4300_; lean_object* v___y_4301_; uint8_t v___y_4302_; 
v___x_4300_ = lean_array_fget_borrowed(v_hypotheses_4258_, v_next_4267_);
lean_inc(v___x_4300_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v_cacheId_4259_, v_methods_4260_, v_config_4261_, v___x_4300_, v___y_4272_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_);
v___y_4301_ = _res.v0;
v___y_4302_ = _res.v1;
}
if (v___y_4302_ == 0)
{
lean_object* v_type_4303_; lean_object* v_value_4304_; uint8_t v___x_4305_; 
v_type_4303_ = lean_ctor_get(v___y_4301_, 1);
v_value_4304_ = lean_ctor_get(v___y_4301_, 2);
v___x_4305_ = l_Lean_Expr_isFalse(v_type_4303_);
if (v___x_4305_ == 0)
{
lean_object* v_type_4306_; lean_object* v___f_4307_; uint8_t v___x_4308_; 
lean_del_object(v___x_4298_);
v_type_4306_ = lean_ctor_get(v___x_4300_, 1);
lean_inc(v___x_4262_);
lean_inc(v___y_4301_);
lean_inc(v_snd_4296_);
v___f_4307_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0___boxed), 16, 3);
lean_closure_set(v___f_4307_, 0, v_snd_4296_);
lean_closure_set(v___f_4307_, 1, v___y_4301_);
lean_closure_set(v___f_4307_, 2, v___x_4262_);
v___x_4308_ = lean_expr_eqv(v_type_4306_, v_type_4303_);
if (v___x_4308_ == 0)
{
lean_object* v_toCold_4309_; lean_object* v_options_4310_; lean_object* v_inheritedTraceOptions_4311_; uint8_t v_hasTrace_4312_; 
lean_inc_ref(v_type_4303_);
lean_dec(v___y_4301_);
lean_dec(v_snd_4296_);
lean_dec(v___x_4262_);
v_toCold_4309_ = lean_ctor_get(v___y_4280_, 0);
v_options_4310_ = lean_ctor_get(v_toCold_4309_, 2);
v_inheritedTraceOptions_4311_ = lean_ctor_get(v_toCold_4309_, 11);
v_hasTrace_4312_ = lean_ctor_get_uint8(v_options_4310_, sizeof(void*)*1);
if (v_hasTrace_4312_ == 0)
{
lean_dec_ref(v_type_4303_);
lean_dec(v___f_4266_);
lean_dec_ref(v_toMonadRef_4265_);
lean_dec_ref(v___x_4264_);
lean_dec_ref(v___x_4263_);
goto v___jp_4313_;
}
else
{
lean_object* v___x_4316_; lean_object* v___x_4317_; uint8_t v___x_4318_; 
v___x_4316_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_4317_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_4318_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4311_, v_options_4310_, v___x_4317_);
if (v___x_4318_ == 0)
{
lean_dec_ref(v_type_4303_);
lean_dec(v___f_4266_);
lean_dec_ref(v_toMonadRef_4265_);
lean_dec_ref(v___x_4264_);
lean_dec_ref(v___x_4263_);
goto v___jp_4313_;
}
else
{
lean_object* v___x_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; lean_object* v___x_19010__overap_4324_; lean_object* v___x_4325_; 
lean_inc_ref(v_type_4306_);
v___x_4319_ = l_Lean_MessageData_ofExpr(v_type_4306_);
v___x_4320_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
v___x_4321_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4321_, 0, v___x_4319_);
lean_ctor_set(v___x_4321_, 1, v___x_4320_);
v___x_4322_ = l_Lean_MessageData_ofExpr(v_type_4303_);
v___x_4323_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4323_, 0, v___x_4321_);
lean_ctor_set(v___x_4323_, 1, v___x_4322_);
v___x_19010__overap_4324_ = l_Lean_addTrace___redArg(v___x_4263_, v___x_4264_, v_toMonadRef_4265_, v___f_4266_, v___x_4316_, v___x_4323_);
lean_inc(v___y_4281_);
lean_inc_ref(v___y_4280_);
lean_inc(v___y_4279_);
lean_inc_ref(v___y_4278_);
lean_inc(v___y_4277_);
lean_inc_ref(v___y_4276_);
lean_inc(v___y_4275_);
lean_inc_ref(v___y_4274_);
lean_inc(v___y_4273_);
lean_inc(v___y_4272_);
lean_inc_ref(v___y_4271_);
v___x_4325_ = lean_apply_12(v___x_19010__overap_4324_, v___y_4271_, v___y_4272_, v___y_4273_, v___y_4274_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_, lean_box(0));
if (lean_obj_tag(v___x_4325_) == 0)
{
lean_object* v_a_4326_; lean_object* v___x_4327_; 
v_a_4326_ = lean_ctor_get(v___x_4325_, 0);
lean_inc(v_a_4326_);
lean_dec_ref_known(v___x_4325_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(v___x_4294_, v___f_4307_, v_a_4326_, v___y_4271_, v___y_4272_, v___y_4273_, v___y_4274_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_);
v___x_4327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4327_, 0, _res.v0);
}
v___y_4284_ = v___x_4327_;
goto v___jp_4283_;
}
else
{
lean_object* v_a_4328_; uint8_t v_tag_4329_; 
lean_dec_ref(v___f_4307_);
lean_dec_ref(v_G_4270_);
v_a_4328_ = lean_ctor_get(v___x_4325_, 0);
lean_inc(v_a_4328_);
lean_dec_ref_known(v___x_4325_, 1);
v_tag_4329_ = 1;
struct lean_results_1 _res = {v_a_4328_, v_tag_4329_};
return _res;
}
}
}
v___jp_4313_:
{
lean_object* v___x_4314_; lean_object* v___x_4315_; 
v___x_4314_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(v___x_4294_, v___f_4307_, v___x_4314_, v___y_4271_, v___y_4272_, v___y_4273_, v___y_4274_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_);
v___x_4315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4315_, 0, _res.v0);
}
v___y_4284_ = v___x_4315_;
goto v___jp_4283_;
}
}
else
{
lean_object* v___x_4330_; lean_object* v___x_4331_; 
lean_dec_ref(v___f_4307_);
lean_dec(v___f_4266_);
lean_dec_ref(v_toMonadRef_4265_);
lean_dec_ref(v___x_4264_);
lean_dec_ref(v___x_4263_);
v___x_4330_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0(v_snd_4296_, v___y_4301_, v___x_4262_, v___x_4330_, v___y_4271_, v___y_4272_, v___y_4273_, v___y_4274_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_);
v___x_4331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4331_, 0, _res.v0);
}
v___y_4284_ = v___x_4331_;
goto v___jp_4283_;
}
}
else
{
lean_object* v___y_4332_; uint8_t v___y_4333_; 
lean_inc_ref(v_value_4304_);
lean_dec(v___y_4301_);
lean_dec_ref(v_G_4270_);
lean_dec(v___f_4266_);
lean_dec_ref(v_toMonadRef_4265_);
lean_dec_ref(v___x_4264_);
lean_dec_ref(v___x_4263_);
lean_dec(v___x_4262_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_4304_, v___y_4272_, v___y_4273_, v___y_4274_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_);
v___y_4332_ = _res.v0;
v___y_4333_ = _res.v1;
}
if (v___y_4333_ == 0)
{
lean_object* v___x_4334_; lean_object* v___x_4335_; lean_object* v___x_4337_; 
lean_dec(v___y_4332_);
v___x_4334_ = lean_box(v___x_4294_);
v___x_4335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4335_, 0, v___x_4334_);
if (v_isShared_4299_ == 0)
{
lean_ctor_set(v___x_4298_, 0, v___x_4335_);
v___x_4337_ = v___x_4298_;
goto v_reusejp_4336_;
}
else
{
lean_object* v_reuseFailAlloc_4339_; 
v_reuseFailAlloc_4339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4339_, 0, v___x_4335_);
lean_ctor_set(v_reuseFailAlloc_4339_, 1, v_snd_4296_);
v___x_4337_ = v_reuseFailAlloc_4339_;
goto v_reusejp_4336_;
}
v_reusejp_4336_:
{
uint8_t v_tag_4338_; 
v_tag_4338_ = 0;
struct lean_results_1 _res = {v___x_4337_, v_tag_4338_};
return _res;
}
}
else
{
uint8_t v_tag_4340_; 
lean_del_object(v___x_4298_);
lean_dec(v_snd_4296_);
v_tag_4340_ = 1;
struct lean_results_1 _res = {v___y_4332_, v_tag_4340_};
return _res;
}
}
}
else
{
uint8_t v_tag_4341_; 
lean_del_object(v___x_4298_);
lean_dec(v_snd_4296_);
lean_dec_ref(v_G_4270_);
lean_dec(v___f_4266_);
lean_dec_ref(v_toMonadRef_4265_);
lean_dec_ref(v___x_4264_);
lean_dec_ref(v___x_4263_);
lean_dec(v___x_4262_);
v_tag_4341_ = 1;
struct lean_results_1 _res = {v___y_4301_, v_tag_4341_};
return _res;
}
}
}
v___jp_4283_:
{
if (lean_ptr_tag(v___y_4284_) == 0)
{
lean_object* v_a_4285_; 
v_a_4285_ = lean_ctor_get(v___y_4284_, 0);
lean_inc(v_a_4285_);
lean_dec_ref_known(v___y_4284_, 1);
if (lean_obj_tag(v_a_4285_) == 0)
{
lean_object* v_a_4286_; uint8_t v_tag_4287_; 
lean_dec_ref(v_G_4270_);
v_a_4286_ = lean_ctor_get(v_a_4285_, 0);
lean_inc(v_a_4286_);
lean_dec_ref_known(v_a_4285_, 1);
v_tag_4287_ = 0;
struct lean_results_1 _res = {v_a_4286_, v_tag_4287_};
return _res;
}
else
{
lean_object* v_a_4288_; lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v___x_4291_; 
v_a_4288_ = lean_ctor_get(v_a_4285_, 0);
lean_inc(v_a_4288_);
lean_dec_ref_known(v_a_4285_, 1);
v___x_4289_ = lean_unsigned_to_nat(1u);
v___x_4290_ = lean_nat_add(v_next_4267_, v___x_4289_);
lean_inc(v___y_4281_);
lean_inc_ref(v___y_4280_);
lean_inc(v___y_4279_);
lean_inc_ref(v___y_4278_);
lean_inc(v___y_4277_);
lean_inc_ref(v___y_4276_);
lean_inc(v___y_4275_);
lean_inc_ref(v___y_4274_);
lean_inc(v___y_4273_);
lean_inc(v___y_4272_);
lean_inc_ref(v___y_4271_);
v___x_4291_ = lean_apply_16(v_G_4270_, v___x_4290_, v_a_4288_, lean_box(0), lean_box(0), v___y_4271_, v___y_4272_, v___y_4273_, v___y_4274_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4291_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4291_);
lean_dec_ref(v___x_4291_);
return _res;
}
}
else
{
lean_object* v_a_4292_; uint8_t v_tag_4293_; 
lean_dec_ref(v_G_4270_);
v_a_4292_ = lean_ctor_get(v___y_4284_, 0);
lean_inc(v_a_4292_);
lean_dec_ref_known(v___y_4284_, 1);
v_tag_4293_ = 1;
struct lean_results_1 _res = {v_a_4292_, v_tag_4293_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2___boxed(lean_object** _args){
lean_object* v___x_4344_ = _args[0];
lean_object* v_hypotheses_4345_ = _args[1];
lean_object* v_cacheId_4346_ = _args[2];
lean_object* v_methods_4347_ = _args[3];
lean_object* v_config_4348_ = _args[4];
lean_object* v___x_4349_ = _args[5];
lean_object* v___x_4350_ = _args[6];
lean_object* v___x_4351_ = _args[7];
lean_object* v_toMonadRef_4352_ = _args[8];
lean_object* v___f_4353_ = _args[9];
lean_object* v_next_4354_ = _args[10];
lean_object* v_acc_4355_ = _args[11];
lean_object* v_h_4356_ = _args[12];
lean_object* v_G_4357_ = _args[13];
lean_object* v___y_4358_ = _args[14];
lean_object* v___y_4359_ = _args[15];
lean_object* v___y_4360_ = _args[16];
lean_object* v___y_4361_ = _args[17];
lean_object* v___y_4362_ = _args[18];
lean_object* v___y_4363_ = _args[19];
lean_object* v___y_4364_ = _args[20];
lean_object* v___y_4365_ = _args[21];
lean_object* v___y_4366_ = _args[22];
lean_object* v___y_4367_ = _args[23];
lean_object* v___y_4368_ = _args[24];
lean_object* v___y_4369_ = _args[25];
_start:
{
uint8_t v_cacheId_boxed_4370_; lean_object* v_res_4371_; 
v_cacheId_boxed_4370_ = lean_unbox(v_cacheId_4346_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2(v___x_4344_, v_hypotheses_4345_, v_cacheId_boxed_4370_, v_methods_4347_, v_config_4348_, v___x_4349_, v___x_4350_, v___x_4351_, v_toMonadRef_4352_, v___f_4353_, v_next_4354_, v_acc_4355_, v_h_4356_, v_G_4357_, v___y_4358_, v___y_4359_, v___y_4360_, v___y_4361_, v___y_4362_, v___y_4363_, v___y_4364_, v___y_4365_, v___y_4366_, v___y_4367_, v___y_4368_);
v_res_4371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4371_, 0, _res.v0);
}
lean_dec(v___y_4368_);
lean_dec_ref(v___y_4367_);
lean_dec(v___y_4366_);
lean_dec_ref(v___y_4365_);
lean_dec(v___y_4364_);
lean_dec_ref(v___y_4363_);
lean_dec(v___y_4362_);
lean_dec_ref(v___y_4361_);
lean_dec(v___y_4360_);
lean_dec(v___y_4359_);
lean_dec_ref(v___y_4358_);
lean_dec(v_next_4354_);
lean_dec_ref(v_hypotheses_4345_);
lean_dec(v___x_4344_);
return v_res_4371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps(uint8_t v_cacheId_4372_, lean_object* v_methods_4373_, lean_object* v_config_4374_, lean_object* v_a_4375_, lean_object* v_a_4376_, lean_object* v_a_4377_, lean_object* v_a_4378_, lean_object* v_a_4379_, lean_object* v_a_4380_, lean_object* v_a_4381_, lean_object* v_a_4382_, lean_object* v_a_4383_, lean_object* v_a_4384_, lean_object* v_a_4385_){
_start:
{
lean_object* v___x_4387_; lean_object* v_toApplicative_4388_; lean_object* v_toFunctor_4389_; lean_object* v_toSeq_4390_; lean_object* v_toSeqLeft_4391_; lean_object* v_toSeqRight_4392_; lean_object* v___f_4393_; lean_object* v___f_4394_; lean_object* v___f_4395_; lean_object* v___f_4396_; lean_object* v___x_4397_; lean_object* v___f_4398_; lean_object* v___f_4399_; lean_object* v___f_4400_; lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; lean_object* v_toApplicative_4404_; lean_object* v___x_4406_; uint8_t v_isShared_4407_; uint8_t v_isSharedCheck_4478_; 
v___x_4387_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_4388_ = lean_ctor_get(v___x_4387_, 0);
v_toFunctor_4389_ = lean_ctor_get(v_toApplicative_4388_, 0);
v_toSeq_4390_ = lean_ctor_get(v_toApplicative_4388_, 2);
v_toSeqLeft_4391_ = lean_ctor_get(v_toApplicative_4388_, 3);
v_toSeqRight_4392_ = lean_ctor_get(v_toApplicative_4388_, 4);
v___f_4393_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_4394_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_4389_, 2);
v___f_4395_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4395_, 0, v_toFunctor_4389_);
v___f_4396_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4396_, 0, v_toFunctor_4389_);
v___x_4397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4397_, 0, v___f_4395_);
lean_ctor_set(v___x_4397_, 1, v___f_4396_);
lean_inc(v_toSeqRight_4392_);
v___f_4398_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4398_, 0, v_toSeqRight_4392_);
lean_inc(v_toSeqLeft_4391_);
v___f_4399_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4399_, 0, v_toSeqLeft_4391_);
lean_inc(v_toSeq_4390_);
v___f_4400_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4400_, 0, v_toSeq_4390_);
v___x_4401_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4401_, 0, v___x_4397_);
lean_ctor_set(v___x_4401_, 1, v___f_4393_);
lean_ctor_set(v___x_4401_, 2, v___f_4400_);
lean_ctor_set(v___x_4401_, 3, v___f_4399_);
lean_ctor_set(v___x_4401_, 4, v___f_4398_);
v___x_4402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4402_, 0, v___x_4401_);
lean_ctor_set(v___x_4402_, 1, v___f_4394_);
v___x_4403_ = l_StateRefT_x27_instMonad___redArg(v___x_4402_);
v_toApplicative_4404_ = lean_ctor_get(v___x_4403_, 0);
v_isSharedCheck_4478_ = !lean_is_exclusive(v___x_4403_);
if (v_isSharedCheck_4478_ == 0)
{
lean_object* v_unused_4479_; 
v_unused_4479_ = lean_ctor_get(v___x_4403_, 1);
lean_dec(v_unused_4479_);
v___x_4406_ = v___x_4403_;
v_isShared_4407_ = v_isSharedCheck_4478_;
goto v_resetjp_4405_;
}
else
{
lean_inc(v_toApplicative_4404_);
lean_dec(v___x_4403_);
v___x_4406_ = lean_box(0);
v_isShared_4407_ = v_isSharedCheck_4478_;
goto v_resetjp_4405_;
}
v_resetjp_4405_:
{
lean_object* v_toFunctor_4408_; lean_object* v_toSeq_4409_; lean_object* v_toSeqLeft_4410_; lean_object* v_toSeqRight_4411_; lean_object* v___x_4413_; uint8_t v_isShared_4414_; uint8_t v_isSharedCheck_4476_; 
v_toFunctor_4408_ = lean_ctor_get(v_toApplicative_4404_, 0);
v_toSeq_4409_ = lean_ctor_get(v_toApplicative_4404_, 2);
v_toSeqLeft_4410_ = lean_ctor_get(v_toApplicative_4404_, 3);
v_toSeqRight_4411_ = lean_ctor_get(v_toApplicative_4404_, 4);
v_isSharedCheck_4476_ = !lean_is_exclusive(v_toApplicative_4404_);
if (v_isSharedCheck_4476_ == 0)
{
lean_object* v_unused_4477_; 
v_unused_4477_ = lean_ctor_get(v_toApplicative_4404_, 1);
lean_dec(v_unused_4477_);
v___x_4413_ = v_toApplicative_4404_;
v_isShared_4414_ = v_isSharedCheck_4476_;
goto v_resetjp_4412_;
}
else
{
lean_inc(v_toSeqRight_4411_);
lean_inc(v_toSeqLeft_4410_);
lean_inc(v_toSeq_4409_);
lean_inc(v_toFunctor_4408_);
lean_dec(v_toApplicative_4404_);
v___x_4413_ = lean_box(0);
v_isShared_4414_ = v_isSharedCheck_4476_;
goto v_resetjp_4412_;
}
v_resetjp_4412_:
{
lean_object* v___f_4415_; lean_object* v___f_4416_; lean_object* v___f_4417_; lean_object* v___f_4418_; lean_object* v___x_4419_; lean_object* v___f_4420_; lean_object* v___f_4421_; lean_object* v___f_4422_; lean_object* v___x_4424_; 
v___f_4415_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_4416_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_4408_);
v___f_4417_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4417_, 0, v_toFunctor_4408_);
v___f_4418_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4418_, 0, v_toFunctor_4408_);
v___x_4419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4419_, 0, v___f_4417_);
lean_ctor_set(v___x_4419_, 1, v___f_4418_);
v___f_4420_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4420_, 0, v_toSeqRight_4411_);
v___f_4421_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4421_, 0, v_toSeqLeft_4410_);
v___f_4422_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4422_, 0, v_toSeq_4409_);
if (v_isShared_4414_ == 0)
{
lean_ctor_set(v___x_4413_, 4, v___f_4420_);
lean_ctor_set(v___x_4413_, 3, v___f_4421_);
lean_ctor_set(v___x_4413_, 2, v___f_4422_);
lean_ctor_set(v___x_4413_, 1, v___f_4415_);
lean_ctor_set(v___x_4413_, 0, v___x_4419_);
v___x_4424_ = v___x_4413_;
goto v_reusejp_4423_;
}
else
{
lean_object* v_reuseFailAlloc_4475_; 
v_reuseFailAlloc_4475_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4475_, 0, v___x_4419_);
lean_ctor_set(v_reuseFailAlloc_4475_, 1, v___f_4415_);
lean_ctor_set(v_reuseFailAlloc_4475_, 2, v___f_4422_);
lean_ctor_set(v_reuseFailAlloc_4475_, 3, v___f_4421_);
lean_ctor_set(v_reuseFailAlloc_4475_, 4, v___f_4420_);
v___x_4424_ = v_reuseFailAlloc_4475_;
goto v_reusejp_4423_;
}
v_reusejp_4423_:
{
lean_object* v___x_4426_; 
if (v_isShared_4407_ == 0)
{
lean_ctor_set(v___x_4406_, 1, v___f_4416_);
lean_ctor_set(v___x_4406_, 0, v___x_4424_);
v___x_4426_ = v___x_4406_;
goto v_reusejp_4425_;
}
else
{
lean_object* v_reuseFailAlloc_4474_; 
v_reuseFailAlloc_4474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4474_, 0, v___x_4424_);
lean_ctor_set(v_reuseFailAlloc_4474_, 1, v___f_4416_);
v___x_4426_ = v_reuseFailAlloc_4474_;
goto v_reusejp_4425_;
}
v_reusejp_4425_:
{
lean_object* v___x_4427_; lean_object* v___x_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v_toMonadRef_4435_; lean_object* v___f_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v_hypotheses_4439_; lean_object* v___x_4440_; lean_object* v_newHyps_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___f_4445_; lean_object* v___x_4446_; lean_object* v___x_18908__overap_4447_; lean_object* v___x_4448_; 
v___x_4427_ = l_StateRefT_x27_instMonad___redArg(v___x_4426_);
v___x_4428_ = l_ReaderT_instMonad___redArg(v___x_4427_);
v___x_4429_ = l_StateRefT_x27_instMonad___redArg(v___x_4428_);
v___x_4430_ = l_ReaderT_instMonad___redArg(v___x_4429_);
v___x_4431_ = l_ReaderT_instMonad___redArg(v___x_4430_);
v___x_4432_ = l_StateRefT_x27_instMonad___redArg(v___x_4431_);
v___x_4433_ = l_ReaderT_instMonad___redArg(v___x_4432_);
v___x_4434_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21);
v_toMonadRef_4435_ = lean_ctor_get(v___x_4434_, 0);
v___f_4436_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35);
v___x_4437_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10);
v___x_4438_ = lean_st_ref_get(v_a_4376_);
v_hypotheses_4439_ = lean_ctor_get(v___x_4438_, 3);
lean_inc_ref(v_hypotheses_4439_);
lean_dec(v___x_4438_);
v___x_4440_ = lean_array_get_size(v_hypotheses_4439_);
v_newHyps_4441_ = lean_mk_empty_array_with_capacity(v___x_4440_);
v___x_4442_ = lean_unsigned_to_nat(0u);
v___x_4443_ = lean_box(0);
v___x_4444_ = lean_box(v_cacheId_4372_);
lean_inc_ref(v_toMonadRef_4435_);
v___f_4445_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2___boxed), 26, 10);
lean_closure_set(v___f_4445_, 0, v___x_4440_);
lean_closure_set(v___f_4445_, 1, v_hypotheses_4439_);
lean_closure_set(v___f_4445_, 2, v___x_4444_);
lean_closure_set(v___f_4445_, 3, v_methods_4373_);
lean_closure_set(v___f_4445_, 4, v_config_4374_);
lean_closure_set(v___f_4445_, 5, v___x_4443_);
lean_closure_set(v___f_4445_, 6, v___x_4433_);
lean_closure_set(v___f_4445_, 7, v___x_4437_);
lean_closure_set(v___f_4445_, 8, v_toMonadRef_4435_);
lean_closure_set(v___f_4445_, 9, v___f_4436_);
v___x_4446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4446_, 0, v___x_4443_);
lean_ctor_set(v___x_4446_, 1, v_newHyps_4441_);
v___x_18908__overap_4447_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_4445_, v___x_4442_, v___x_4446_, lean_box(0));
lean_inc(v_a_4385_);
lean_inc_ref(v_a_4384_);
lean_inc(v_a_4383_);
lean_inc_ref(v_a_4382_);
lean_inc(v_a_4381_);
lean_inc_ref(v_a_4380_);
lean_inc(v_a_4379_);
lean_inc_ref(v_a_4378_);
lean_inc(v_a_4377_);
lean_inc(v_a_4376_);
lean_inc_ref(v_a_4375_);
v___x_4448_ = lean_apply_12(v___x_18908__overap_4447_, v_a_4375_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_, v_a_4380_, v_a_4381_, v_a_4382_, v_a_4383_, v_a_4384_, v_a_4385_, lean_box(0));
if (lean_obj_tag(v___x_4448_) == 0)
{
lean_object* v_a_4449_; lean_object* v_fst_4450_; 
v_a_4449_ = lean_ctor_get(v___x_4448_, 0);
lean_inc(v_a_4449_);
lean_dec_ref_known(v___x_4448_, 1);
v_fst_4450_ = lean_ctor_get(v_a_4449_, 0);
if (!lean_is_scalar(v_fst_4450_))
{
lean_object* v_val_4470_; uint8_t v_tag_4471_; 
lean_inc_ref(v_fst_4450_);
lean_dec(v_a_4449_);
v_val_4470_ = lean_ctor_get(v_fst_4450_, 0);
lean_inc(v_val_4470_);
lean_dec_ref_known(v_fst_4450_, 1);
v_tag_4471_ = 0;
struct lean_results_1 _res = {v_val_4470_, v_tag_4471_};
return _res;
}
else
{
lean_object* v_snd_4451_; lean_object* v___x_4452_; lean_object* v_caches_4453_; lean_object* v_typeAnalysis_4454_; lean_object* v_target_4455_; uint8_t v_didChange_4456_; lean_object* v_eprBvProblem_4457_; lean_object* v___x_4459_; uint8_t v_isShared_4460_; uint8_t v_isSharedCheck_4468_; 
v_snd_4451_ = lean_ctor_get(v_a_4449_, 1);
lean_inc(v_snd_4451_);
lean_dec(v_a_4449_);
v___x_4452_ = lean_st_ref_take(v_a_4376_);
v_caches_4453_ = lean_ctor_get(v___x_4452_, 0);
v_typeAnalysis_4454_ = lean_ctor_get(v___x_4452_, 1);
v_target_4455_ = lean_ctor_get(v___x_4452_, 2);
v_didChange_4456_ = lean_ctor_get_uint8(v___x_4452_, sizeof(void*)*5);
v_eprBvProblem_4457_ = lean_ctor_get(v___x_4452_, 4);
v_isSharedCheck_4468_ = !lean_is_exclusive(v___x_4452_);
if (v_isSharedCheck_4468_ == 0)
{
lean_object* v_unused_4469_; 
v_unused_4469_ = lean_ctor_get(v___x_4452_, 3);
lean_dec(v_unused_4469_);
v___x_4459_ = v___x_4452_;
v_isShared_4460_ = v_isSharedCheck_4468_;
goto v_resetjp_4458_;
}
else
{
lean_inc(v_eprBvProblem_4457_);
lean_inc(v_target_4455_);
lean_inc(v_typeAnalysis_4454_);
lean_inc(v_caches_4453_);
lean_dec(v___x_4452_);
v___x_4459_ = lean_box(0);
v_isShared_4460_ = v_isSharedCheck_4468_;
goto v_resetjp_4458_;
}
v_resetjp_4458_:
{
lean_object* v___x_4462_; 
if (v_isShared_4460_ == 0)
{
lean_ctor_set(v___x_4459_, 3, v_snd_4451_);
v___x_4462_ = v___x_4459_;
goto v_reusejp_4461_;
}
else
{
lean_object* v_reuseFailAlloc_4467_; 
v_reuseFailAlloc_4467_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4467_, 0, v_caches_4453_);
lean_ctor_set(v_reuseFailAlloc_4467_, 1, v_typeAnalysis_4454_);
lean_ctor_set(v_reuseFailAlloc_4467_, 2, v_target_4455_);
lean_ctor_set(v_reuseFailAlloc_4467_, 3, v_snd_4451_);
lean_ctor_set(v_reuseFailAlloc_4467_, 4, v_eprBvProblem_4457_);
lean_ctor_set_uint8(v_reuseFailAlloc_4467_, sizeof(void*)*5, v_didChange_4456_);
v___x_4462_ = v_reuseFailAlloc_4467_;
goto v_reusejp_4461_;
}
v_reusejp_4461_:
{
lean_object* v___x_4463_; uint8_t v___x_4464_; uint8_t v_tag_4465_; lean_object* v___x_4466_; 
v___x_4463_ = lean_st_ref_put(v_a_4376_, v___x_4462_);
v___x_4464_ = 0;
v_tag_4465_ = 0;
v___x_4466_ = lean_box(v___x_4464_);
struct lean_results_1 _res = {v___x_4466_, v_tag_4465_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4472_; uint8_t v_tag_4473_; 
v_a_4472_ = lean_ctor_get(v___x_4448_, 0);
lean_inc(v_a_4472_);
lean_dec_ref_known(v___x_4448_, 1);
v_tag_4473_ = 1;
struct lean_results_1 _res = {v_a_4472_, v_tag_4473_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___boxed(lean_object* v_cacheId_4480_, lean_object* v_methods_4481_, lean_object* v_config_4482_, lean_object* v_a_4483_, lean_object* v_a_4484_, lean_object* v_a_4485_, lean_object* v_a_4486_, lean_object* v_a_4487_, lean_object* v_a_4488_, lean_object* v_a_4489_, lean_object* v_a_4490_, lean_object* v_a_4491_, lean_object* v_a_4492_, lean_object* v_a_4493_, lean_object* v_a_4494_){
_start:
{
uint8_t v_cacheId_boxed_4495_; lean_object* v_res_4496_; 
v_cacheId_boxed_4495_ = lean_unbox(v_cacheId_4480_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps(v_cacheId_boxed_4495_, v_methods_4481_, v_config_4482_, v_a_4483_, v_a_4484_, v_a_4485_, v_a_4486_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_, v_a_4491_, v_a_4492_, v_a_4493_);
v_res_4496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4496_, 0, _res.v0);
}
lean_dec(v_a_4493_);
lean_dec_ref(v_a_4492_);
lean_dec(v_a_4491_);
lean_dec_ref(v_a_4490_);
lean_dec(v_a_4489_);
lean_dec_ref(v_a_4488_);
lean_dec(v_a_4487_);
lean_dec_ref(v_a_4486_);
lean_dec(v_a_4485_);
lean_dec(v_a_4484_);
lean_dec_ref(v_a_4483_);
return v_res_4496_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(lean_object* v_msgData_4497_, lean_object* v___y_4498_, lean_object* v___y_4499_, lean_object* v___y_4500_, lean_object* v___y_4501_){
_start:
{
lean_object* v___x_4503_; lean_object* v_env_4504_; uint8_t v___x_4505_; lean_object* v_env_4506_; lean_object* v___x_4507_; lean_object* v_toCold_4508_; lean_object* v_mctx_4509_; lean_object* v_lctx_4510_; lean_object* v_options_4511_; lean_object* v___x_4512_; lean_object* v___x_4513_; uint8_t v_tag_4514_; 
v___x_4503_ = lean_st_ref_get(v___y_4501_);
v_env_4504_ = lean_ctor_get(v___x_4503_, 0);
lean_inc_ref(v_env_4504_);
lean_dec(v___x_4503_);
v___x_4505_ = 0;
v_env_4506_ = l_Lean_Environment_setRecordingDeps(v_env_4504_, v___x_4505_);
v___x_4507_ = lean_st_ref_get(v___y_4499_);
v_toCold_4508_ = lean_ctor_get(v___y_4500_, 0);
v_mctx_4509_ = lean_ctor_get(v___x_4507_, 0);
lean_inc_ref(v_mctx_4509_);
lean_dec(v___x_4507_);
v_lctx_4510_ = lean_ctor_get(v___y_4498_, 2);
v_options_4511_ = lean_ctor_get(v_toCold_4508_, 2);
lean_inc_ref(v_options_4511_);
lean_inc_ref(v_lctx_4510_);
v___x_4512_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4512_, 0, v_env_4506_);
lean_ctor_set(v___x_4512_, 1, v_mctx_4509_);
lean_ctor_set(v___x_4512_, 2, v_lctx_4510_);
lean_ctor_set(v___x_4512_, 3, v_options_4511_);
v___x_4513_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4513_, 0, v___x_4512_);
lean_ctor_set(v___x_4513_, 1, v_msgData_4497_);
v_tag_4514_ = 0;
struct lean_results_1 _res = {v___x_4513_, v_tag_4514_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0___boxed(lean_object* v_msgData_4515_, lean_object* v___y_4516_, lean_object* v___y_4517_, lean_object* v___y_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_){
_start:
{
lean_object* v_res_4521_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(v_msgData_4515_, v___y_4516_, v___y_4517_, v___y_4518_, v___y_4519_);
v_res_4521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4521_, 0, _res.v0);
}
lean_dec(v___y_4519_);
lean_dec_ref(v___y_4518_);
lean_dec(v___y_4517_);
lean_dec_ref(v___y_4516_);
return v_res_4521_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg(lean_object* v_cls_4525_, lean_object* v_msg_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_){
_start:
{
lean_object* v_ref_4532_; lean_object* v___y_4533_; uint8_t v___y_4534_; lean_object* v___x_4535_; lean_object* v_traceState_4536_; lean_object* v_env_4537_; lean_object* v_nextMacroScope_4538_; lean_object* v_ngen_4539_; lean_object* v_auxDeclNGen_4540_; lean_object* v_cache_4541_; lean_object* v_recordedDeps_4542_; lean_object* v_messages_4543_; lean_object* v_infoState_4544_; lean_object* v_snapshotTasks_4545_; lean_object* v___x_4547_; uint8_t v_isShared_4548_; uint8_t v_isSharedCheck_4573_; 
v_ref_4532_ = lean_ctor_get(v___y_4529_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(v_msg_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
v___y_4533_ = _res.v0;
v___y_4534_ = _res.v1;
}
v___x_4535_ = lean_st_ref_take(v___y_4530_);
v_traceState_4536_ = lean_ctor_get(v___x_4535_, 4);
v_env_4537_ = lean_ctor_get(v___x_4535_, 0);
v_nextMacroScope_4538_ = lean_ctor_get(v___x_4535_, 1);
v_ngen_4539_ = lean_ctor_get(v___x_4535_, 2);
v_auxDeclNGen_4540_ = lean_ctor_get(v___x_4535_, 3);
v_cache_4541_ = lean_ctor_get(v___x_4535_, 5);
v_recordedDeps_4542_ = lean_ctor_get(v___x_4535_, 6);
v_messages_4543_ = lean_ctor_get(v___x_4535_, 7);
v_infoState_4544_ = lean_ctor_get(v___x_4535_, 8);
v_snapshotTasks_4545_ = lean_ctor_get(v___x_4535_, 9);
v_isSharedCheck_4573_ = !lean_is_exclusive(v___x_4535_);
if (v_isSharedCheck_4573_ == 0)
{
v___x_4547_ = v___x_4535_;
v_isShared_4548_ = v_isSharedCheck_4573_;
goto v_resetjp_4546_;
}
else
{
lean_inc(v_snapshotTasks_4545_);
lean_inc(v_infoState_4544_);
lean_inc(v_messages_4543_);
lean_inc(v_recordedDeps_4542_);
lean_inc(v_cache_4541_);
lean_inc(v_traceState_4536_);
lean_inc(v_auxDeclNGen_4540_);
lean_inc(v_ngen_4539_);
lean_inc(v_nextMacroScope_4538_);
lean_inc(v_env_4537_);
lean_dec(v___x_4535_);
v___x_4547_ = lean_box(0);
v_isShared_4548_ = v_isSharedCheck_4573_;
goto v_resetjp_4546_;
}
v_resetjp_4546_:
{
uint64_t v_tid_4549_; lean_object* v_traces_4550_; lean_object* v___x_4552_; uint8_t v_isShared_4553_; uint8_t v_isSharedCheck_4572_; 
v_tid_4549_ = lean_ctor_get_uint64(v_traceState_4536_, sizeof(void*)*1);
v_traces_4550_ = lean_ctor_get(v_traceState_4536_, 0);
v_isSharedCheck_4572_ = !lean_is_exclusive(v_traceState_4536_);
if (v_isSharedCheck_4572_ == 0)
{
v___x_4552_ = v_traceState_4536_;
v_isShared_4553_ = v_isSharedCheck_4572_;
goto v_resetjp_4551_;
}
else
{
lean_inc(v_traces_4550_);
lean_dec(v_traceState_4536_);
v___x_4552_ = lean_box(0);
v_isShared_4553_ = v_isSharedCheck_4572_;
goto v_resetjp_4551_;
}
v_resetjp_4551_:
{
lean_object* v___x_4554_; lean_object* v___x_4555_; double v___x_4556_; uint8_t v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; lean_object* v___x_4563_; lean_object* v___x_4565_; 
v___x_4554_ = lean_box(0);
v___x_4555_ = lean_box(0);
v___x_4556_ = lean_float_of_bits(0ULL);
v___x_4557_ = 0;
v___x_4558_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0));
v___x_4559_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4559_, 0, v_cls_4525_);
lean_ctor_set(v___x_4559_, 1, v___x_4555_);
lean_ctor_set(v___x_4559_, 2, v___x_4558_);
lean_ctor_set_float(v___x_4559_, sizeof(void*)*3, v___x_4556_);
lean_ctor_set_float(v___x_4559_, sizeof(void*)*3 + 8, v___x_4556_);
lean_ctor_set_uint8(v___x_4559_, sizeof(void*)*3 + 16, v___x_4557_);
v___x_4560_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1));
v___x_4561_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4561_, 0, v___x_4559_);
lean_ctor_set(v___x_4561_, 1, v___y_4533_);
lean_ctor_set(v___x_4561_, 2, v___x_4560_);
lean_inc(v_ref_4532_);
v___x_4562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4562_, 0, v_ref_4532_);
lean_ctor_set(v___x_4562_, 1, v___x_4561_);
v___x_4563_ = l_Lean_PersistentArray_push___redArg(v_traces_4550_, v___x_4562_);
if (v_isShared_4553_ == 0)
{
lean_ctor_set(v___x_4552_, 0, v___x_4563_);
v___x_4565_ = v___x_4552_;
goto v_reusejp_4564_;
}
else
{
lean_object* v_reuseFailAlloc_4571_; 
v_reuseFailAlloc_4571_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4571_, 0, v___x_4563_);
lean_ctor_set_uint64(v_reuseFailAlloc_4571_, sizeof(void*)*1, v_tid_4549_);
v___x_4565_ = v_reuseFailAlloc_4571_;
goto v_reusejp_4564_;
}
v_reusejp_4564_:
{
lean_object* v___x_4567_; 
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 4, v___x_4565_);
v___x_4567_ = v___x_4547_;
goto v_reusejp_4566_;
}
else
{
lean_object* v_reuseFailAlloc_4570_; 
v_reuseFailAlloc_4570_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4570_, 0, v_env_4537_);
lean_ctor_set(v_reuseFailAlloc_4570_, 1, v_nextMacroScope_4538_);
lean_ctor_set(v_reuseFailAlloc_4570_, 2, v_ngen_4539_);
lean_ctor_set(v_reuseFailAlloc_4570_, 3, v_auxDeclNGen_4540_);
lean_ctor_set(v_reuseFailAlloc_4570_, 4, v___x_4565_);
lean_ctor_set(v_reuseFailAlloc_4570_, 5, v_cache_4541_);
lean_ctor_set(v_reuseFailAlloc_4570_, 6, v_recordedDeps_4542_);
lean_ctor_set(v_reuseFailAlloc_4570_, 7, v_messages_4543_);
lean_ctor_set(v_reuseFailAlloc_4570_, 8, v_infoState_4544_);
lean_ctor_set(v_reuseFailAlloc_4570_, 9, v_snapshotTasks_4545_);
v___x_4567_ = v_reuseFailAlloc_4570_;
goto v_reusejp_4566_;
}
v_reusejp_4566_:
{
lean_object* v___x_4568_; uint8_t v_tag_4569_; 
v___x_4568_ = lean_st_ref_put(v___y_4530_, v___x_4567_);
v_tag_4569_ = 0;
struct lean_results_1 _res = {v___x_4554_, v_tag_4569_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___boxed(lean_object* v_cls_4574_, lean_object* v_msg_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_, lean_object* v___y_4578_, lean_object* v___y_4579_, lean_object* v___y_4580_){
_start:
{
lean_object* v_res_4581_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg(v_cls_4574_, v_msg_4575_, v___y_4576_, v___y_4577_, v___y_4578_, v___y_4579_);
v_res_4581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4581_, 0, _res.v0);
}
lean_dec(v___y_4579_);
lean_dec_ref(v___y_4578_);
lean_dec(v___y_4577_);
lean_dec_ref(v___y_4576_);
return v_res_4581_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(uint8_t v___x_4582_, lean_object* v___f_4583_, lean_object* v_____r_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_, lean_object* v___y_4588_, lean_object* v___y_4589_, lean_object* v___y_4590_, lean_object* v___y_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_, lean_object* v___y_4596_){
_start:
{
lean_object* v___x_4598_; lean_object* v_caches_4599_; lean_object* v_typeAnalysis_4600_; lean_object* v_target_4601_; lean_object* v_hypotheses_4602_; lean_object* v_eprBvProblem_4603_; lean_object* v___x_4605_; uint8_t v_isShared_4606_; uint8_t v_isSharedCheck_4613_; 
v___x_4598_ = lean_st_ref_take(v___y_4587_);
v_caches_4599_ = lean_ctor_get(v___x_4598_, 0);
v_typeAnalysis_4600_ = lean_ctor_get(v___x_4598_, 1);
v_target_4601_ = lean_ctor_get(v___x_4598_, 2);
v_hypotheses_4602_ = lean_ctor_get(v___x_4598_, 3);
v_eprBvProblem_4603_ = lean_ctor_get(v___x_4598_, 4);
v_isSharedCheck_4613_ = !lean_is_exclusive(v___x_4598_);
if (v_isSharedCheck_4613_ == 0)
{
v___x_4605_ = v___x_4598_;
v_isShared_4606_ = v_isSharedCheck_4613_;
goto v_resetjp_4604_;
}
else
{
lean_inc(v_eprBvProblem_4603_);
lean_inc(v_hypotheses_4602_);
lean_inc(v_target_4601_);
lean_inc(v_typeAnalysis_4600_);
lean_inc(v_caches_4599_);
lean_dec(v___x_4598_);
v___x_4605_ = lean_box(0);
v_isShared_4606_ = v_isSharedCheck_4613_;
goto v_resetjp_4604_;
}
v_resetjp_4604_:
{
lean_object* v___x_4607_; lean_object* v___x_4609_; 
v___x_4607_ = lean_box(0);
if (v_isShared_4606_ == 0)
{
v___x_4609_ = v___x_4605_;
goto v_reusejp_4608_;
}
else
{
lean_object* v_reuseFailAlloc_4612_; 
v_reuseFailAlloc_4612_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4612_, 0, v_caches_4599_);
lean_ctor_set(v_reuseFailAlloc_4612_, 1, v_typeAnalysis_4600_);
lean_ctor_set(v_reuseFailAlloc_4612_, 2, v_target_4601_);
lean_ctor_set(v_reuseFailAlloc_4612_, 3, v_hypotheses_4602_);
lean_ctor_set(v_reuseFailAlloc_4612_, 4, v_eprBvProblem_4603_);
v___x_4609_ = v_reuseFailAlloc_4612_;
goto v_reusejp_4608_;
}
v_reusejp_4608_:
{
lean_object* v___x_4610_; lean_object* v___x_4611_; 
lean_ctor_set_uint8(v___x_4609_, sizeof(void*)*5, v___x_4582_);
v___x_4610_ = lean_st_ref_put(v___y_4587_, v___x_4609_);
lean_inc(v___y_4596_);
lean_inc_ref(v___y_4595_);
lean_inc(v___y_4594_);
lean_inc_ref(v___y_4593_);
lean_inc(v___y_4592_);
lean_inc_ref(v___y_4591_);
lean_inc(v___y_4590_);
lean_inc_ref(v___y_4589_);
lean_inc(v___y_4588_);
lean_inc(v___y_4587_);
lean_inc_ref(v___y_4586_);
lean_inc(v___y_4585_);
v___x_4611_ = lean_apply_14(v___f_4583_, v___x_4607_, v___y_4585_, v___y_4586_, v___y_4587_, v___y_4588_, v___y_4589_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4611_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4611_);
lean_dec_ref(v___x_4611_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1___boxed(lean_object* v___x_4614_, lean_object* v___f_4615_, lean_object* v_____r_4616_, lean_object* v___y_4617_, lean_object* v___y_4618_, lean_object* v___y_4619_, lean_object* v___y_4620_, lean_object* v___y_4621_, lean_object* v___y_4622_, lean_object* v___y_4623_, lean_object* v___y_4624_, lean_object* v___y_4625_, lean_object* v___y_4626_, lean_object* v___y_4627_, lean_object* v___y_4628_, lean_object* v___y_4629_){
_start:
{
uint8_t v___x_31725__boxed_4630_; lean_object* v_res_4631_; 
v___x_31725__boxed_4630_ = lean_unbox(v___x_4614_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(v___x_31725__boxed_4630_, v___f_4615_, v_____r_4616_, v___y_4617_, v___y_4618_, v___y_4619_, v___y_4620_, v___y_4621_, v___y_4622_, v___y_4623_, v___y_4624_, v___y_4625_, v___y_4626_, v___y_4627_, v___y_4628_);
v_res_4631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4631_, 0, _res.v0);
}
lean_dec(v___y_4628_);
lean_dec_ref(v___y_4627_);
lean_dec(v___y_4626_);
lean_dec_ref(v___y_4625_);
lean_dec(v___y_4624_);
lean_dec_ref(v___y_4623_);
lean_dec(v___y_4622_);
lean_dec_ref(v___y_4621_);
lean_dec(v___y_4620_);
lean_dec(v___y_4619_);
lean_dec_ref(v___y_4618_);
lean_dec(v___y_4617_);
return v_res_4631_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0(lean_object* v_snd_4632_, lean_object* v_a_4633_, lean_object* v___x_4634_, lean_object* v_____r_4635_, lean_object* v___y_4636_, lean_object* v___y_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_){
_start:
{
lean_object* v___x_4649_; lean_object* v___x_4650_; lean_object* v___x_4651_; uint8_t v_tag_4652_; 
v___x_4649_ = lean_array_push(v_snd_4632_, v_a_4633_);
v___x_4650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4650_, 0, v___x_4634_);
lean_ctor_set(v___x_4650_, 1, v___x_4649_);
v___x_4651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4651_, 0, v___x_4650_);
v_tag_4652_ = 0;
struct lean_results_1 _res = {v___x_4651_, v_tag_4652_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_snd_4653_ = _args[0];
lean_object* v_a_4654_ = _args[1];
lean_object* v___x_4655_ = _args[2];
lean_object* v_____r_4656_ = _args[3];
lean_object* v___y_4657_ = _args[4];
lean_object* v___y_4658_ = _args[5];
lean_object* v___y_4659_ = _args[6];
lean_object* v___y_4660_ = _args[7];
lean_object* v___y_4661_ = _args[8];
lean_object* v___y_4662_ = _args[9];
lean_object* v___y_4663_ = _args[10];
lean_object* v___y_4664_ = _args[11];
lean_object* v___y_4665_ = _args[12];
lean_object* v___y_4666_ = _args[13];
lean_object* v___y_4667_ = _args[14];
lean_object* v___y_4668_ = _args[15];
lean_object* v___y_4669_ = _args[16];
_start:
{
lean_object* v_res_4670_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0(v_snd_4653_, v_a_4654_, v___x_4655_, v_____r_4656_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_, v___y_4663_, v___y_4664_, v___y_4665_, v___y_4666_, v___y_4667_, v___y_4668_);
v_res_4670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4670_, 0, _res.v0);
}
lean_dec(v___y_4668_);
lean_dec_ref(v___y_4667_);
lean_dec(v___y_4666_);
lean_dec_ref(v___y_4665_);
lean_dec(v___y_4664_);
lean_dec_ref(v___y_4663_);
lean_dec(v___y_4662_);
lean_dec_ref(v___y_4661_);
lean_dec(v___y_4660_);
lean_dec(v___y_4659_);
lean_dec_ref(v___y_4658_);
lean_dec(v___y_4657_);
return v_res_4670_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg(lean_object* v_upperBound_4671_, lean_object* v___x_4672_, lean_object* v_methods_4673_, lean_object* v_config_4674_, lean_object* v_a_4675_, lean_object* v_b_4676_, lean_object* v___y_4677_, lean_object* v___y_4678_, lean_object* v___y_4679_, lean_object* v___y_4680_, lean_object* v___y_4681_, lean_object* v___y_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_){
_start:
{
lean_object* v___y_4691_; uint8_t v___x_4702_; 
v___x_4702_ = lean_nat_dec_lt(v_a_4675_, v_upperBound_4671_);
if (v___x_4702_ == 0)
{
uint8_t v_tag_4703_; 
lean_dec(v_a_4675_);
lean_dec_ref(v_config_4674_);
lean_dec_ref(v_methods_4673_);
v_tag_4703_ = 0;
struct lean_results_1 _res = {v_b_4676_, v_tag_4703_};
return _res;
}
else
{
lean_object* v_snd_4704_; lean_object* v___x_4706_; uint8_t v_isShared_4707_; uint8_t v_isSharedCheck_4768_; 
v_snd_4704_ = lean_ctor_get(v_b_4676_, 1);
v_isSharedCheck_4768_ = !lean_is_exclusive(v_b_4676_);
if (v_isSharedCheck_4768_ == 0)
{
lean_object* v_unused_4769_; 
v_unused_4769_ = lean_ctor_get(v_b_4676_, 0);
lean_dec(v_unused_4769_);
v___x_4706_ = v_b_4676_;
v_isShared_4707_ = v_isSharedCheck_4768_;
goto v_resetjp_4705_;
}
else
{
lean_inc(v_snd_4704_);
lean_dec(v_b_4676_);
v___x_4706_ = lean_box(0);
v_isShared_4707_ = v_isSharedCheck_4768_;
goto v_resetjp_4705_;
}
v_resetjp_4705_:
{
lean_object* v___x_4708_; lean_object* v___x_4709_; lean_object* v___x_4710_; lean_object* v___x_4711_; lean_object* v___x_4712_; lean_object* v_type_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; lean_object* v___y_4717_; uint8_t v___y_4718_; 
v___x_4708_ = lean_box(0);
v___x_4709_ = lean_array_fget_borrowed(v___x_4672_, v_a_4675_);
v___x_4710_ = lean_st_ref_take(v___y_4677_);
v___x_4711_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0);
v___x_4712_ = lean_st_ref_put(v___y_4677_, v___x_4711_);
v_type_4713_ = lean_ctor_get(v___x_4709_, 1);
v___x_4714_ = lean_unsigned_to_nat(0u);
v___x_4715_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4715_, 0, v___x_4714_);
lean_ctor_set(v___x_4715_, 1, v___x_4710_);
lean_ctor_set(v___x_4715_, 2, v___x_4711_);
lean_ctor_set(v___x_4715_, 3, v___x_4711_);
lean_inc_ref(v_type_4713_);
v___x_4716_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_4716_, 0, v_type_4713_);
lean_inc_ref(v_config_4674_);
lean_inc_ref(v_methods_4673_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_SimpM_run___redArg(v___x_4716_, v_methods_4673_, v_config_4674_, v___x_4715_, v___y_4683_, v___y_4684_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_);
v___y_4717_ = _res.v0;
v___y_4718_ = _res.v1;
}
if (v___y_4718_ == 0)
{
lean_object* v_snd_4719_; lean_object* v_fst_4720_; lean_object* v___x_4722_; uint8_t v_isShared_4723_; uint8_t v_isSharedCheck_4766_; 
v_snd_4719_ = lean_ctor_get(v___y_4717_, 1);
v_fst_4720_ = lean_ctor_get(v___y_4717_, 0);
v_isSharedCheck_4766_ = !lean_is_exclusive(v___y_4717_);
if (v_isSharedCheck_4766_ == 0)
{
v___x_4722_ = v___y_4717_;
v_isShared_4723_ = v_isSharedCheck_4766_;
goto v_resetjp_4721_;
}
else
{
lean_inc(v_snd_4719_);
lean_inc(v_fst_4720_);
lean_dec(v___y_4717_);
v___x_4722_ = lean_box(0);
v_isShared_4723_ = v_isSharedCheck_4766_;
goto v_resetjp_4721_;
}
v_resetjp_4721_:
{
lean_object* v_persistentCache_4724_; lean_object* v___x_4725_; lean_object* v___y_4726_; uint8_t v___y_4727_; 
v_persistentCache_4724_ = lean_ctor_get(v_snd_4719_, 1);
lean_inc_ref(v_persistentCache_4724_);
lean_dec(v_snd_4719_);
v___x_4725_ = lean_st_ref_swap(v___y_4677_, v_persistentCache_4724_);
lean_dec(v___x_4725_);
lean_inc(v___x_4709_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v___x_4709_, v_fst_4720_, v___y_4684_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_);
v___y_4726_ = _res.v0;
v___y_4727_ = _res.v1;
}
if (v___y_4727_ == 0)
{
lean_object* v_type_4728_; lean_object* v_value_4729_; uint8_t v___x_4730_; 
v_type_4728_ = lean_ctor_get(v___y_4726_, 1);
v_value_4729_ = lean_ctor_get(v___y_4726_, 2);
v___x_4730_ = l_Lean_Expr_isFalse(v_type_4728_);
if (v___x_4730_ == 0)
{
lean_object* v___f_4731_; uint8_t v___x_4732_; 
lean_del_object(v___x_4722_);
lean_inc(v___y_4726_);
lean_inc(v_snd_4704_);
v___f_4731_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0___boxed), 17, 3);
lean_closure_set(v___f_4731_, 0, v_snd_4704_);
lean_closure_set(v___f_4731_, 1, v___y_4726_);
lean_closure_set(v___f_4731_, 2, v___x_4708_);
v___x_4732_ = lean_expr_eqv(v_type_4713_, v_type_4728_);
if (v___x_4732_ == 0)
{
lean_object* v_toCold_4733_; lean_object* v_options_4734_; lean_object* v_inheritedTraceOptions_4735_; uint8_t v_hasTrace_4736_; 
lean_inc_ref(v_type_4728_);
lean_dec(v___y_4726_);
lean_dec(v_snd_4704_);
v_toCold_4733_ = lean_ctor_get(v___y_4687_, 0);
v_options_4734_ = lean_ctor_get(v_toCold_4733_, 2);
v_inheritedTraceOptions_4735_ = lean_ctor_get(v_toCold_4733_, 11);
v_hasTrace_4736_ = lean_ctor_get_uint8(v_options_4734_, sizeof(void*)*1);
if (v_hasTrace_4736_ == 0)
{
lean_dec_ref(v_type_4728_);
lean_del_object(v___x_4706_);
goto v___jp_4737_;
}
else
{
lean_object* v___x_4740_; lean_object* v___x_4741_; uint8_t v___x_4742_; 
v___x_4740_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_4741_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_4742_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4735_, v_options_4734_, v___x_4741_);
if (v___x_4742_ == 0)
{
lean_dec_ref(v_type_4728_);
lean_del_object(v___x_4706_);
goto v___jp_4737_;
}
else
{
lean_object* v___x_4743_; lean_object* v___x_4744_; lean_object* v___x_4746_; 
lean_inc_ref(v_type_4713_);
v___x_4743_ = l_Lean_MessageData_ofExpr(v_type_4713_);
v___x_4744_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
if (v_isShared_4707_ == 0)
{
lean_ctor_set_tag(v___x_4706_, 8);
lean_ctor_set(v___x_4706_, 1, v___x_4744_);
lean_ctor_set(v___x_4706_, 0, v___x_4743_);
v___x_4746_ = v___x_4706_;
goto v_reusejp_4745_;
}
else
{
lean_object* v_reuseFailAlloc_4753_; 
v_reuseFailAlloc_4753_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4753_, 0, v___x_4743_);
lean_ctor_set(v_reuseFailAlloc_4753_, 1, v___x_4744_);
v___x_4746_ = v_reuseFailAlloc_4753_;
goto v_reusejp_4745_;
}
v_reusejp_4745_:
{
lean_object* v___x_4747_; lean_object* v___x_4748_; lean_object* v___y_4749_; uint8_t v___y_4750_; 
v___x_4747_ = l_Lean_MessageData_ofExpr(v_type_4728_);
v___x_4748_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4748_, 0, v___x_4746_);
lean_ctor_set(v___x_4748_, 1, v___x_4747_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg(v___x_4740_, v___x_4748_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_);
v___y_4749_ = _res.v0;
v___y_4750_ = _res.v1;
}
if (v___y_4750_ == 0)
{
lean_object* v___x_4751_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(v___x_4702_, v___f_4731_, v___y_4749_, v___y_4677_, v___y_4678_, v___y_4679_, v___y_4680_, v___y_4681_, v___y_4682_, v___y_4683_, v___y_4684_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_);
v___x_4751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4751_, 0, _res.v0);
}
v___y_4691_ = v___x_4751_;
goto v___jp_4690_;
}
else
{
uint8_t v_tag_4752_; 
lean_dec_ref(v___f_4731_);
lean_dec(v_a_4675_);
lean_dec_ref(v_config_4674_);
lean_dec_ref(v_methods_4673_);
v_tag_4752_ = 1;
struct lean_results_1 _res = {v___y_4749_, v_tag_4752_};
return _res;
}
}
}
}
v___jp_4737_:
{
lean_object* v___x_4738_; lean_object* v___x_4739_; 
v___x_4738_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(v___x_4702_, v___f_4731_, v___x_4738_, v___y_4677_, v___y_4678_, v___y_4679_, v___y_4680_, v___y_4681_, v___y_4682_, v___y_4683_, v___y_4684_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_);
v___x_4739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4739_, 0, _res.v0);
}
v___y_4691_ = v___x_4739_;
goto v___jp_4690_;
}
}
else
{
lean_object* v___x_4754_; lean_object* v___x_4755_; 
lean_dec_ref(v___f_4731_);
lean_del_object(v___x_4706_);
v___x_4754_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0(v_snd_4704_, v___y_4726_, v___x_4708_, v___x_4754_, v___y_4677_, v___y_4678_, v___y_4679_, v___y_4680_, v___y_4681_, v___y_4682_, v___y_4683_, v___y_4684_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_);
v___x_4755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4755_, 0, _res.v0);
}
v___y_4691_ = v___x_4755_;
goto v___jp_4690_;
}
}
else
{
lean_object* v___y_4756_; uint8_t v___y_4757_; 
lean_inc_ref(v_value_4729_);
lean_dec(v___y_4726_);
lean_del_object(v___x_4706_);
lean_dec(v_a_4675_);
lean_dec_ref(v_config_4674_);
lean_dec_ref(v_methods_4673_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_4729_, v___y_4679_, v___y_4680_, v___y_4681_, v___y_4682_, v___y_4683_, v___y_4684_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_);
v___y_4756_ = _res.v0;
v___y_4757_ = _res.v1;
}
if (v___y_4757_ == 0)
{
lean_object* v___x_4758_; lean_object* v___x_4759_; lean_object* v___x_4761_; 
lean_dec(v___y_4756_);
v___x_4758_ = lean_box(v___x_4702_);
v___x_4759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4759_, 0, v___x_4758_);
if (v_isShared_4723_ == 0)
{
lean_ctor_set(v___x_4722_, 1, v_snd_4704_);
lean_ctor_set(v___x_4722_, 0, v___x_4759_);
v___x_4761_ = v___x_4722_;
goto v_reusejp_4760_;
}
else
{
lean_object* v_reuseFailAlloc_4763_; 
v_reuseFailAlloc_4763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4763_, 0, v___x_4759_);
lean_ctor_set(v_reuseFailAlloc_4763_, 1, v_snd_4704_);
v___x_4761_ = v_reuseFailAlloc_4763_;
goto v_reusejp_4760_;
}
v_reusejp_4760_:
{
uint8_t v_tag_4762_; 
v_tag_4762_ = 0;
struct lean_results_1 _res = {v___x_4761_, v_tag_4762_};
return _res;
}
}
else
{
uint8_t v_tag_4764_; 
lean_del_object(v___x_4722_);
lean_dec(v_snd_4704_);
v_tag_4764_ = 1;
struct lean_results_1 _res = {v___y_4756_, v_tag_4764_};
return _res;
}
}
}
else
{
uint8_t v_tag_4765_; 
lean_del_object(v___x_4722_);
lean_del_object(v___x_4706_);
lean_dec(v_snd_4704_);
lean_dec(v_a_4675_);
lean_dec_ref(v_config_4674_);
lean_dec_ref(v_methods_4673_);
v_tag_4765_ = 1;
struct lean_results_1 _res = {v___y_4726_, v_tag_4765_};
return _res;
}
}
}
else
{
uint8_t v_tag_4767_; 
lean_del_object(v___x_4706_);
lean_dec(v_snd_4704_);
lean_dec(v_a_4675_);
lean_dec_ref(v_config_4674_);
lean_dec_ref(v_methods_4673_);
v_tag_4767_ = 1;
struct lean_results_1 _res = {v___y_4717_, v_tag_4767_};
return _res;
}
}
}
v___jp_4690_:
{
if (lean_ptr_tag(v___y_4691_) == 0)
{
lean_object* v_a_4692_; 
v_a_4692_ = lean_ctor_get(v___y_4691_, 0);
lean_inc(v_a_4692_);
lean_dec_ref_known(v___y_4691_, 1);
if (lean_obj_tag(v_a_4692_) == 0)
{
lean_object* v_a_4693_; uint8_t v_tag_4694_; 
lean_dec(v_a_4675_);
lean_dec_ref(v_config_4674_);
lean_dec_ref(v_methods_4673_);
v_a_4693_ = lean_ctor_get(v_a_4692_, 0);
lean_inc(v_a_4693_);
lean_dec_ref_known(v_a_4692_, 1);
v_tag_4694_ = 0;
struct lean_results_1 _res = {v_a_4693_, v_tag_4694_};
return _res;
}
else
{
lean_object* v_a_4695_; lean_object* v___x_4696_; lean_object* v___x_4697_; 
v_a_4695_ = lean_ctor_get(v_a_4692_, 0);
lean_inc(v_a_4695_);
lean_dec_ref_known(v_a_4692_, 1);
v___x_4696_ = lean_unsigned_to_nat(1u);
v___x_4697_ = lean_nat_add(v_a_4675_, v___x_4696_);
lean_dec(v_a_4675_);
v_a_4675_ = v___x_4697_;
v_b_4676_ = v_a_4695_;
goto _start;
}
}
else
{
lean_object* v_a_4700_; uint8_t v_tag_4701_; 
lean_dec(v_a_4675_);
lean_dec_ref(v_config_4674_);
lean_dec_ref(v_methods_4673_);
v_a_4700_ = lean_ctor_get(v___y_4691_, 0);
lean_inc(v_a_4700_);
lean_dec_ref_known(v___y_4691_, 1);
v_tag_4701_ = 1;
struct lean_results_1 _res = {v_a_4700_, v_tag_4701_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_4770_ = _args[0];
lean_object* v___x_4771_ = _args[1];
lean_object* v_methods_4772_ = _args[2];
lean_object* v_config_4773_ = _args[3];
lean_object* v_a_4774_ = _args[4];
lean_object* v_b_4775_ = _args[5];
lean_object* v___y_4776_ = _args[6];
lean_object* v___y_4777_ = _args[7];
lean_object* v___y_4778_ = _args[8];
lean_object* v___y_4779_ = _args[9];
lean_object* v___y_4780_ = _args[10];
lean_object* v___y_4781_ = _args[11];
lean_object* v___y_4782_ = _args[12];
lean_object* v___y_4783_ = _args[13];
lean_object* v___y_4784_ = _args[14];
lean_object* v___y_4785_ = _args[15];
lean_object* v___y_4786_ = _args[16];
lean_object* v___y_4787_ = _args[17];
lean_object* v___y_4788_ = _args[18];
_start:
{
lean_object* v_res_4789_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg(v_upperBound_4770_, v___x_4771_, v_methods_4772_, v_config_4773_, v_a_4774_, v_b_4775_, v___y_4776_, v___y_4777_, v___y_4778_, v___y_4779_, v___y_4780_, v___y_4781_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_, v___y_4786_, v___y_4787_);
v_res_4789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4789_, 0, _res.v0);
}
lean_dec(v___y_4787_);
lean_dec_ref(v___y_4786_);
lean_dec(v___y_4785_);
lean_dec_ref(v___y_4784_);
lean_dec(v___y_4783_);
lean_dec_ref(v___y_4782_);
lean_dec(v___y_4781_);
lean_dec_ref(v___y_4780_);
lean_dec(v___y_4779_);
lean_dec(v___y_4778_);
lean_dec_ref(v___y_4777_);
lean_dec(v___y_4776_);
lean_dec_ref(v___x_4771_);
lean_dec(v_upperBound_4770_);
return v_res_4789_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go(lean_object* v_methods_4790_, lean_object* v_config_4791_, lean_object* v_a_4792_, lean_object* v_a_4793_, lean_object* v_a_4794_, lean_object* v_a_4795_, lean_object* v_a_4796_, lean_object* v_a_4797_, lean_object* v_a_4798_, lean_object* v_a_4799_, lean_object* v_a_4800_, lean_object* v_a_4801_, lean_object* v_a_4802_, lean_object* v_a_4803_){
_start:
{
lean_object* v___x_4805_; lean_object* v_hypotheses_4806_; lean_object* v___x_4807_; lean_object* v_newHyps_4808_; lean_object* v___x_4809_; lean_object* v___x_4810_; lean_object* v___x_4811_; lean_object* v___y_4812_; uint8_t v___y_4813_; 
v___x_4805_ = lean_st_ref_get(v_a_4794_);
v_hypotheses_4806_ = lean_ctor_get(v___x_4805_, 3);
lean_inc_ref(v_hypotheses_4806_);
lean_dec(v___x_4805_);
v___x_4807_ = lean_array_get_size(v_hypotheses_4806_);
v_newHyps_4808_ = lean_mk_empty_array_with_capacity(v___x_4807_);
v___x_4809_ = lean_unsigned_to_nat(0u);
v___x_4810_ = lean_box(0);
v___x_4811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4811_, 0, v___x_4810_);
lean_ctor_set(v___x_4811_, 1, v_newHyps_4808_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg(v___x_4807_, v_hypotheses_4806_, v_methods_4790_, v_config_4791_, v___x_4809_, v___x_4811_, v_a_4792_, v_a_4793_, v_a_4794_, v_a_4795_, v_a_4796_, v_a_4797_, v_a_4798_, v_a_4799_, v_a_4800_, v_a_4801_, v_a_4802_, v_a_4803_);
v___y_4812_ = _res.v0;
v___y_4813_ = _res.v1;
}
lean_dec_ref(v_hypotheses_4806_);
if (v___y_4813_ == 0)
{
lean_object* v_fst_4814_; 
v_fst_4814_ = lean_ctor_get(v___y_4812_, 0);
if (!lean_is_scalar(v_fst_4814_))
{
lean_object* v_val_4834_; uint8_t v_tag_4835_; 
lean_inc_ref(v_fst_4814_);
lean_dec(v___y_4812_);
v_val_4834_ = lean_ctor_get(v_fst_4814_, 0);
lean_inc(v_val_4834_);
lean_dec_ref_known(v_fst_4814_, 1);
v_tag_4835_ = 0;
struct lean_results_1 _res = {v_val_4834_, v_tag_4835_};
return _res;
}
else
{
lean_object* v_snd_4815_; lean_object* v___x_4816_; lean_object* v_caches_4817_; lean_object* v_typeAnalysis_4818_; lean_object* v_target_4819_; uint8_t v_didChange_4820_; lean_object* v_eprBvProblem_4821_; lean_object* v___x_4823_; uint8_t v_isShared_4824_; uint8_t v_isSharedCheck_4832_; 
v_snd_4815_ = lean_ctor_get(v___y_4812_, 1);
lean_inc(v_snd_4815_);
lean_dec(v___y_4812_);
v___x_4816_ = lean_st_ref_take(v_a_4794_);
v_caches_4817_ = lean_ctor_get(v___x_4816_, 0);
v_typeAnalysis_4818_ = lean_ctor_get(v___x_4816_, 1);
v_target_4819_ = lean_ctor_get(v___x_4816_, 2);
v_didChange_4820_ = lean_ctor_get_uint8(v___x_4816_, sizeof(void*)*5);
v_eprBvProblem_4821_ = lean_ctor_get(v___x_4816_, 4);
v_isSharedCheck_4832_ = !lean_is_exclusive(v___x_4816_);
if (v_isSharedCheck_4832_ == 0)
{
lean_object* v_unused_4833_; 
v_unused_4833_ = lean_ctor_get(v___x_4816_, 3);
lean_dec(v_unused_4833_);
v___x_4823_ = v___x_4816_;
v_isShared_4824_ = v_isSharedCheck_4832_;
goto v_resetjp_4822_;
}
else
{
lean_inc(v_eprBvProblem_4821_);
lean_inc(v_target_4819_);
lean_inc(v_typeAnalysis_4818_);
lean_inc(v_caches_4817_);
lean_dec(v___x_4816_);
v___x_4823_ = lean_box(0);
v_isShared_4824_ = v_isSharedCheck_4832_;
goto v_resetjp_4822_;
}
v_resetjp_4822_:
{
lean_object* v___x_4826_; 
if (v_isShared_4824_ == 0)
{
lean_ctor_set(v___x_4823_, 3, v_snd_4815_);
v___x_4826_ = v___x_4823_;
goto v_reusejp_4825_;
}
else
{
lean_object* v_reuseFailAlloc_4831_; 
v_reuseFailAlloc_4831_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4831_, 0, v_caches_4817_);
lean_ctor_set(v_reuseFailAlloc_4831_, 1, v_typeAnalysis_4818_);
lean_ctor_set(v_reuseFailAlloc_4831_, 2, v_target_4819_);
lean_ctor_set(v_reuseFailAlloc_4831_, 3, v_snd_4815_);
lean_ctor_set(v_reuseFailAlloc_4831_, 4, v_eprBvProblem_4821_);
lean_ctor_set_uint8(v_reuseFailAlloc_4831_, sizeof(void*)*5, v_didChange_4820_);
v___x_4826_ = v_reuseFailAlloc_4831_;
goto v_reusejp_4825_;
}
v_reusejp_4825_:
{
lean_object* v___x_4827_; uint8_t v___x_4828_; uint8_t v_tag_4829_; lean_object* v___x_4830_; 
v___x_4827_ = lean_st_ref_put(v_a_4794_, v___x_4826_);
v___x_4828_ = 0;
v_tag_4829_ = 0;
v___x_4830_ = lean_box(v___x_4828_);
struct lean_results_1 _res = {v___x_4830_, v_tag_4829_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4836_; 
v_tag_4836_ = 1;
struct lean_results_1 _res = {v___y_4812_, v_tag_4836_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go___boxed(lean_object* v_methods_4837_, lean_object* v_config_4838_, lean_object* v_a_4839_, lean_object* v_a_4840_, lean_object* v_a_4841_, lean_object* v_a_4842_, lean_object* v_a_4843_, lean_object* v_a_4844_, lean_object* v_a_4845_, lean_object* v_a_4846_, lean_object* v_a_4847_, lean_object* v_a_4848_, lean_object* v_a_4849_, lean_object* v_a_4850_, lean_object* v_a_4851_){
_start:
{
lean_object* v_res_4852_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go(v_methods_4837_, v_config_4838_, v_a_4839_, v_a_4840_, v_a_4841_, v_a_4842_, v_a_4843_, v_a_4844_, v_a_4845_, v_a_4846_, v_a_4847_, v_a_4848_, v_a_4849_, v_a_4850_);
v_res_4852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4852_, 0, _res.v0);
}
lean_dec(v_a_4850_);
lean_dec_ref(v_a_4849_);
lean_dec(v_a_4848_);
lean_dec_ref(v_a_4847_);
lean_dec(v_a_4846_);
lean_dec_ref(v_a_4845_);
lean_dec(v_a_4844_);
lean_dec_ref(v_a_4843_);
lean_dec(v_a_4842_);
lean_dec(v_a_4841_);
lean_dec_ref(v_a_4840_);
lean_dec(v_a_4839_);
return v_res_4852_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0(lean_object* v_cls_4853_, lean_object* v_msg_4854_, lean_object* v___y_4855_, lean_object* v___y_4856_, lean_object* v___y_4857_, lean_object* v___y_4858_, lean_object* v___y_4859_, lean_object* v___y_4860_, lean_object* v___y_4861_, lean_object* v___y_4862_, lean_object* v___y_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_, lean_object* v___y_4866_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg(v_cls_4853_, v_msg_4854_, v___y_4863_, v___y_4864_, v___y_4865_, v___y_4866_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___boxed(lean_object* v_cls_4870_, lean_object* v_msg_4871_, lean_object* v___y_4872_, lean_object* v___y_4873_, lean_object* v___y_4874_, lean_object* v___y_4875_, lean_object* v___y_4876_, lean_object* v___y_4877_, lean_object* v___y_4878_, lean_object* v___y_4879_, lean_object* v___y_4880_, lean_object* v___y_4881_, lean_object* v___y_4882_, lean_object* v___y_4883_, lean_object* v___y_4884_){
_start:
{
lean_object* v_res_4885_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0(v_cls_4870_, v_msg_4871_, v___y_4872_, v___y_4873_, v___y_4874_, v___y_4875_, v___y_4876_, v___y_4877_, v___y_4878_, v___y_4879_, v___y_4880_, v___y_4881_, v___y_4882_, v___y_4883_);
v_res_4885_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4885_, 0, _res.v0);
}
lean_dec(v___y_4883_);
lean_dec_ref(v___y_4882_);
lean_dec(v___y_4881_);
lean_dec_ref(v___y_4880_);
lean_dec(v___y_4879_);
lean_dec_ref(v___y_4878_);
lean_dec(v___y_4877_);
lean_dec_ref(v___y_4876_);
lean_dec(v___y_4875_);
lean_dec(v___y_4874_);
lean_dec_ref(v___y_4873_);
lean_dec(v___y_4872_);
return v_res_4885_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1(lean_object* v_upperBound_4886_, lean_object* v___x_4887_, lean_object* v_methods_4888_, lean_object* v_config_4889_, lean_object* v_inst_4890_, lean_object* v_R_4891_, lean_object* v_a_4892_, lean_object* v_b_4893_, lean_object* v_c_4894_, lean_object* v___y_4895_, lean_object* v___y_4896_, lean_object* v___y_4897_, lean_object* v___y_4898_, lean_object* v___y_4899_, lean_object* v___y_4900_, lean_object* v___y_4901_, lean_object* v___y_4902_, lean_object* v___y_4903_, lean_object* v___y_4904_, lean_object* v___y_4905_, lean_object* v___y_4906_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg(v_upperBound_4886_, v___x_4887_, v_methods_4888_, v_config_4889_, v_a_4892_, v_b_4893_, v___y_4895_, v___y_4896_, v___y_4897_, v___y_4898_, v___y_4899_, v___y_4900_, v___y_4901_, v___y_4902_, v___y_4903_, v___y_4904_, v___y_4905_, v___y_4906_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_4910_ = _args[0];
lean_object* v___x_4911_ = _args[1];
lean_object* v_methods_4912_ = _args[2];
lean_object* v_config_4913_ = _args[3];
lean_object* v_inst_4914_ = _args[4];
lean_object* v_R_4915_ = _args[5];
lean_object* v_a_4916_ = _args[6];
lean_object* v_b_4917_ = _args[7];
lean_object* v_c_4918_ = _args[8];
lean_object* v___y_4919_ = _args[9];
lean_object* v___y_4920_ = _args[10];
lean_object* v___y_4921_ = _args[11];
lean_object* v___y_4922_ = _args[12];
lean_object* v___y_4923_ = _args[13];
lean_object* v___y_4924_ = _args[14];
lean_object* v___y_4925_ = _args[15];
lean_object* v___y_4926_ = _args[16];
lean_object* v___y_4927_ = _args[17];
lean_object* v___y_4928_ = _args[18];
lean_object* v___y_4929_ = _args[19];
lean_object* v___y_4930_ = _args[20];
lean_object* v___y_4931_ = _args[21];
_start:
{
lean_object* v_res_4932_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1(v_upperBound_4910_, v___x_4911_, v_methods_4912_, v_config_4913_, v_inst_4914_, v_R_4915_, v_a_4916_, v_b_4917_, v_c_4918_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_, v___y_4923_, v___y_4924_, v___y_4925_, v___y_4926_, v___y_4927_, v___y_4928_, v___y_4929_, v___y_4930_);
v_res_4932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4932_, 0, _res.v0);
}
lean_dec(v___y_4930_);
lean_dec_ref(v___y_4929_);
lean_dec(v___y_4928_);
lean_dec_ref(v___y_4927_);
lean_dec(v___y_4926_);
lean_dec_ref(v___y_4925_);
lean_dec(v___y_4924_);
lean_dec_ref(v___y_4923_);
lean_dec(v___y_4922_);
lean_dec(v___y_4921_);
lean_dec_ref(v___y_4920_);
lean_dec(v___y_4919_);
lean_dec_ref(v___x_4911_);
lean_dec(v_upperBound_4910_);
return v_res_4932_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps(lean_object* v_methods_4933_, lean_object* v_config_4934_, lean_object* v_a_4935_, lean_object* v_a_4936_, lean_object* v_a_4937_, lean_object* v_a_4938_, lean_object* v_a_4939_, lean_object* v_a_4940_, lean_object* v_a_4941_, lean_object* v_a_4942_, lean_object* v_a_4943_, lean_object* v_a_4944_, lean_object* v_a_4945_){
_start:
{
lean_object* v___x_4947_; lean_object* v___x_4948_; lean_object* v___y_4949_; uint8_t v___y_4950_; 
v___x_4947_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0);
v___x_4948_ = lean_st_mk_ref(v___x_4947_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go(v_methods_4933_, v_config_4934_, v___x_4948_, v_a_4935_, v_a_4936_, v_a_4937_, v_a_4938_, v_a_4939_, v_a_4940_, v_a_4941_, v_a_4942_, v_a_4943_, v_a_4944_, v_a_4945_);
v___y_4949_ = _res.v0;
v___y_4950_ = _res.v1;
}
if (v___y_4950_ == 0)
{
lean_object* v___x_4951_; uint8_t v_tag_4952_; 
v___x_4951_ = lean_st_ref_get(v___x_4948_);
lean_dec(v___x_4948_);
lean_dec(v___x_4951_);
v_tag_4952_ = 0;
struct lean_results_1 _res = {v___y_4949_, v_tag_4952_};
return _res;
}
else
{
lean_dec(v___x_4948_);
struct lean_results_1 _res = {v___y_4949_, v___y_4950_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps___boxed(lean_object* v_methods_4953_, lean_object* v_config_4954_, lean_object* v_a_4955_, lean_object* v_a_4956_, lean_object* v_a_4957_, lean_object* v_a_4958_, lean_object* v_a_4959_, lean_object* v_a_4960_, lean_object* v_a_4961_, lean_object* v_a_4962_, lean_object* v_a_4963_, lean_object* v_a_4964_, lean_object* v_a_4965_, lean_object* v_a_4966_){
_start:
{
lean_object* v_res_4967_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps(v_methods_4953_, v_config_4954_, v_a_4955_, v_a_4956_, v_a_4957_, v_a_4958_, v_a_4959_, v_a_4960_, v_a_4961_, v_a_4962_, v_a_4963_, v_a_4964_, v_a_4965_);
v_res_4967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4967_, 0, _res.v0);
}
lean_dec(v_a_4965_);
lean_dec_ref(v_a_4964_);
lean_dec(v_a_4963_);
lean_dec_ref(v_a_4962_);
lean_dec(v_a_4961_);
lean_dec_ref(v_a_4960_);
lean_dec(v_a_4959_);
lean_dec_ref(v_a_4958_);
lean_dec(v_a_4957_);
lean_dec(v_a_4956_);
lean_dec_ref(v_a_4955_);
return v_res_4967_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg(lean_object* v_cls_4968_, lean_object* v_msg_4969_, lean_object* v___y_4970_, lean_object* v___y_4971_, lean_object* v___y_4972_, lean_object* v___y_4973_){
_start:
{
lean_object* v_ref_4975_; lean_object* v___y_4976_; uint8_t v___y_4977_; lean_object* v___x_4978_; lean_object* v_traceState_4979_; lean_object* v_env_4980_; lean_object* v_nextMacroScope_4981_; lean_object* v_ngen_4982_; lean_object* v_auxDeclNGen_4983_; lean_object* v_cache_4984_; lean_object* v_recordedDeps_4985_; lean_object* v_messages_4986_; lean_object* v_infoState_4987_; lean_object* v_snapshotTasks_4988_; lean_object* v___x_4990_; uint8_t v_isShared_4991_; uint8_t v_isSharedCheck_5016_; 
v_ref_4975_ = lean_ctor_get(v___y_4972_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(v_msg_4969_, v___y_4970_, v___y_4971_, v___y_4972_, v___y_4973_);
v___y_4976_ = _res.v0;
v___y_4977_ = _res.v1;
}
v___x_4978_ = lean_st_ref_take(v___y_4973_);
v_traceState_4979_ = lean_ctor_get(v___x_4978_, 4);
v_env_4980_ = lean_ctor_get(v___x_4978_, 0);
v_nextMacroScope_4981_ = lean_ctor_get(v___x_4978_, 1);
v_ngen_4982_ = lean_ctor_get(v___x_4978_, 2);
v_auxDeclNGen_4983_ = lean_ctor_get(v___x_4978_, 3);
v_cache_4984_ = lean_ctor_get(v___x_4978_, 5);
v_recordedDeps_4985_ = lean_ctor_get(v___x_4978_, 6);
v_messages_4986_ = lean_ctor_get(v___x_4978_, 7);
v_infoState_4987_ = lean_ctor_get(v___x_4978_, 8);
v_snapshotTasks_4988_ = lean_ctor_get(v___x_4978_, 9);
v_isSharedCheck_5016_ = !lean_is_exclusive(v___x_4978_);
if (v_isSharedCheck_5016_ == 0)
{
v___x_4990_ = v___x_4978_;
v_isShared_4991_ = v_isSharedCheck_5016_;
goto v_resetjp_4989_;
}
else
{
lean_inc(v_snapshotTasks_4988_);
lean_inc(v_infoState_4987_);
lean_inc(v_messages_4986_);
lean_inc(v_recordedDeps_4985_);
lean_inc(v_cache_4984_);
lean_inc(v_traceState_4979_);
lean_inc(v_auxDeclNGen_4983_);
lean_inc(v_ngen_4982_);
lean_inc(v_nextMacroScope_4981_);
lean_inc(v_env_4980_);
lean_dec(v___x_4978_);
v___x_4990_ = lean_box(0);
v_isShared_4991_ = v_isSharedCheck_5016_;
goto v_resetjp_4989_;
}
v_resetjp_4989_:
{
uint64_t v_tid_4992_; lean_object* v_traces_4993_; lean_object* v___x_4995_; uint8_t v_isShared_4996_; uint8_t v_isSharedCheck_5015_; 
v_tid_4992_ = lean_ctor_get_uint64(v_traceState_4979_, sizeof(void*)*1);
v_traces_4993_ = lean_ctor_get(v_traceState_4979_, 0);
v_isSharedCheck_5015_ = !lean_is_exclusive(v_traceState_4979_);
if (v_isSharedCheck_5015_ == 0)
{
v___x_4995_ = v_traceState_4979_;
v_isShared_4996_ = v_isSharedCheck_5015_;
goto v_resetjp_4994_;
}
else
{
lean_inc(v_traces_4993_);
lean_dec(v_traceState_4979_);
v___x_4995_ = lean_box(0);
v_isShared_4996_ = v_isSharedCheck_5015_;
goto v_resetjp_4994_;
}
v_resetjp_4994_:
{
lean_object* v___x_4997_; lean_object* v___x_4998_; double v___x_4999_; uint8_t v___x_5000_; lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5008_; 
v___x_4997_ = lean_box(0);
v___x_4998_ = lean_box(0);
v___x_4999_ = lean_float_of_bits(0ULL);
v___x_5000_ = 0;
v___x_5001_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0));
v___x_5002_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5002_, 0, v_cls_4968_);
lean_ctor_set(v___x_5002_, 1, v___x_4998_);
lean_ctor_set(v___x_5002_, 2, v___x_5001_);
lean_ctor_set_float(v___x_5002_, sizeof(void*)*3, v___x_4999_);
lean_ctor_set_float(v___x_5002_, sizeof(void*)*3 + 8, v___x_4999_);
lean_ctor_set_uint8(v___x_5002_, sizeof(void*)*3 + 16, v___x_5000_);
v___x_5003_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1));
v___x_5004_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_5004_, 0, v___x_5002_);
lean_ctor_set(v___x_5004_, 1, v___y_4976_);
lean_ctor_set(v___x_5004_, 2, v___x_5003_);
lean_inc(v_ref_4975_);
v___x_5005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5005_, 0, v_ref_4975_);
lean_ctor_set(v___x_5005_, 1, v___x_5004_);
v___x_5006_ = l_Lean_PersistentArray_push___redArg(v_traces_4993_, v___x_5005_);
if (v_isShared_4996_ == 0)
{
lean_ctor_set(v___x_4995_, 0, v___x_5006_);
v___x_5008_ = v___x_4995_;
goto v_reusejp_5007_;
}
else
{
lean_object* v_reuseFailAlloc_5014_; 
v_reuseFailAlloc_5014_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5014_, 0, v___x_5006_);
lean_ctor_set_uint64(v_reuseFailAlloc_5014_, sizeof(void*)*1, v_tid_4992_);
v___x_5008_ = v_reuseFailAlloc_5014_;
goto v_reusejp_5007_;
}
v_reusejp_5007_:
{
lean_object* v___x_5010_; 
if (v_isShared_4991_ == 0)
{
lean_ctor_set(v___x_4990_, 4, v___x_5008_);
v___x_5010_ = v___x_4990_;
goto v_reusejp_5009_;
}
else
{
lean_object* v_reuseFailAlloc_5013_; 
v_reuseFailAlloc_5013_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5013_, 0, v_env_4980_);
lean_ctor_set(v_reuseFailAlloc_5013_, 1, v_nextMacroScope_4981_);
lean_ctor_set(v_reuseFailAlloc_5013_, 2, v_ngen_4982_);
lean_ctor_set(v_reuseFailAlloc_5013_, 3, v_auxDeclNGen_4983_);
lean_ctor_set(v_reuseFailAlloc_5013_, 4, v___x_5008_);
lean_ctor_set(v_reuseFailAlloc_5013_, 5, v_cache_4984_);
lean_ctor_set(v_reuseFailAlloc_5013_, 6, v_recordedDeps_4985_);
lean_ctor_set(v_reuseFailAlloc_5013_, 7, v_messages_4986_);
lean_ctor_set(v_reuseFailAlloc_5013_, 8, v_infoState_4987_);
lean_ctor_set(v_reuseFailAlloc_5013_, 9, v_snapshotTasks_4988_);
v___x_5010_ = v_reuseFailAlloc_5013_;
goto v_reusejp_5009_;
}
v_reusejp_5009_:
{
lean_object* v___x_5011_; uint8_t v_tag_5012_; 
v___x_5011_ = lean_st_ref_put(v___y_4973_, v___x_5010_);
v_tag_5012_ = 0;
struct lean_results_1 _res = {v___x_4997_, v_tag_5012_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg___boxed(lean_object* v_cls_5017_, lean_object* v_msg_5018_, lean_object* v___y_5019_, lean_object* v___y_5020_, lean_object* v___y_5021_, lean_object* v___y_5022_, lean_object* v___y_5023_){
_start:
{
lean_object* v_res_5024_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg(v_cls_5017_, v_msg_5018_, v___y_5019_, v___y_5020_, v___y_5021_, v___y_5022_);
v_res_5024_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5024_, 0, _res.v0);
}
lean_dec(v___y_5022_);
lean_dec_ref(v___y_5021_);
lean_dec(v___y_5020_);
lean_dec_ref(v___y_5019_);
return v_res_5024_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg(lean_object* v_upperBound_5025_, lean_object* v___x_5026_, lean_object* v_methods_5027_, lean_object* v_config_5028_, lean_object* v_a_5029_, lean_object* v_b_5030_, lean_object* v___y_5031_, lean_object* v___y_5032_, lean_object* v___y_5033_, lean_object* v___y_5034_, lean_object* v___y_5035_, lean_object* v___y_5036_, lean_object* v___y_5037_, lean_object* v___y_5038_, lean_object* v___y_5039_, lean_object* v___y_5040_, lean_object* v___y_5041_, lean_object* v___y_5042_){
_start:
{
lean_object* v___y_5045_; uint8_t v___x_5056_; 
v___x_5056_ = lean_nat_dec_lt(v_a_5029_, v_upperBound_5025_);
if (v___x_5056_ == 0)
{
uint8_t v_tag_5057_; 
lean_dec(v_a_5029_);
lean_dec_ref(v_config_5028_);
lean_dec_ref(v_methods_5027_);
v_tag_5057_ = 0;
struct lean_results_1 _res = {v_b_5030_, v_tag_5057_};
return _res;
}
else
{
lean_object* v_snd_5058_; lean_object* v___x_5060_; uint8_t v_isShared_5061_; uint8_t v_isSharedCheck_5122_; 
v_snd_5058_ = lean_ctor_get(v_b_5030_, 1);
v_isSharedCheck_5122_ = !lean_is_exclusive(v_b_5030_);
if (v_isSharedCheck_5122_ == 0)
{
lean_object* v_unused_5123_; 
v_unused_5123_ = lean_ctor_get(v_b_5030_, 0);
lean_dec(v_unused_5123_);
v___x_5060_ = v_b_5030_;
v_isShared_5061_ = v_isSharedCheck_5122_;
goto v_resetjp_5059_;
}
else
{
lean_inc(v_snd_5058_);
lean_dec(v_b_5030_);
v___x_5060_ = lean_box(0);
v_isShared_5061_ = v_isSharedCheck_5122_;
goto v_resetjp_5059_;
}
v_resetjp_5059_:
{
lean_object* v___x_5062_; lean_object* v___x_5063_; lean_object* v___x_5064_; lean_object* v___x_5065_; lean_object* v___x_5066_; lean_object* v_type_5067_; lean_object* v___x_5068_; lean_object* v___x_5069_; lean_object* v___x_5070_; lean_object* v___y_5071_; uint8_t v___y_5072_; 
v___x_5062_ = lean_box(0);
v___x_5063_ = lean_array_fget_borrowed(v___x_5026_, v_a_5029_);
v___x_5064_ = lean_st_ref_take(v___y_5031_);
v___x_5065_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1);
v___x_5066_ = lean_st_ref_put(v___y_5031_, v___x_5065_);
v_type_5067_ = lean_ctor_get(v___x_5063_, 1);
v___x_5068_ = lean_unsigned_to_nat(0u);
v___x_5069_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5069_, 0, v___x_5068_);
lean_ctor_set(v___x_5069_, 1, v___x_5064_);
lean_ctor_set(v___x_5069_, 2, v___x_5065_);
lean_inc_ref(v_type_5067_);
v___x_5070_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_DSimp_dsimp___boxed), 11, 1);
lean_closure_set(v___x_5070_, 0, v_type_5067_);
lean_inc_ref(v_config_5028_);
lean_inc_ref(v_methods_5027_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_DSimpM_run___redArg(v___x_5070_, v_methods_5027_, v_config_5028_, v___x_5069_, v___y_5037_, v___y_5038_, v___y_5039_, v___y_5040_, v___y_5041_, v___y_5042_);
v___y_5071_ = _res.v0;
v___y_5072_ = _res.v1;
}
if (v___y_5072_ == 0)
{
lean_object* v_snd_5073_; lean_object* v_fst_5074_; lean_object* v___x_5076_; uint8_t v_isShared_5077_; uint8_t v_isSharedCheck_5120_; 
v_snd_5073_ = lean_ctor_get(v___y_5071_, 1);
v_fst_5074_ = lean_ctor_get(v___y_5071_, 0);
v_isSharedCheck_5120_ = !lean_is_exclusive(v___y_5071_);
if (v_isSharedCheck_5120_ == 0)
{
v___x_5076_ = v___y_5071_;
v_isShared_5077_ = v_isSharedCheck_5120_;
goto v_resetjp_5075_;
}
else
{
lean_inc(v_snd_5073_);
lean_inc(v_fst_5074_);
lean_dec(v___y_5071_);
v___x_5076_ = lean_box(0);
v_isShared_5077_ = v_isSharedCheck_5120_;
goto v_resetjp_5075_;
}
v_resetjp_5075_:
{
lean_object* v_cache_5078_; lean_object* v___x_5079_; lean_object* v___y_5080_; uint8_t v___y_5081_; 
v_cache_5078_ = lean_ctor_get(v_snd_5073_, 1);
lean_inc_ref(v_cache_5078_);
lean_dec(v_snd_5073_);
v___x_5079_ = lean_st_ref_swap(v___y_5031_, v_cache_5078_);
lean_dec(v___x_5079_);
lean_inc(v___x_5063_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(v___x_5063_, v_fst_5074_);
v___y_5080_ = _res.v0;
v___y_5081_ = _res.v1;
}
lean_dec(v_fst_5074_);
if (v___y_5081_ == 0)
{
lean_object* v_type_5082_; lean_object* v_value_5083_; uint8_t v___x_5084_; 
v_type_5082_ = lean_ctor_get(v___y_5080_, 1);
v_value_5083_ = lean_ctor_get(v___y_5080_, 2);
v___x_5084_ = l_Lean_Expr_isFalse(v_type_5082_);
if (v___x_5084_ == 0)
{
lean_object* v___f_5085_; uint8_t v___x_5086_; 
lean_del_object(v___x_5076_);
lean_inc(v___y_5080_);
lean_inc(v_snd_5058_);
v___f_5085_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0___boxed), 17, 3);
lean_closure_set(v___f_5085_, 0, v_snd_5058_);
lean_closure_set(v___f_5085_, 1, v___y_5080_);
lean_closure_set(v___f_5085_, 2, v___x_5062_);
v___x_5086_ = lean_expr_eqv(v_type_5067_, v_type_5082_);
if (v___x_5086_ == 0)
{
lean_object* v_toCold_5087_; lean_object* v_options_5088_; lean_object* v_inheritedTraceOptions_5089_; uint8_t v_hasTrace_5090_; 
lean_inc_ref(v_type_5082_);
lean_dec(v___y_5080_);
lean_dec(v_snd_5058_);
v_toCold_5087_ = lean_ctor_get(v___y_5041_, 0);
v_options_5088_ = lean_ctor_get(v_toCold_5087_, 2);
v_inheritedTraceOptions_5089_ = lean_ctor_get(v_toCold_5087_, 11);
v_hasTrace_5090_ = lean_ctor_get_uint8(v_options_5088_, sizeof(void*)*1);
if (v_hasTrace_5090_ == 0)
{
lean_dec_ref(v_type_5082_);
lean_del_object(v___x_5060_);
goto v___jp_5091_;
}
else
{
lean_object* v___x_5094_; lean_object* v___x_5095_; uint8_t v___x_5096_; 
v___x_5094_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_5095_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_5096_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5089_, v_options_5088_, v___x_5095_);
if (v___x_5096_ == 0)
{
lean_dec_ref(v_type_5082_);
lean_del_object(v___x_5060_);
goto v___jp_5091_;
}
else
{
lean_object* v___x_5097_; lean_object* v___x_5098_; lean_object* v___x_5100_; 
lean_inc_ref(v_type_5067_);
v___x_5097_ = l_Lean_MessageData_ofExpr(v_type_5067_);
v___x_5098_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
if (v_isShared_5061_ == 0)
{
lean_ctor_set_tag(v___x_5060_, 8);
lean_ctor_set(v___x_5060_, 1, v___x_5098_);
lean_ctor_set(v___x_5060_, 0, v___x_5097_);
v___x_5100_ = v___x_5060_;
goto v_reusejp_5099_;
}
else
{
lean_object* v_reuseFailAlloc_5107_; 
v_reuseFailAlloc_5107_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5107_, 0, v___x_5097_);
lean_ctor_set(v_reuseFailAlloc_5107_, 1, v___x_5098_);
v___x_5100_ = v_reuseFailAlloc_5107_;
goto v_reusejp_5099_;
}
v_reusejp_5099_:
{
lean_object* v___x_5101_; lean_object* v___x_5102_; lean_object* v___y_5103_; uint8_t v___y_5104_; 
v___x_5101_ = l_Lean_MessageData_ofExpr(v_type_5082_);
v___x_5102_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5102_, 0, v___x_5100_);
lean_ctor_set(v___x_5102_, 1, v___x_5101_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg(v___x_5094_, v___x_5102_, v___y_5039_, v___y_5040_, v___y_5041_, v___y_5042_);
v___y_5103_ = _res.v0;
v___y_5104_ = _res.v1;
}
if (v___y_5104_ == 0)
{
lean_object* v___x_5105_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(v___x_5056_, v___f_5085_, v___y_5103_, v___y_5031_, v___y_5032_, v___y_5033_, v___y_5034_, v___y_5035_, v___y_5036_, v___y_5037_, v___y_5038_, v___y_5039_, v___y_5040_, v___y_5041_, v___y_5042_);
v___x_5105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5105_, 0, _res.v0);
}
v___y_5045_ = v___x_5105_;
goto v___jp_5044_;
}
else
{
uint8_t v_tag_5106_; 
lean_dec_ref(v___f_5085_);
lean_dec(v_a_5029_);
lean_dec_ref(v_config_5028_);
lean_dec_ref(v_methods_5027_);
v_tag_5106_ = 1;
struct lean_results_1 _res = {v___y_5103_, v_tag_5106_};
return _res;
}
}
}
}
v___jp_5091_:
{
lean_object* v___x_5092_; lean_object* v___x_5093_; 
v___x_5092_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(v___x_5056_, v___f_5085_, v___x_5092_, v___y_5031_, v___y_5032_, v___y_5033_, v___y_5034_, v___y_5035_, v___y_5036_, v___y_5037_, v___y_5038_, v___y_5039_, v___y_5040_, v___y_5041_, v___y_5042_);
v___x_5093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5093_, 0, _res.v0);
}
v___y_5045_ = v___x_5093_;
goto v___jp_5044_;
}
}
else
{
lean_object* v___x_5108_; lean_object* v___x_5109_; 
lean_dec_ref(v___f_5085_);
lean_del_object(v___x_5060_);
v___x_5108_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0(v_snd_5058_, v___y_5080_, v___x_5062_, v___x_5108_, v___y_5031_, v___y_5032_, v___y_5033_, v___y_5034_, v___y_5035_, v___y_5036_, v___y_5037_, v___y_5038_, v___y_5039_, v___y_5040_, v___y_5041_, v___y_5042_);
v___x_5109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5109_, 0, _res.v0);
}
v___y_5045_ = v___x_5109_;
goto v___jp_5044_;
}
}
else
{
lean_object* v___y_5110_; uint8_t v___y_5111_; 
lean_inc_ref(v_value_5083_);
lean_dec(v___y_5080_);
lean_del_object(v___x_5060_);
lean_dec(v_a_5029_);
lean_dec_ref(v_config_5028_);
lean_dec_ref(v_methods_5027_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_5083_, v___y_5033_, v___y_5034_, v___y_5035_, v___y_5036_, v___y_5037_, v___y_5038_, v___y_5039_, v___y_5040_, v___y_5041_, v___y_5042_);
v___y_5110_ = _res.v0;
v___y_5111_ = _res.v1;
}
if (v___y_5111_ == 0)
{
lean_object* v___x_5112_; lean_object* v___x_5113_; lean_object* v___x_5115_; 
lean_dec(v___y_5110_);
v___x_5112_ = lean_box(v___x_5056_);
v___x_5113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5113_, 0, v___x_5112_);
if (v_isShared_5077_ == 0)
{
lean_ctor_set(v___x_5076_, 1, v_snd_5058_);
lean_ctor_set(v___x_5076_, 0, v___x_5113_);
v___x_5115_ = v___x_5076_;
goto v_reusejp_5114_;
}
else
{
lean_object* v_reuseFailAlloc_5117_; 
v_reuseFailAlloc_5117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5117_, 0, v___x_5113_);
lean_ctor_set(v_reuseFailAlloc_5117_, 1, v_snd_5058_);
v___x_5115_ = v_reuseFailAlloc_5117_;
goto v_reusejp_5114_;
}
v_reusejp_5114_:
{
uint8_t v_tag_5116_; 
v_tag_5116_ = 0;
struct lean_results_1 _res = {v___x_5115_, v_tag_5116_};
return _res;
}
}
else
{
uint8_t v_tag_5118_; 
lean_del_object(v___x_5076_);
lean_dec(v_snd_5058_);
v_tag_5118_ = 1;
struct lean_results_1 _res = {v___y_5110_, v_tag_5118_};
return _res;
}
}
}
else
{
uint8_t v_tag_5119_; 
lean_del_object(v___x_5076_);
lean_del_object(v___x_5060_);
lean_dec(v_snd_5058_);
lean_dec(v_a_5029_);
lean_dec_ref(v_config_5028_);
lean_dec_ref(v_methods_5027_);
v_tag_5119_ = 1;
struct lean_results_1 _res = {v___y_5080_, v_tag_5119_};
return _res;
}
}
}
else
{
uint8_t v_tag_5121_; 
lean_del_object(v___x_5060_);
lean_dec(v_snd_5058_);
lean_dec(v_a_5029_);
lean_dec_ref(v_config_5028_);
lean_dec_ref(v_methods_5027_);
v_tag_5121_ = 1;
struct lean_results_1 _res = {v___y_5071_, v_tag_5121_};
return _res;
}
}
}
v___jp_5044_:
{
if (lean_ptr_tag(v___y_5045_) == 0)
{
lean_object* v_a_5046_; 
v_a_5046_ = lean_ctor_get(v___y_5045_, 0);
lean_inc(v_a_5046_);
lean_dec_ref_known(v___y_5045_, 1);
if (lean_obj_tag(v_a_5046_) == 0)
{
lean_object* v_a_5047_; uint8_t v_tag_5048_; 
lean_dec(v_a_5029_);
lean_dec_ref(v_config_5028_);
lean_dec_ref(v_methods_5027_);
v_a_5047_ = lean_ctor_get(v_a_5046_, 0);
lean_inc(v_a_5047_);
lean_dec_ref_known(v_a_5046_, 1);
v_tag_5048_ = 0;
struct lean_results_1 _res = {v_a_5047_, v_tag_5048_};
return _res;
}
else
{
lean_object* v_a_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; 
v_a_5049_ = lean_ctor_get(v_a_5046_, 0);
lean_inc(v_a_5049_);
lean_dec_ref_known(v_a_5046_, 1);
v___x_5050_ = lean_unsigned_to_nat(1u);
v___x_5051_ = lean_nat_add(v_a_5029_, v___x_5050_);
lean_dec(v_a_5029_);
v_a_5029_ = v___x_5051_;
v_b_5030_ = v_a_5049_;
goto _start;
}
}
else
{
lean_object* v_a_5054_; uint8_t v_tag_5055_; 
lean_dec(v_a_5029_);
lean_dec_ref(v_config_5028_);
lean_dec_ref(v_methods_5027_);
v_a_5054_ = lean_ctor_get(v___y_5045_, 0);
lean_inc(v_a_5054_);
lean_dec_ref_known(v___y_5045_, 1);
v_tag_5055_ = 1;
struct lean_results_1 _res = {v_a_5054_, v_tag_5055_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_5124_ = _args[0];
lean_object* v___x_5125_ = _args[1];
lean_object* v_methods_5126_ = _args[2];
lean_object* v_config_5127_ = _args[3];
lean_object* v_a_5128_ = _args[4];
lean_object* v_b_5129_ = _args[5];
lean_object* v___y_5130_ = _args[6];
lean_object* v___y_5131_ = _args[7];
lean_object* v___y_5132_ = _args[8];
lean_object* v___y_5133_ = _args[9];
lean_object* v___y_5134_ = _args[10];
lean_object* v___y_5135_ = _args[11];
lean_object* v___y_5136_ = _args[12];
lean_object* v___y_5137_ = _args[13];
lean_object* v___y_5138_ = _args[14];
lean_object* v___y_5139_ = _args[15];
lean_object* v___y_5140_ = _args[16];
lean_object* v___y_5141_ = _args[17];
lean_object* v___y_5142_ = _args[18];
_start:
{
lean_object* v_res_5143_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg(v_upperBound_5124_, v___x_5125_, v_methods_5126_, v_config_5127_, v_a_5128_, v_b_5129_, v___y_5130_, v___y_5131_, v___y_5132_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_, v___y_5137_, v___y_5138_, v___y_5139_, v___y_5140_, v___y_5141_);
v_res_5143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5143_, 0, _res.v0);
}
lean_dec(v___y_5141_);
lean_dec_ref(v___y_5140_);
lean_dec(v___y_5139_);
lean_dec_ref(v___y_5138_);
lean_dec(v___y_5137_);
lean_dec_ref(v___y_5136_);
lean_dec(v___y_5135_);
lean_dec_ref(v___y_5134_);
lean_dec(v___y_5133_);
lean_dec(v___y_5132_);
lean_dec_ref(v___y_5131_);
lean_dec(v___y_5130_);
lean_dec_ref(v___x_5125_);
lean_dec(v_upperBound_5124_);
return v_res_5143_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go(lean_object* v_methods_5144_, lean_object* v_config_5145_, lean_object* v_a_5146_, lean_object* v_a_5147_, lean_object* v_a_5148_, lean_object* v_a_5149_, lean_object* v_a_5150_, lean_object* v_a_5151_, lean_object* v_a_5152_, lean_object* v_a_5153_, lean_object* v_a_5154_, lean_object* v_a_5155_, lean_object* v_a_5156_, lean_object* v_a_5157_){
_start:
{
lean_object* v___x_5159_; lean_object* v_hypotheses_5160_; lean_object* v___x_5161_; lean_object* v_newHyps_5162_; lean_object* v___x_5163_; lean_object* v___x_5164_; lean_object* v___x_5165_; lean_object* v___y_5166_; uint8_t v___y_5167_; 
v___x_5159_ = lean_st_ref_get(v_a_5148_);
v_hypotheses_5160_ = lean_ctor_get(v___x_5159_, 3);
lean_inc_ref(v_hypotheses_5160_);
lean_dec(v___x_5159_);
v___x_5161_ = lean_array_get_size(v_hypotheses_5160_);
v_newHyps_5162_ = lean_mk_empty_array_with_capacity(v___x_5161_);
v___x_5163_ = lean_unsigned_to_nat(0u);
v___x_5164_ = lean_box(0);
v___x_5165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5165_, 0, v___x_5164_);
lean_ctor_set(v___x_5165_, 1, v_newHyps_5162_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg(v___x_5161_, v_hypotheses_5160_, v_methods_5144_, v_config_5145_, v___x_5163_, v___x_5165_, v_a_5146_, v_a_5147_, v_a_5148_, v_a_5149_, v_a_5150_, v_a_5151_, v_a_5152_, v_a_5153_, v_a_5154_, v_a_5155_, v_a_5156_, v_a_5157_);
v___y_5166_ = _res.v0;
v___y_5167_ = _res.v1;
}
lean_dec_ref(v_hypotheses_5160_);
if (v___y_5167_ == 0)
{
lean_object* v_fst_5168_; 
v_fst_5168_ = lean_ctor_get(v___y_5166_, 0);
if (!lean_is_scalar(v_fst_5168_))
{
lean_object* v_val_5188_; uint8_t v_tag_5189_; 
lean_inc_ref(v_fst_5168_);
lean_dec(v___y_5166_);
v_val_5188_ = lean_ctor_get(v_fst_5168_, 0);
lean_inc(v_val_5188_);
lean_dec_ref_known(v_fst_5168_, 1);
v_tag_5189_ = 0;
struct lean_results_1 _res = {v_val_5188_, v_tag_5189_};
return _res;
}
else
{
lean_object* v_snd_5169_; lean_object* v___x_5170_; lean_object* v_caches_5171_; lean_object* v_typeAnalysis_5172_; lean_object* v_target_5173_; uint8_t v_didChange_5174_; lean_object* v_eprBvProblem_5175_; lean_object* v___x_5177_; uint8_t v_isShared_5178_; uint8_t v_isSharedCheck_5186_; 
v_snd_5169_ = lean_ctor_get(v___y_5166_, 1);
lean_inc(v_snd_5169_);
lean_dec(v___y_5166_);
v___x_5170_ = lean_st_ref_take(v_a_5148_);
v_caches_5171_ = lean_ctor_get(v___x_5170_, 0);
v_typeAnalysis_5172_ = lean_ctor_get(v___x_5170_, 1);
v_target_5173_ = lean_ctor_get(v___x_5170_, 2);
v_didChange_5174_ = lean_ctor_get_uint8(v___x_5170_, sizeof(void*)*5);
v_eprBvProblem_5175_ = lean_ctor_get(v___x_5170_, 4);
v_isSharedCheck_5186_ = !lean_is_exclusive(v___x_5170_);
if (v_isSharedCheck_5186_ == 0)
{
lean_object* v_unused_5187_; 
v_unused_5187_ = lean_ctor_get(v___x_5170_, 3);
lean_dec(v_unused_5187_);
v___x_5177_ = v___x_5170_;
v_isShared_5178_ = v_isSharedCheck_5186_;
goto v_resetjp_5176_;
}
else
{
lean_inc(v_eprBvProblem_5175_);
lean_inc(v_target_5173_);
lean_inc(v_typeAnalysis_5172_);
lean_inc(v_caches_5171_);
lean_dec(v___x_5170_);
v___x_5177_ = lean_box(0);
v_isShared_5178_ = v_isSharedCheck_5186_;
goto v_resetjp_5176_;
}
v_resetjp_5176_:
{
lean_object* v___x_5180_; 
if (v_isShared_5178_ == 0)
{
lean_ctor_set(v___x_5177_, 3, v_snd_5169_);
v___x_5180_ = v___x_5177_;
goto v_reusejp_5179_;
}
else
{
lean_object* v_reuseFailAlloc_5185_; 
v_reuseFailAlloc_5185_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_5185_, 0, v_caches_5171_);
lean_ctor_set(v_reuseFailAlloc_5185_, 1, v_typeAnalysis_5172_);
lean_ctor_set(v_reuseFailAlloc_5185_, 2, v_target_5173_);
lean_ctor_set(v_reuseFailAlloc_5185_, 3, v_snd_5169_);
lean_ctor_set(v_reuseFailAlloc_5185_, 4, v_eprBvProblem_5175_);
lean_ctor_set_uint8(v_reuseFailAlloc_5185_, sizeof(void*)*5, v_didChange_5174_);
v___x_5180_ = v_reuseFailAlloc_5185_;
goto v_reusejp_5179_;
}
v_reusejp_5179_:
{
lean_object* v___x_5181_; uint8_t v___x_5182_; uint8_t v_tag_5183_; lean_object* v___x_5184_; 
v___x_5181_ = lean_st_ref_put(v_a_5148_, v___x_5180_);
v___x_5182_ = 0;
v_tag_5183_ = 0;
v___x_5184_ = lean_box(v___x_5182_);
struct lean_results_1 _res = {v___x_5184_, v_tag_5183_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_5190_; 
v_tag_5190_ = 1;
struct lean_results_1 _res = {v___y_5166_, v_tag_5190_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go___boxed(lean_object* v_methods_5191_, lean_object* v_config_5192_, lean_object* v_a_5193_, lean_object* v_a_5194_, lean_object* v_a_5195_, lean_object* v_a_5196_, lean_object* v_a_5197_, lean_object* v_a_5198_, lean_object* v_a_5199_, lean_object* v_a_5200_, lean_object* v_a_5201_, lean_object* v_a_5202_, lean_object* v_a_5203_, lean_object* v_a_5204_, lean_object* v_a_5205_){
_start:
{
lean_object* v_res_5206_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go(v_methods_5191_, v_config_5192_, v_a_5193_, v_a_5194_, v_a_5195_, v_a_5196_, v_a_5197_, v_a_5198_, v_a_5199_, v_a_5200_, v_a_5201_, v_a_5202_, v_a_5203_, v_a_5204_);
v_res_5206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5206_, 0, _res.v0);
}
lean_dec(v_a_5204_);
lean_dec_ref(v_a_5203_);
lean_dec(v_a_5202_);
lean_dec_ref(v_a_5201_);
lean_dec(v_a_5200_);
lean_dec_ref(v_a_5199_);
lean_dec(v_a_5198_);
lean_dec_ref(v_a_5197_);
lean_dec(v_a_5196_);
lean_dec(v_a_5195_);
lean_dec_ref(v_a_5194_);
lean_dec(v_a_5193_);
return v_res_5206_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0(lean_object* v_cls_5207_, lean_object* v_msg_5208_, lean_object* v___y_5209_, lean_object* v___y_5210_, lean_object* v___y_5211_, lean_object* v___y_5212_, lean_object* v___y_5213_, lean_object* v___y_5214_, lean_object* v___y_5215_, lean_object* v___y_5216_, lean_object* v___y_5217_, lean_object* v___y_5218_, lean_object* v___y_5219_, lean_object* v___y_5220_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg(v_cls_5207_, v_msg_5208_, v___y_5217_, v___y_5218_, v___y_5219_, v___y_5220_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___boxed(lean_object* v_cls_5224_, lean_object* v_msg_5225_, lean_object* v___y_5226_, lean_object* v___y_5227_, lean_object* v___y_5228_, lean_object* v___y_5229_, lean_object* v___y_5230_, lean_object* v___y_5231_, lean_object* v___y_5232_, lean_object* v___y_5233_, lean_object* v___y_5234_, lean_object* v___y_5235_, lean_object* v___y_5236_, lean_object* v___y_5237_, lean_object* v___y_5238_){
_start:
{
lean_object* v_res_5239_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0(v_cls_5224_, v_msg_5225_, v___y_5226_, v___y_5227_, v___y_5228_, v___y_5229_, v___y_5230_, v___y_5231_, v___y_5232_, v___y_5233_, v___y_5234_, v___y_5235_, v___y_5236_, v___y_5237_);
v_res_5239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5239_, 0, _res.v0);
}
lean_dec(v___y_5237_);
lean_dec_ref(v___y_5236_);
lean_dec(v___y_5235_);
lean_dec_ref(v___y_5234_);
lean_dec(v___y_5233_);
lean_dec_ref(v___y_5232_);
lean_dec(v___y_5231_);
lean_dec_ref(v___y_5230_);
lean_dec(v___y_5229_);
lean_dec(v___y_5228_);
lean_dec_ref(v___y_5227_);
lean_dec(v___y_5226_);
return v_res_5239_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1(lean_object* v_upperBound_5240_, lean_object* v___x_5241_, lean_object* v_methods_5242_, lean_object* v_config_5243_, lean_object* v_inst_5244_, lean_object* v_R_5245_, lean_object* v_a_5246_, lean_object* v_b_5247_, lean_object* v_c_5248_, lean_object* v___y_5249_, lean_object* v___y_5250_, lean_object* v___y_5251_, lean_object* v___y_5252_, lean_object* v___y_5253_, lean_object* v___y_5254_, lean_object* v___y_5255_, lean_object* v___y_5256_, lean_object* v___y_5257_, lean_object* v___y_5258_, lean_object* v___y_5259_, lean_object* v___y_5260_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg(v_upperBound_5240_, v___x_5241_, v_methods_5242_, v_config_5243_, v_a_5246_, v_b_5247_, v___y_5249_, v___y_5250_, v___y_5251_, v___y_5252_, v___y_5253_, v___y_5254_, v___y_5255_, v___y_5256_, v___y_5257_, v___y_5258_, v___y_5259_, v___y_5260_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_5264_ = _args[0];
lean_object* v___x_5265_ = _args[1];
lean_object* v_methods_5266_ = _args[2];
lean_object* v_config_5267_ = _args[3];
lean_object* v_inst_5268_ = _args[4];
lean_object* v_R_5269_ = _args[5];
lean_object* v_a_5270_ = _args[6];
lean_object* v_b_5271_ = _args[7];
lean_object* v_c_5272_ = _args[8];
lean_object* v___y_5273_ = _args[9];
lean_object* v___y_5274_ = _args[10];
lean_object* v___y_5275_ = _args[11];
lean_object* v___y_5276_ = _args[12];
lean_object* v___y_5277_ = _args[13];
lean_object* v___y_5278_ = _args[14];
lean_object* v___y_5279_ = _args[15];
lean_object* v___y_5280_ = _args[16];
lean_object* v___y_5281_ = _args[17];
lean_object* v___y_5282_ = _args[18];
lean_object* v___y_5283_ = _args[19];
lean_object* v___y_5284_ = _args[20];
lean_object* v___y_5285_ = _args[21];
_start:
{
lean_object* v_res_5286_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1(v_upperBound_5264_, v___x_5265_, v_methods_5266_, v_config_5267_, v_inst_5268_, v_R_5269_, v_a_5270_, v_b_5271_, v_c_5272_, v___y_5273_, v___y_5274_, v___y_5275_, v___y_5276_, v___y_5277_, v___y_5278_, v___y_5279_, v___y_5280_, v___y_5281_, v___y_5282_, v___y_5283_, v___y_5284_);
v_res_5286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5286_, 0, _res.v0);
}
lean_dec(v___y_5284_);
lean_dec_ref(v___y_5283_);
lean_dec(v___y_5282_);
lean_dec_ref(v___y_5281_);
lean_dec(v___y_5280_);
lean_dec_ref(v___y_5279_);
lean_dec(v___y_5278_);
lean_dec_ref(v___y_5277_);
lean_dec(v___y_5276_);
lean_dec(v___y_5275_);
lean_dec_ref(v___y_5274_);
lean_dec(v___y_5273_);
lean_dec_ref(v___x_5265_);
lean_dec(v_upperBound_5264_);
return v_res_5286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps(lean_object* v_methods_5287_, lean_object* v_config_5288_, lean_object* v_a_5289_, lean_object* v_a_5290_, lean_object* v_a_5291_, lean_object* v_a_5292_, lean_object* v_a_5293_, lean_object* v_a_5294_, lean_object* v_a_5295_, lean_object* v_a_5296_, lean_object* v_a_5297_, lean_object* v_a_5298_, lean_object* v_a_5299_){
_start:
{
lean_object* v___x_5301_; lean_object* v___x_5302_; lean_object* v___y_5303_; uint8_t v___y_5304_; 
v___x_5301_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1);
v___x_5302_ = lean_st_mk_ref(v___x_5301_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go(v_methods_5287_, v_config_5288_, v___x_5302_, v_a_5289_, v_a_5290_, v_a_5291_, v_a_5292_, v_a_5293_, v_a_5294_, v_a_5295_, v_a_5296_, v_a_5297_, v_a_5298_, v_a_5299_);
v___y_5303_ = _res.v0;
v___y_5304_ = _res.v1;
}
if (v___y_5304_ == 0)
{
lean_object* v___x_5305_; uint8_t v_tag_5306_; 
v___x_5305_ = lean_st_ref_get(v___x_5302_);
lean_dec(v___x_5302_);
lean_dec(v___x_5305_);
v_tag_5306_ = 0;
struct lean_results_1 _res = {v___y_5303_, v_tag_5306_};
return _res;
}
else
{
lean_dec(v___x_5302_);
struct lean_results_1 _res = {v___y_5303_, v___y_5304_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps___boxed(lean_object* v_methods_5307_, lean_object* v_config_5308_, lean_object* v_a_5309_, lean_object* v_a_5310_, lean_object* v_a_5311_, lean_object* v_a_5312_, lean_object* v_a_5313_, lean_object* v_a_5314_, lean_object* v_a_5315_, lean_object* v_a_5316_, lean_object* v_a_5317_, lean_object* v_a_5318_, lean_object* v_a_5319_, lean_object* v_a_5320_){
_start:
{
lean_object* v_res_5321_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps(v_methods_5307_, v_config_5308_, v_a_5309_, v_a_5310_, v_a_5311_, v_a_5312_, v_a_5313_, v_a_5314_, v_a_5315_, v_a_5316_, v_a_5317_, v_a_5318_, v_a_5319_);
v_res_5321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5321_, 0, _res.v0);
}
lean_dec(v_a_5319_);
lean_dec_ref(v_a_5318_);
lean_dec(v_a_5317_);
lean_dec_ref(v_a_5316_);
lean_dec(v_a_5315_);
lean_dec_ref(v_a_5314_);
lean_dec(v_a_5313_);
lean_dec_ref(v_a_5312_);
lean_dec(v_a_5311_);
lean_dec(v_a_5310_);
lean_dec_ref(v_a_5309_);
return v_res_5321_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1(void){
_start:
{
lean_object* v___x_5323_; lean_object* v___x_5324_; 
v___x_5323_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__0));
v___x_5324_ = l_Lean_stringToMessageData(v___x_5323_);
return v___x_5324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0(lean_object* v_name_5325_, lean_object* v_x_5326_, lean_object* v___y_5327_, lean_object* v___y_5328_, lean_object* v___y_5329_, lean_object* v___y_5330_, lean_object* v___y_5331_, lean_object* v___y_5332_, lean_object* v___y_5333_, lean_object* v___y_5334_, lean_object* v___y_5335_, lean_object* v___y_5336_, lean_object* v___y_5337_){
_start:
{
lean_object* v___x_5339_; lean_object* v___x_5340_; lean_object* v___x_5341_; uint8_t v_tag_5342_; 
v___x_5339_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1);
v___x_5340_ = l_Lean_MessageData_ofName(v_name_5325_);
v___x_5341_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5341_, 0, v___x_5339_);
lean_ctor_set(v___x_5341_, 1, v___x_5340_);
v_tag_5342_ = 0;
struct lean_results_1 _res = {v___x_5341_, v_tag_5342_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___boxed(lean_object* v_name_5343_, lean_object* v_x_5344_, lean_object* v___y_5345_, lean_object* v___y_5346_, lean_object* v___y_5347_, lean_object* v___y_5348_, lean_object* v___y_5349_, lean_object* v___y_5350_, lean_object* v___y_5351_, lean_object* v___y_5352_, lean_object* v___y_5353_, lean_object* v___y_5354_, lean_object* v___y_5355_, lean_object* v___y_5356_){
_start:
{
lean_object* v_res_5357_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0(v_name_5343_, v_x_5344_, v___y_5345_, v___y_5346_, v___y_5347_, v___y_5348_, v___y_5349_, v___y_5350_, v___y_5351_, v___y_5352_, v___y_5353_, v___y_5354_, v___y_5355_);
v_res_5357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5357_, 0, _res.v0);
}
lean_dec(v___y_5355_);
lean_dec_ref(v___y_5354_);
lean_dec(v___y_5353_);
lean_dec_ref(v___y_5352_);
lean_dec(v___y_5351_);
lean_dec_ref(v___y_5350_);
lean_dec(v___y_5349_);
lean_dec_ref(v___y_5348_);
lean_dec(v___y_5347_);
lean_dec(v___y_5346_);
lean_dec_ref(v___y_5345_);
lean_dec_ref(v_x_5344_);
return v_res_5357_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__0(void){
_start:
{
lean_object* v___x_5358_; 
v___x_5358_ = l_instMonadExceptOfEIO___redArg();
return v___x_5358_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__1(void){
_start:
{
lean_object* v___x_5359_; lean_object* v___x_5360_; 
v___x_5359_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__0);
v___x_5360_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_5359_);
return v___x_5360_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__2(void){
_start:
{
lean_object* v___x_5361_; lean_object* v___x_5362_; 
v___x_5361_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__1);
v___x_5362_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5361_);
return v___x_5362_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__3(void){
_start:
{
lean_object* v___x_5363_; lean_object* v___x_5364_; 
v___x_5363_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__2);
v___x_5364_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_5363_);
return v___x_5364_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__4(void){
_start:
{
lean_object* v___x_5365_; lean_object* v___x_5366_; 
v___x_5365_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__3);
v___x_5366_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5365_);
return v___x_5366_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__5(void){
_start:
{
lean_object* v___x_5367_; lean_object* v___x_5368_; 
v___x_5367_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__4);
v___x_5368_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_5367_);
return v___x_5368_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__6(void){
_start:
{
lean_object* v___x_5369_; lean_object* v___x_5370_; 
v___x_5369_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__5, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__5);
v___x_5370_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5369_);
return v___x_5370_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__7(void){
_start:
{
lean_object* v___x_5371_; lean_object* v___x_5372_; 
v___x_5371_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__6, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__6);
v___x_5372_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_5371_);
return v___x_5372_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__8(void){
_start:
{
lean_object* v___x_5373_; lean_object* v___x_5374_; 
v___x_5373_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__7, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__7);
v___x_5374_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5373_);
return v___x_5374_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__9(void){
_start:
{
lean_object* v___x_5375_; lean_object* v___x_5376_; 
v___x_5375_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__8, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__8);
v___x_5376_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5375_);
return v___x_5376_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__10(void){
_start:
{
lean_object* v___x_5377_; lean_object* v___x_5378_; 
v___x_5377_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__9, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__9_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__9);
v___x_5378_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_5377_);
return v___x_5378_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__11(void){
_start:
{
lean_object* v___x_5379_; lean_object* v___x_5380_; 
v___x_5379_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__10);
v___x_5380_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5379_);
return v___x_5380_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run(lean_object* v_pass_5382_, lean_object* v_a_5383_, lean_object* v_a_5384_, lean_object* v_a_5385_, lean_object* v_a_5386_, lean_object* v_a_5387_, lean_object* v_a_5388_, lean_object* v_a_5389_, lean_object* v_a_5390_, lean_object* v_a_5391_, lean_object* v_a_5392_, lean_object* v_a_5393_){
_start:
{
lean_object* v___x_5395_; lean_object* v_toApplicative_5396_; lean_object* v_toFunctor_5397_; lean_object* v_toSeq_5398_; lean_object* v_toSeqLeft_5399_; lean_object* v_toSeqRight_5400_; lean_object* v___f_5401_; lean_object* v___f_5402_; lean_object* v___f_5403_; lean_object* v___f_5404_; lean_object* v___x_5405_; lean_object* v___f_5406_; lean_object* v___f_5407_; lean_object* v___f_5408_; lean_object* v___x_5409_; lean_object* v___x_5410_; lean_object* v___x_5411_; lean_object* v_toApplicative_5412_; lean_object* v___x_5414_; uint8_t v_isShared_5415_; uint8_t v_isSharedCheck_5549_; 
v___x_5395_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_5396_ = lean_ctor_get(v___x_5395_, 0);
v_toFunctor_5397_ = lean_ctor_get(v_toApplicative_5396_, 0);
v_toSeq_5398_ = lean_ctor_get(v_toApplicative_5396_, 2);
v_toSeqLeft_5399_ = lean_ctor_get(v_toApplicative_5396_, 3);
v_toSeqRight_5400_ = lean_ctor_get(v_toApplicative_5396_, 4);
v___f_5401_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_5402_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_5397_, 2);
v___f_5403_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5403_, 0, v_toFunctor_5397_);
v___f_5404_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5404_, 0, v_toFunctor_5397_);
v___x_5405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5405_, 0, v___f_5403_);
lean_ctor_set(v___x_5405_, 1, v___f_5404_);
lean_inc(v_toSeqRight_5400_);
v___f_5406_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5406_, 0, v_toSeqRight_5400_);
lean_inc(v_toSeqLeft_5399_);
v___f_5407_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5407_, 0, v_toSeqLeft_5399_);
lean_inc(v_toSeq_5398_);
v___f_5408_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5408_, 0, v_toSeq_5398_);
v___x_5409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5409_, 0, v___x_5405_);
lean_ctor_set(v___x_5409_, 1, v___f_5401_);
lean_ctor_set(v___x_5409_, 2, v___f_5408_);
lean_ctor_set(v___x_5409_, 3, v___f_5407_);
lean_ctor_set(v___x_5409_, 4, v___f_5406_);
v___x_5410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5410_, 0, v___x_5409_);
lean_ctor_set(v___x_5410_, 1, v___f_5402_);
v___x_5411_ = l_StateRefT_x27_instMonad___redArg(v___x_5410_);
v_toApplicative_5412_ = lean_ctor_get(v___x_5411_, 0);
v_isSharedCheck_5549_ = !lean_is_exclusive(v___x_5411_);
if (v_isSharedCheck_5549_ == 0)
{
lean_object* v_unused_5550_; 
v_unused_5550_ = lean_ctor_get(v___x_5411_, 1);
lean_dec(v_unused_5550_);
v___x_5414_ = v___x_5411_;
v_isShared_5415_ = v_isSharedCheck_5549_;
goto v_resetjp_5413_;
}
else
{
lean_inc(v_toApplicative_5412_);
lean_dec(v___x_5411_);
v___x_5414_ = lean_box(0);
v_isShared_5415_ = v_isSharedCheck_5549_;
goto v_resetjp_5413_;
}
v_resetjp_5413_:
{
lean_object* v_toFunctor_5416_; lean_object* v_toSeq_5417_; lean_object* v_toSeqLeft_5418_; lean_object* v_toSeqRight_5419_; lean_object* v___x_5421_; uint8_t v_isShared_5422_; uint8_t v_isSharedCheck_5547_; 
v_toFunctor_5416_ = lean_ctor_get(v_toApplicative_5412_, 0);
v_toSeq_5417_ = lean_ctor_get(v_toApplicative_5412_, 2);
v_toSeqLeft_5418_ = lean_ctor_get(v_toApplicative_5412_, 3);
v_toSeqRight_5419_ = lean_ctor_get(v_toApplicative_5412_, 4);
v_isSharedCheck_5547_ = !lean_is_exclusive(v_toApplicative_5412_);
if (v_isSharedCheck_5547_ == 0)
{
lean_object* v_unused_5548_; 
v_unused_5548_ = lean_ctor_get(v_toApplicative_5412_, 1);
lean_dec(v_unused_5548_);
v___x_5421_ = v_toApplicative_5412_;
v_isShared_5422_ = v_isSharedCheck_5547_;
goto v_resetjp_5420_;
}
else
{
lean_inc(v_toSeqRight_5419_);
lean_inc(v_toSeqLeft_5418_);
lean_inc(v_toSeq_5417_);
lean_inc(v_toFunctor_5416_);
lean_dec(v_toApplicative_5412_);
v___x_5421_ = lean_box(0);
v_isShared_5422_ = v_isSharedCheck_5547_;
goto v_resetjp_5420_;
}
v_resetjp_5420_:
{
lean_object* v___f_5423_; lean_object* v___f_5424_; lean_object* v___f_5425_; lean_object* v___f_5426_; lean_object* v___x_5427_; lean_object* v___f_5428_; lean_object* v___f_5429_; lean_object* v___f_5430_; lean_object* v___x_5432_; 
v___f_5423_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_5424_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_5416_);
v___f_5425_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5425_, 0, v_toFunctor_5416_);
v___f_5426_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5426_, 0, v_toFunctor_5416_);
v___x_5427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5427_, 0, v___f_5425_);
lean_ctor_set(v___x_5427_, 1, v___f_5426_);
v___f_5428_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5428_, 0, v_toSeqRight_5419_);
v___f_5429_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5429_, 0, v_toSeqLeft_5418_);
v___f_5430_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5430_, 0, v_toSeq_5417_);
if (v_isShared_5422_ == 0)
{
lean_ctor_set(v___x_5421_, 4, v___f_5428_);
lean_ctor_set(v___x_5421_, 3, v___f_5429_);
lean_ctor_set(v___x_5421_, 2, v___f_5430_);
lean_ctor_set(v___x_5421_, 1, v___f_5423_);
lean_ctor_set(v___x_5421_, 0, v___x_5427_);
v___x_5432_ = v___x_5421_;
goto v_reusejp_5431_;
}
else
{
lean_object* v_reuseFailAlloc_5546_; 
v_reuseFailAlloc_5546_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5546_, 0, v___x_5427_);
lean_ctor_set(v_reuseFailAlloc_5546_, 1, v___f_5423_);
lean_ctor_set(v_reuseFailAlloc_5546_, 2, v___f_5430_);
lean_ctor_set(v_reuseFailAlloc_5546_, 3, v___f_5429_);
lean_ctor_set(v_reuseFailAlloc_5546_, 4, v___f_5428_);
v___x_5432_ = v_reuseFailAlloc_5546_;
goto v_reusejp_5431_;
}
v_reusejp_5431_:
{
lean_object* v___x_5434_; 
if (v_isShared_5415_ == 0)
{
lean_ctor_set(v___x_5414_, 1, v___f_5424_);
lean_ctor_set(v___x_5414_, 0, v___x_5432_);
v___x_5434_ = v___x_5414_;
goto v_reusejp_5433_;
}
else
{
lean_object* v_reuseFailAlloc_5545_; 
v_reuseFailAlloc_5545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5545_, 0, v___x_5432_);
lean_ctor_set(v_reuseFailAlloc_5545_, 1, v___f_5424_);
v___x_5434_ = v_reuseFailAlloc_5545_;
goto v_reusejp_5433_;
}
v_reusejp_5433_:
{
lean_object* v___x_5435_; lean_object* v___x_5436_; lean_object* v___x_5437_; lean_object* v___x_5438_; lean_object* v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5441_; lean_object* v___x_5442_; lean_object* v___x_5443_; lean_object* v_toMonadRef_5444_; lean_object* v___x_5445_; lean_object* v_name_5446_; lean_object* v_run_x27_5447_; lean_object* v___x_5449_; uint8_t v_isShared_5450_; uint8_t v_isSharedCheck_5544_; 
v___x_5435_ = l_StateRefT_x27_instMonad___redArg(v___x_5434_);
v___x_5436_ = l_ReaderT_instMonad___redArg(v___x_5435_);
v___x_5437_ = l_StateRefT_x27_instMonad___redArg(v___x_5436_);
v___x_5438_ = l_ReaderT_instMonad___redArg(v___x_5437_);
v___x_5439_ = l_ReaderT_instMonad___redArg(v___x_5438_);
v___x_5440_ = l_StateRefT_x27_instMonad___redArg(v___x_5439_);
v___x_5441_ = l_ReaderT_instMonad___redArg(v___x_5440_);
v___x_5442_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10);
v___x_5443_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21);
v_toMonadRef_5444_ = lean_ctor_get(v___x_5443_, 0);
v___x_5445_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__11, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__11_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__11);
v_name_5446_ = lean_ctor_get(v_pass_5382_, 0);
v_run_x27_5447_ = lean_ctor_get(v_pass_5382_, 1);
v_isSharedCheck_5544_ = !lean_is_exclusive(v_pass_5382_);
if (v_isSharedCheck_5544_ == 0)
{
v___x_5449_ = v_pass_5382_;
v_isShared_5450_ = v_isSharedCheck_5544_;
goto v_resetjp_5448_;
}
else
{
lean_inc(v_run_x27_5447_);
lean_inc(v_name_5446_);
lean_dec(v_pass_5382_);
v___x_5449_ = lean_box(0);
v_isShared_5450_ = v_isSharedCheck_5544_;
goto v_resetjp_5448_;
}
v_resetjp_5448_:
{
lean_object* v___x_5451_; lean_object* v_toCold_5452_; lean_object* v_options_5453_; uint8_t v_hasTrace_5454_; 
v___x_5451_ = l_Lean_KVMap_instValueBool;
v_toCold_5452_ = lean_ctor_get(v_a_5392_, 0);
v_options_5453_ = lean_ctor_get(v_toCold_5452_, 2);
v_hasTrace_5454_ = lean_ctor_get_uint8(v_options_5453_, sizeof(void*)*1);
if (v_hasTrace_5454_ == 0)
{
lean_object* v___x_5455_; 
lean_del_object(v___x_5449_);
lean_dec(v_name_5446_);
lean_dec_ref(v___x_5441_);
lean_inc(v_a_5393_);
lean_inc_ref(v_a_5392_);
lean_inc(v_a_5391_);
lean_inc_ref(v_a_5390_);
lean_inc(v_a_5389_);
lean_inc_ref(v_a_5388_);
lean_inc(v_a_5387_);
lean_inc_ref(v_a_5386_);
lean_inc(v_a_5385_);
lean_inc(v_a_5384_);
lean_inc_ref(v_a_5383_);
v___x_5455_ = lean_apply_12(v_run_x27_5447_, v_a_5383_, v_a_5384_, v_a_5385_, v_a_5386_, v_a_5387_, v_a_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5455_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5455_);
lean_dec_ref(v___x_5455_);
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_5456_; lean_object* v___f_5457_; lean_object* v___f_5458_; lean_object* v___f_5459_; lean_object* v___x_5460_; lean_object* v___x_5461_; lean_object* v___x_5462_; uint8_t v___x_5463_; lean_object* v___y_5465_; lean_object* v___y_5466_; lean_object* v_a_5467_; lean_object* v___y_5483_; lean_object* v___y_5484_; lean_object* v_a_5485_; 
v_inheritedTraceOptions_5456_ = lean_ctor_get(v_toCold_5452_, 11);
v___f_5457_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___boxed), 14, 1);
lean_closure_set(v___f_5457_, 0, v_name_5446_);
v___f_5458_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35);
v___f_5459_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__12));
v___x_5460_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_5461_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0));
v___x_5462_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_5463_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5456_, v_options_5453_, v___x_5462_);
if (v___x_5463_ == 0)
{
lean_object* v___x_5540_; lean_object* v___x_5541_; uint8_t v___x_5542_; 
v___x_5540_ = l_Lean_trace_profiler;
v___x_5541_ = l_Lean_Option_get___redArg(v___x_5451_, v_options_5453_, v___x_5540_);
v___x_5542_ = lean_unbox(v___x_5541_);
lean_dec(v___x_5541_);
if (v___x_5542_ == 0)
{
lean_object* v___x_5543_; 
lean_dec_ref(v___f_5457_);
lean_del_object(v___x_5449_);
lean_dec_ref(v___x_5441_);
lean_inc(v_a_5393_);
lean_inc_ref(v_a_5392_);
lean_inc(v_a_5391_);
lean_inc_ref(v_a_5390_);
lean_inc(v_a_5389_);
lean_inc_ref(v_a_5388_);
lean_inc(v_a_5387_);
lean_inc_ref(v_a_5386_);
lean_inc(v_a_5385_);
lean_inc(v_a_5384_);
lean_inc_ref(v_a_5383_);
v___x_5543_ = lean_apply_12(v_run_x27_5447_, v_a_5383_, v_a_5384_, v_a_5385_, v_a_5386_, v_a_5387_, v_a_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5543_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5543_);
lean_dec_ref(v___x_5543_);
return _res;
}
else
{
goto v___jp_5495_;
}
}
else
{
goto v___jp_5495_;
}
v___jp_5464_:
{
lean_object* v___x_5468_; double v___x_5469_; double v___x_5470_; double v___x_5471_; double v___x_5472_; double v___x_5473_; lean_object* v___x_5474_; lean_object* v___x_5475_; lean_object* v___x_5477_; 
v___x_5468_ = lean_io_mono_nanos_now();
v___x_5469_ = lean_float_of_nat(v___y_5465_);
lean_dec(v___y_5465_);
v___x_5470_ = lean_float_of_bits(4741671816366391296ULL);
v___x_5471_ = lean_float_div(v___x_5469_, v___x_5470_);
v___x_5472_ = lean_float_of_nat(v___x_5468_);
lean_dec(v___x_5468_);
v___x_5473_ = lean_float_div(v___x_5472_, v___x_5470_);
v___x_5474_ = lean_box_float(v___x_5471_);
v___x_5475_ = lean_box_float(v___x_5473_);
if (v_isShared_5450_ == 0)
{
lean_ctor_set(v___x_5449_, 1, v___x_5475_);
lean_ctor_set(v___x_5449_, 0, v___x_5474_);
v___x_5477_ = v___x_5449_;
goto v_reusejp_5476_;
}
else
{
lean_object* v_reuseFailAlloc_5481_; 
v_reuseFailAlloc_5481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5481_, 0, v___x_5474_);
lean_ctor_set(v_reuseFailAlloc_5481_, 1, v___x_5475_);
v___x_5477_ = v_reuseFailAlloc_5481_;
goto v_reusejp_5476_;
}
v_reusejp_5476_:
{
lean_object* v___x_5478_; lean_object* v___x_26167__overap_5479_; lean_object* v___x_5480_; 
v___x_5478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5478_, 0, v_a_5467_);
lean_ctor_set(v___x_5478_, 1, v___x_5477_);
lean_inc_ref(v_toMonadRef_5444_);
v___x_26167__overap_5479_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_box(0), lean_box(0), v___x_5441_, v___x_5442_, v_toMonadRef_5444_, v___f_5458_, lean_box(0), v___x_5445_, v___f_5459_, v___x_5460_, v_hasTrace_5454_, v___x_5461_, v_options_5453_, v___x_5463_, v___y_5466_, v___f_5457_, v___x_5478_);
lean_inc(v_a_5393_);
lean_inc_ref(v_a_5392_);
lean_inc(v_a_5391_);
lean_inc_ref(v_a_5390_);
lean_inc(v_a_5389_);
lean_inc_ref(v_a_5388_);
lean_inc(v_a_5387_);
lean_inc_ref(v_a_5386_);
lean_inc(v_a_5385_);
lean_inc(v_a_5384_);
lean_inc_ref(v_a_5383_);
v___x_5480_ = lean_apply_12(v___x_26167__overap_5479_, v_a_5383_, v_a_5384_, v_a_5385_, v_a_5386_, v_a_5387_, v_a_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5480_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5480_);
lean_dec_ref(v___x_5480_);
return _res;
}
}
v___jp_5482_:
{
lean_object* v___x_5486_; double v___x_5487_; double v___x_5488_; lean_object* v___x_5489_; lean_object* v___x_5490_; lean_object* v___x_5491_; lean_object* v___x_5492_; lean_object* v___x_26188__overap_5493_; lean_object* v___x_5494_; 
v___x_5486_ = lean_io_get_num_heartbeats();
v___x_5487_ = lean_float_of_nat(v___y_5484_);
lean_dec(v___y_5484_);
v___x_5488_ = lean_float_of_nat(v___x_5486_);
lean_dec(v___x_5486_);
v___x_5489_ = lean_box_float(v___x_5487_);
v___x_5490_ = lean_box_float(v___x_5488_);
v___x_5491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5491_, 0, v___x_5489_);
lean_ctor_set(v___x_5491_, 1, v___x_5490_);
v___x_5492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5492_, 0, v_a_5485_);
lean_ctor_set(v___x_5492_, 1, v___x_5491_);
lean_inc_ref(v_toMonadRef_5444_);
v___x_26188__overap_5493_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_box(0), lean_box(0), v___x_5441_, v___x_5442_, v_toMonadRef_5444_, v___f_5458_, lean_box(0), v___x_5445_, v___f_5459_, v___x_5460_, v_hasTrace_5454_, v___x_5461_, v_options_5453_, v___x_5463_, v___y_5483_, v___f_5457_, v___x_5492_);
lean_inc(v_a_5393_);
lean_inc_ref(v_a_5392_);
lean_inc(v_a_5391_);
lean_inc_ref(v_a_5390_);
lean_inc(v_a_5389_);
lean_inc_ref(v_a_5388_);
lean_inc(v_a_5387_);
lean_inc_ref(v_a_5386_);
lean_inc(v_a_5385_);
lean_inc(v_a_5384_);
lean_inc_ref(v_a_5383_);
v___x_5494_ = lean_apply_12(v___x_26188__overap_5493_, v_a_5383_, v_a_5384_, v_a_5385_, v_a_5386_, v_a_5387_, v_a_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5494_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5494_);
lean_dec_ref(v___x_5494_);
return _res;
}
v___jp_5495_:
{
lean_object* v___x_26146__overap_5496_; lean_object* v___x_5497_; 
lean_inc_ref(v___x_5441_);
v___x_26146__overap_5496_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces(lean_box(0), v___x_5441_, v___x_5442_);
lean_inc(v_a_5393_);
lean_inc_ref(v_a_5392_);
lean_inc(v_a_5391_);
lean_inc_ref(v_a_5390_);
lean_inc(v_a_5389_);
lean_inc_ref(v_a_5388_);
lean_inc(v_a_5387_);
lean_inc_ref(v_a_5386_);
lean_inc(v_a_5385_);
lean_inc(v_a_5384_);
lean_inc_ref(v_a_5383_);
v___x_5497_ = lean_apply_12(v___x_26146__overap_5496_, v_a_5383_, v_a_5384_, v_a_5385_, v_a_5386_, v_a_5387_, v_a_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, lean_box(0));
if (lean_ptr_tag(v___x_5497_) == 0)
{
lean_object* v_a_5498_; lean_object* v___x_5499_; lean_object* v___x_5500_; uint8_t v___x_5501_; 
v_a_5498_ = lean_ctor_get(v___x_5497_, 0);
lean_inc(v_a_5498_);
lean_dec_ref_known(v___x_5497_, 1);
v___x_5499_ = l_Lean_trace_profiler_useHeartbeats;
v___x_5500_ = l_Lean_Option_get___redArg(v___x_5451_, v_options_5453_, v___x_5499_);
v___x_5501_ = lean_unbox(v___x_5500_);
lean_dec(v___x_5500_);
if (v___x_5501_ == 0)
{
lean_object* v___x_5502_; lean_object* v___x_5503_; 
v___x_5502_ = lean_io_mono_nanos_now();
lean_inc(v_a_5393_);
lean_inc_ref(v_a_5392_);
lean_inc(v_a_5391_);
lean_inc_ref(v_a_5390_);
lean_inc(v_a_5389_);
lean_inc_ref(v_a_5388_);
lean_inc(v_a_5387_);
lean_inc_ref(v_a_5386_);
lean_inc(v_a_5385_);
lean_inc(v_a_5384_);
lean_inc_ref(v_a_5383_);
v___x_5503_ = lean_apply_12(v_run_x27_5447_, v_a_5383_, v_a_5384_, v_a_5385_, v_a_5386_, v_a_5387_, v_a_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, lean_box(0));
if (lean_ptr_tag(v___x_5503_) == 0)
{
lean_object* v_a_5504_; lean_object* v___x_5506_; uint8_t v_isShared_5507_; uint8_t v_isSharedCheck_5511_; 
v_a_5504_ = lean_ctor_get(v___x_5503_, 0);
v_isSharedCheck_5511_ = !lean_is_exclusive(v___x_5503_);
if (v_isSharedCheck_5511_ == 0)
{
v___x_5506_ = v___x_5503_;
v_isShared_5507_ = v_isSharedCheck_5511_;
goto v_resetjp_5505_;
}
else
{
lean_inc(v_a_5504_);
lean_dec(v___x_5503_);
v___x_5506_ = lean_box(0);
v_isShared_5507_ = v_isSharedCheck_5511_;
goto v_resetjp_5505_;
}
v_resetjp_5505_:
{
lean_object* v___x_5509_; 
if (v_isShared_5507_ == 0)
{
lean_ctor_set_tag(v___x_5506_, 1);
v___x_5509_ = v___x_5506_;
goto v_reusejp_5508_;
}
else
{
lean_object* v_reuseFailAlloc_5510_; 
v_reuseFailAlloc_5510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5510_, 0, v_a_5504_);
v___x_5509_ = v_reuseFailAlloc_5510_;
goto v_reusejp_5508_;
}
v_reusejp_5508_:
{
v___y_5465_ = v___x_5502_;
v___y_5466_ = v_a_5498_;
v_a_5467_ = v___x_5509_;
goto v___jp_5464_;
}
}
}
else
{
lean_object* v_a_5512_; lean_object* v___x_5514_; uint8_t v_isShared_5515_; uint8_t v_isSharedCheck_5519_; 
v_a_5512_ = lean_ctor_get(v___x_5503_, 0);
v_isSharedCheck_5519_ = !lean_is_exclusive(v___x_5503_);
if (v_isSharedCheck_5519_ == 0)
{
v___x_5514_ = v___x_5503_;
v_isShared_5515_ = v_isSharedCheck_5519_;
goto v_resetjp_5513_;
}
else
{
lean_inc(v_a_5512_);
lean_dec(v___x_5503_);
v___x_5514_ = lean_box(0);
v_isShared_5515_ = v_isSharedCheck_5519_;
goto v_resetjp_5513_;
}
v_resetjp_5513_:
{
lean_object* v___x_5517_; 
if (v_isShared_5515_ == 0)
{
lean_ctor_set_tag(v___x_5514_, 0);
v___x_5517_ = v___x_5514_;
goto v_reusejp_5516_;
}
else
{
lean_object* v_reuseFailAlloc_5518_; 
v_reuseFailAlloc_5518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5518_, 0, v_a_5512_);
v___x_5517_ = v_reuseFailAlloc_5518_;
goto v_reusejp_5516_;
}
v_reusejp_5516_:
{
v___y_5465_ = v___x_5502_;
v___y_5466_ = v_a_5498_;
v_a_5467_ = v___x_5517_;
goto v___jp_5464_;
}
}
}
}
else
{
lean_object* v___x_5520_; lean_object* v___x_5521_; 
lean_del_object(v___x_5449_);
v___x_5520_ = lean_io_get_num_heartbeats();
lean_inc(v_a_5393_);
lean_inc_ref(v_a_5392_);
lean_inc(v_a_5391_);
lean_inc_ref(v_a_5390_);
lean_inc(v_a_5389_);
lean_inc_ref(v_a_5388_);
lean_inc(v_a_5387_);
lean_inc_ref(v_a_5386_);
lean_inc(v_a_5385_);
lean_inc(v_a_5384_);
lean_inc_ref(v_a_5383_);
v___x_5521_ = lean_apply_12(v_run_x27_5447_, v_a_5383_, v_a_5384_, v_a_5385_, v_a_5386_, v_a_5387_, v_a_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, lean_box(0));
if (lean_ptr_tag(v___x_5521_) == 0)
{
lean_object* v_a_5522_; lean_object* v___x_5524_; uint8_t v_isShared_5525_; uint8_t v_isSharedCheck_5529_; 
v_a_5522_ = lean_ctor_get(v___x_5521_, 0);
v_isSharedCheck_5529_ = !lean_is_exclusive(v___x_5521_);
if (v_isSharedCheck_5529_ == 0)
{
v___x_5524_ = v___x_5521_;
v_isShared_5525_ = v_isSharedCheck_5529_;
goto v_resetjp_5523_;
}
else
{
lean_inc(v_a_5522_);
lean_dec(v___x_5521_);
v___x_5524_ = lean_box(0);
v_isShared_5525_ = v_isSharedCheck_5529_;
goto v_resetjp_5523_;
}
v_resetjp_5523_:
{
lean_object* v___x_5527_; 
if (v_isShared_5525_ == 0)
{
lean_ctor_set_tag(v___x_5524_, 1);
v___x_5527_ = v___x_5524_;
goto v_reusejp_5526_;
}
else
{
lean_object* v_reuseFailAlloc_5528_; 
v_reuseFailAlloc_5528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5528_, 0, v_a_5522_);
v___x_5527_ = v_reuseFailAlloc_5528_;
goto v_reusejp_5526_;
}
v_reusejp_5526_:
{
v___y_5483_ = v_a_5498_;
v___y_5484_ = v___x_5520_;
v_a_5485_ = v___x_5527_;
goto v___jp_5482_;
}
}
}
else
{
lean_object* v_a_5530_; lean_object* v___x_5532_; uint8_t v_isShared_5533_; uint8_t v_isSharedCheck_5537_; 
v_a_5530_ = lean_ctor_get(v___x_5521_, 0);
v_isSharedCheck_5537_ = !lean_is_exclusive(v___x_5521_);
if (v_isSharedCheck_5537_ == 0)
{
v___x_5532_ = v___x_5521_;
v_isShared_5533_ = v_isSharedCheck_5537_;
goto v_resetjp_5531_;
}
else
{
lean_inc(v_a_5530_);
lean_dec(v___x_5521_);
v___x_5532_ = lean_box(0);
v_isShared_5533_ = v_isSharedCheck_5537_;
goto v_resetjp_5531_;
}
v_resetjp_5531_:
{
lean_object* v___x_5535_; 
if (v_isShared_5533_ == 0)
{
lean_ctor_set_tag(v___x_5532_, 0);
v___x_5535_ = v___x_5532_;
goto v_reusejp_5534_;
}
else
{
lean_object* v_reuseFailAlloc_5536_; 
v_reuseFailAlloc_5536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5536_, 0, v_a_5530_);
v___x_5535_ = v_reuseFailAlloc_5536_;
goto v_reusejp_5534_;
}
v_reusejp_5534_:
{
v___y_5483_ = v_a_5498_;
v___y_5484_ = v___x_5520_;
v_a_5485_ = v___x_5535_;
goto v___jp_5482_;
}
}
}
}
}
else
{
lean_object* v_a_5538_; uint8_t v_tag_5539_; 
lean_dec_ref(v___f_5457_);
lean_del_object(v___x_5449_);
lean_dec_ref(v_run_x27_5447_);
lean_dec_ref(v___x_5441_);
v_a_5538_ = lean_ctor_get(v___x_5497_, 0);
lean_inc(v_a_5538_);
lean_dec_ref_known(v___x_5497_, 1);
v_tag_5539_ = 1;
struct lean_results_1 _res = {v_a_5538_, v_tag_5539_};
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___boxed(lean_object* v_pass_5551_, lean_object* v_a_5552_, lean_object* v_a_5553_, lean_object* v_a_5554_, lean_object* v_a_5555_, lean_object* v_a_5556_, lean_object* v_a_5557_, lean_object* v_a_5558_, lean_object* v_a_5559_, lean_object* v_a_5560_, lean_object* v_a_5561_, lean_object* v_a_5562_, lean_object* v_a_5563_){
_start:
{
lean_object* v_res_5564_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run(v_pass_5551_, v_a_5552_, v_a_5553_, v_a_5554_, v_a_5555_, v_a_5556_, v_a_5557_, v_a_5558_, v_a_5559_, v_a_5560_, v_a_5561_, v_a_5562_);
v_res_5564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5564_, 0, _res.v0);
}
lean_dec(v_a_5562_);
lean_dec_ref(v_a_5561_);
lean_dec(v_a_5560_);
lean_dec_ref(v_a_5559_);
lean_dec(v_a_5558_);
lean_dec_ref(v_a_5557_);
lean_dec(v_a_5556_);
lean_dec_ref(v_a_5555_);
lean_dec(v_a_5554_);
lean_dec(v_a_5553_);
lean_dec_ref(v_a_5552_);
return v_res_5564_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_5565_; lean_object* v___x_5566_; lean_object* v___x_5567_; 
v___x_5565_ = lean_unsigned_to_nat(32u);
v___x_5566_ = lean_mk_empty_array_with_capacity(v___x_5565_);
v___x_5567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5567_, 0, v___x_5566_);
return v___x_5567_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_5568_; lean_object* v___x_5569_; lean_object* v___x_5570_; lean_object* v___x_5571_; lean_object* v___x_5572_; lean_object* v___x_5573_; 
v___x_5568_ = ((size_t)5ULL);
v___x_5569_ = lean_unsigned_to_nat(0u);
v___x_5570_ = lean_unsigned_to_nat(32u);
v___x_5571_ = lean_mk_empty_array_with_capacity(v___x_5570_);
v___x_5572_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0);
v___x_5573_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_5573_, 0, v___x_5572_);
lean_ctor_set(v___x_5573_, 1, v___x_5571_);
lean_ctor_set(v___x_5573_, 2, v___x_5569_);
lean_ctor_set(v___x_5573_, 3, v___x_5569_);
lean_ctor_set_usize(v___x_5573_, 4, v___x_5568_);
return v___x_5573_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg(lean_object* v___y_5574_){
_start:
{
lean_object* v___x_5576_; lean_object* v_traceState_5577_; lean_object* v_traces_5578_; lean_object* v___x_5579_; lean_object* v_traceState_5580_; lean_object* v_env_5581_; lean_object* v_nextMacroScope_5582_; lean_object* v_ngen_5583_; lean_object* v_auxDeclNGen_5584_; lean_object* v_cache_5585_; lean_object* v_recordedDeps_5586_; lean_object* v_messages_5587_; lean_object* v_infoState_5588_; lean_object* v_snapshotTasks_5589_; lean_object* v___x_5591_; uint8_t v_isShared_5592_; uint8_t v_isSharedCheck_5608_; 
v___x_5576_ = lean_st_ref_get(v___y_5574_);
v_traceState_5577_ = lean_ctor_get(v___x_5576_, 4);
lean_inc_ref(v_traceState_5577_);
lean_dec(v___x_5576_);
v_traces_5578_ = lean_ctor_get(v_traceState_5577_, 0);
lean_inc_ref(v_traces_5578_);
lean_dec_ref(v_traceState_5577_);
v___x_5579_ = lean_st_ref_take(v___y_5574_);
v_traceState_5580_ = lean_ctor_get(v___x_5579_, 4);
v_env_5581_ = lean_ctor_get(v___x_5579_, 0);
v_nextMacroScope_5582_ = lean_ctor_get(v___x_5579_, 1);
v_ngen_5583_ = lean_ctor_get(v___x_5579_, 2);
v_auxDeclNGen_5584_ = lean_ctor_get(v___x_5579_, 3);
v_cache_5585_ = lean_ctor_get(v___x_5579_, 5);
v_recordedDeps_5586_ = lean_ctor_get(v___x_5579_, 6);
v_messages_5587_ = lean_ctor_get(v___x_5579_, 7);
v_infoState_5588_ = lean_ctor_get(v___x_5579_, 8);
v_snapshotTasks_5589_ = lean_ctor_get(v___x_5579_, 9);
v_isSharedCheck_5608_ = !lean_is_exclusive(v___x_5579_);
if (v_isSharedCheck_5608_ == 0)
{
v___x_5591_ = v___x_5579_;
v_isShared_5592_ = v_isSharedCheck_5608_;
goto v_resetjp_5590_;
}
else
{
lean_inc(v_snapshotTasks_5589_);
lean_inc(v_infoState_5588_);
lean_inc(v_messages_5587_);
lean_inc(v_recordedDeps_5586_);
lean_inc(v_cache_5585_);
lean_inc(v_traceState_5580_);
lean_inc(v_auxDeclNGen_5584_);
lean_inc(v_ngen_5583_);
lean_inc(v_nextMacroScope_5582_);
lean_inc(v_env_5581_);
lean_dec(v___x_5579_);
v___x_5591_ = lean_box(0);
v_isShared_5592_ = v_isSharedCheck_5608_;
goto v_resetjp_5590_;
}
v_resetjp_5590_:
{
uint64_t v_tid_5593_; lean_object* v___x_5595_; uint8_t v_isShared_5596_; uint8_t v_isSharedCheck_5606_; 
v_tid_5593_ = lean_ctor_get_uint64(v_traceState_5580_, sizeof(void*)*1);
v_isSharedCheck_5606_ = !lean_is_exclusive(v_traceState_5580_);
if (v_isSharedCheck_5606_ == 0)
{
lean_object* v_unused_5607_; 
v_unused_5607_ = lean_ctor_get(v_traceState_5580_, 0);
lean_dec(v_unused_5607_);
v___x_5595_ = v_traceState_5580_;
v_isShared_5596_ = v_isSharedCheck_5606_;
goto v_resetjp_5594_;
}
else
{
lean_dec(v_traceState_5580_);
v___x_5595_ = lean_box(0);
v_isShared_5596_ = v_isSharedCheck_5606_;
goto v_resetjp_5594_;
}
v_resetjp_5594_:
{
lean_object* v___x_5597_; lean_object* v___x_5599_; 
v___x_5597_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1);
if (v_isShared_5596_ == 0)
{
lean_ctor_set(v___x_5595_, 0, v___x_5597_);
v___x_5599_ = v___x_5595_;
goto v_reusejp_5598_;
}
else
{
lean_object* v_reuseFailAlloc_5605_; 
v_reuseFailAlloc_5605_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5605_, 0, v___x_5597_);
lean_ctor_set_uint64(v_reuseFailAlloc_5605_, sizeof(void*)*1, v_tid_5593_);
v___x_5599_ = v_reuseFailAlloc_5605_;
goto v_reusejp_5598_;
}
v_reusejp_5598_:
{
lean_object* v___x_5601_; 
if (v_isShared_5592_ == 0)
{
lean_ctor_set(v___x_5591_, 4, v___x_5599_);
v___x_5601_ = v___x_5591_;
goto v_reusejp_5600_;
}
else
{
lean_object* v_reuseFailAlloc_5604_; 
v_reuseFailAlloc_5604_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5604_, 0, v_env_5581_);
lean_ctor_set(v_reuseFailAlloc_5604_, 1, v_nextMacroScope_5582_);
lean_ctor_set(v_reuseFailAlloc_5604_, 2, v_ngen_5583_);
lean_ctor_set(v_reuseFailAlloc_5604_, 3, v_auxDeclNGen_5584_);
lean_ctor_set(v_reuseFailAlloc_5604_, 4, v___x_5599_);
lean_ctor_set(v_reuseFailAlloc_5604_, 5, v_cache_5585_);
lean_ctor_set(v_reuseFailAlloc_5604_, 6, v_recordedDeps_5586_);
lean_ctor_set(v_reuseFailAlloc_5604_, 7, v_messages_5587_);
lean_ctor_set(v_reuseFailAlloc_5604_, 8, v_infoState_5588_);
lean_ctor_set(v_reuseFailAlloc_5604_, 9, v_snapshotTasks_5589_);
v___x_5601_ = v_reuseFailAlloc_5604_;
goto v_reusejp_5600_;
}
v_reusejp_5600_:
{
lean_object* v___x_5602_; uint8_t v_tag_5603_; 
v___x_5602_ = lean_st_ref_put(v___y_5574_, v___x_5601_);
v_tag_5603_ = 0;
struct lean_results_1 _res = {v_traces_5578_, v_tag_5603_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___boxed(lean_object* v___y_5609_, lean_object* v___y_5610_){
_start:
{
lean_object* v_res_5611_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg(v___y_5609_);
v_res_5611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5611_, 0, _res.v0);
}
lean_dec(v___y_5609_);
return v_res_5611_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1(lean_object* v___y_5612_, lean_object* v___y_5613_, lean_object* v___y_5614_, lean_object* v___y_5615_, lean_object* v___y_5616_, lean_object* v___y_5617_, lean_object* v___y_5618_, lean_object* v___y_5619_, lean_object* v___y_5620_, lean_object* v___y_5621_, lean_object* v___y_5622_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg(v___y_5622_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___boxed(lean_object* v___y_5626_, lean_object* v___y_5627_, lean_object* v___y_5628_, lean_object* v___y_5629_, lean_object* v___y_5630_, lean_object* v___y_5631_, lean_object* v___y_5632_, lean_object* v___y_5633_, lean_object* v___y_5634_, lean_object* v___y_5635_, lean_object* v___y_5636_, lean_object* v___y_5637_){
_start:
{
lean_object* v_res_5638_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1(v___y_5626_, v___y_5627_, v___y_5628_, v___y_5629_, v___y_5630_, v___y_5631_, v___y_5632_, v___y_5633_, v___y_5634_, v___y_5635_, v___y_5636_);
v_res_5638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5638_, 0, _res.v0);
}
lean_dec(v___y_5636_);
lean_dec_ref(v___y_5635_);
lean_dec(v___y_5634_);
lean_dec_ref(v___y_5633_);
lean_dec(v___y_5632_);
lean_dec_ref(v___y_5631_);
lean_dec(v___y_5630_);
lean_dec_ref(v___y_5629_);
lean_dec(v___y_5628_);
lean_dec(v___y_5627_);
lean_dec_ref(v___y_5626_);
return v_res_5638_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(lean_object* v_opts_5639_, lean_object* v_opt_5640_){
_start:
{
lean_object* v_name_5641_; lean_object* v_defValue_5642_; lean_object* v_map_5643_; lean_object* v___x_5644_; 
v_name_5641_ = lean_ctor_get(v_opt_5640_, 0);
v_defValue_5642_ = lean_ctor_get(v_opt_5640_, 1);
v_map_5643_ = lean_ctor_get(v_opts_5639_, 0);
v___x_5644_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_5643_, v_name_5641_);
if (!lean_is_scalar(v___x_5644_))
{
lean_object* v_val_5646_; 
v_val_5646_ = lean_ctor_get(v___x_5644_, 0);
lean_inc(v_val_5646_);
lean_dec_ref_known(v___x_5644_, 1);
if (lean_obj_tag(v_val_5646_) == 1)
{
uint8_t v_v_5647_; 
v_v_5647_ = lean_ctor_get_uint8(v_val_5646_, 0);
lean_dec_ref_known(v_val_5646_, 0);
return v_v_5647_;
}
else
{
uint8_t v___x_5648_; 
lean_dec(v_val_5646_);
v___x_5648_ = lean_unbox(v_defValue_5642_);
return v___x_5648_;
}
}
else
{
uint8_t v___x_5645_; 
v___x_5645_ = lean_unbox(v_defValue_5642_);
return v___x_5645_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2___boxed(lean_object* v_opts_5649_, lean_object* v_opt_5650_){
_start:
{
uint8_t v_res_5651_; lean_object* v_r_5652_; 
v_res_5651_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(v_opts_5649_, v_opt_5650_);
lean_dec_ref(v_opt_5650_);
lean_dec_ref(v_opts_5649_);
v_r_5652_ = lean_box(v_res_5651_);
return v_r_5652_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(lean_object* v_cls_5653_, lean_object* v_msg_5654_, lean_object* v___y_5655_, lean_object* v___y_5656_, lean_object* v___y_5657_, lean_object* v___y_5658_){
_start:
{
lean_object* v_ref_5660_; lean_object* v___y_5661_; uint8_t v___y_5662_; lean_object* v___x_5663_; lean_object* v_traceState_5664_; lean_object* v_env_5665_; lean_object* v_nextMacroScope_5666_; lean_object* v_ngen_5667_; lean_object* v_auxDeclNGen_5668_; lean_object* v_cache_5669_; lean_object* v_recordedDeps_5670_; lean_object* v_messages_5671_; lean_object* v_infoState_5672_; lean_object* v_snapshotTasks_5673_; lean_object* v___x_5675_; uint8_t v_isShared_5676_; uint8_t v_isSharedCheck_5701_; 
v_ref_5660_ = lean_ctor_get(v___y_5657_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(v_msg_5654_, v___y_5655_, v___y_5656_, v___y_5657_, v___y_5658_);
v___y_5661_ = _res.v0;
v___y_5662_ = _res.v1;
}
v___x_5663_ = lean_st_ref_take(v___y_5658_);
v_traceState_5664_ = lean_ctor_get(v___x_5663_, 4);
v_env_5665_ = lean_ctor_get(v___x_5663_, 0);
v_nextMacroScope_5666_ = lean_ctor_get(v___x_5663_, 1);
v_ngen_5667_ = lean_ctor_get(v___x_5663_, 2);
v_auxDeclNGen_5668_ = lean_ctor_get(v___x_5663_, 3);
v_cache_5669_ = lean_ctor_get(v___x_5663_, 5);
v_recordedDeps_5670_ = lean_ctor_get(v___x_5663_, 6);
v_messages_5671_ = lean_ctor_get(v___x_5663_, 7);
v_infoState_5672_ = lean_ctor_get(v___x_5663_, 8);
v_snapshotTasks_5673_ = lean_ctor_get(v___x_5663_, 9);
v_isSharedCheck_5701_ = !lean_is_exclusive(v___x_5663_);
if (v_isSharedCheck_5701_ == 0)
{
v___x_5675_ = v___x_5663_;
v_isShared_5676_ = v_isSharedCheck_5701_;
goto v_resetjp_5674_;
}
else
{
lean_inc(v_snapshotTasks_5673_);
lean_inc(v_infoState_5672_);
lean_inc(v_messages_5671_);
lean_inc(v_recordedDeps_5670_);
lean_inc(v_cache_5669_);
lean_inc(v_traceState_5664_);
lean_inc(v_auxDeclNGen_5668_);
lean_inc(v_ngen_5667_);
lean_inc(v_nextMacroScope_5666_);
lean_inc(v_env_5665_);
lean_dec(v___x_5663_);
v___x_5675_ = lean_box(0);
v_isShared_5676_ = v_isSharedCheck_5701_;
goto v_resetjp_5674_;
}
v_resetjp_5674_:
{
uint64_t v_tid_5677_; lean_object* v_traces_5678_; lean_object* v___x_5680_; uint8_t v_isShared_5681_; uint8_t v_isSharedCheck_5700_; 
v_tid_5677_ = lean_ctor_get_uint64(v_traceState_5664_, sizeof(void*)*1);
v_traces_5678_ = lean_ctor_get(v_traceState_5664_, 0);
v_isSharedCheck_5700_ = !lean_is_exclusive(v_traceState_5664_);
if (v_isSharedCheck_5700_ == 0)
{
v___x_5680_ = v_traceState_5664_;
v_isShared_5681_ = v_isSharedCheck_5700_;
goto v_resetjp_5679_;
}
else
{
lean_inc(v_traces_5678_);
lean_dec(v_traceState_5664_);
v___x_5680_ = lean_box(0);
v_isShared_5681_ = v_isSharedCheck_5700_;
goto v_resetjp_5679_;
}
v_resetjp_5679_:
{
lean_object* v___x_5682_; lean_object* v___x_5683_; double v___x_5684_; uint8_t v___x_5685_; lean_object* v___x_5686_; lean_object* v___x_5687_; lean_object* v___x_5688_; lean_object* v___x_5689_; lean_object* v___x_5690_; lean_object* v___x_5691_; lean_object* v___x_5693_; 
v___x_5682_ = lean_box(0);
v___x_5683_ = lean_box(0);
v___x_5684_ = lean_float_of_bits(0ULL);
v___x_5685_ = 0;
v___x_5686_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0));
v___x_5687_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5687_, 0, v_cls_5653_);
lean_ctor_set(v___x_5687_, 1, v___x_5683_);
lean_ctor_set(v___x_5687_, 2, v___x_5686_);
lean_ctor_set_float(v___x_5687_, sizeof(void*)*3, v___x_5684_);
lean_ctor_set_float(v___x_5687_, sizeof(void*)*3 + 8, v___x_5684_);
lean_ctor_set_uint8(v___x_5687_, sizeof(void*)*3 + 16, v___x_5685_);
v___x_5688_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1));
v___x_5689_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_5689_, 0, v___x_5687_);
lean_ctor_set(v___x_5689_, 1, v___y_5661_);
lean_ctor_set(v___x_5689_, 2, v___x_5688_);
lean_inc(v_ref_5660_);
v___x_5690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5690_, 0, v_ref_5660_);
lean_ctor_set(v___x_5690_, 1, v___x_5689_);
v___x_5691_ = l_Lean_PersistentArray_push___redArg(v_traces_5678_, v___x_5690_);
if (v_isShared_5681_ == 0)
{
lean_ctor_set(v___x_5680_, 0, v___x_5691_);
v___x_5693_ = v___x_5680_;
goto v_reusejp_5692_;
}
else
{
lean_object* v_reuseFailAlloc_5699_; 
v_reuseFailAlloc_5699_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5699_, 0, v___x_5691_);
lean_ctor_set_uint64(v_reuseFailAlloc_5699_, sizeof(void*)*1, v_tid_5677_);
v___x_5693_ = v_reuseFailAlloc_5699_;
goto v_reusejp_5692_;
}
v_reusejp_5692_:
{
lean_object* v___x_5695_; 
if (v_isShared_5676_ == 0)
{
lean_ctor_set(v___x_5675_, 4, v___x_5693_);
v___x_5695_ = v___x_5675_;
goto v_reusejp_5694_;
}
else
{
lean_object* v_reuseFailAlloc_5698_; 
v_reuseFailAlloc_5698_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5698_, 0, v_env_5665_);
lean_ctor_set(v_reuseFailAlloc_5698_, 1, v_nextMacroScope_5666_);
lean_ctor_set(v_reuseFailAlloc_5698_, 2, v_ngen_5667_);
lean_ctor_set(v_reuseFailAlloc_5698_, 3, v_auxDeclNGen_5668_);
lean_ctor_set(v_reuseFailAlloc_5698_, 4, v___x_5693_);
lean_ctor_set(v_reuseFailAlloc_5698_, 5, v_cache_5669_);
lean_ctor_set(v_reuseFailAlloc_5698_, 6, v_recordedDeps_5670_);
lean_ctor_set(v_reuseFailAlloc_5698_, 7, v_messages_5671_);
lean_ctor_set(v_reuseFailAlloc_5698_, 8, v_infoState_5672_);
lean_ctor_set(v_reuseFailAlloc_5698_, 9, v_snapshotTasks_5673_);
v___x_5695_ = v_reuseFailAlloc_5698_;
goto v_reusejp_5694_;
}
v_reusejp_5694_:
{
lean_object* v___x_5696_; uint8_t v_tag_5697_; 
v___x_5696_ = lean_st_ref_put(v___y_5658_, v___x_5695_);
v_tag_5697_ = 0;
struct lean_results_1 _res = {v___x_5682_, v_tag_5697_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg___boxed(lean_object* v_cls_5702_, lean_object* v_msg_5703_, lean_object* v___y_5704_, lean_object* v___y_5705_, lean_object* v___y_5706_, lean_object* v___y_5707_, lean_object* v___y_5708_){
_start:
{
lean_object* v_res_5709_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(v_cls_5702_, v_msg_5703_, v___y_5704_, v___y_5705_, v___y_5706_, v___y_5707_);
v_res_5709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5709_, 0, _res.v0);
}
lean_dec(v___y_5707_);
lean_dec_ref(v___y_5706_);
lean_dec(v___y_5705_);
lean_dec_ref(v___y_5704_);
return v_res_5709_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5(lean_object* v_e_5710_){
_start:
{
if (lean_ptr_tag(v_e_5710_) == 0)
{
uint8_t v___x_5711_; 
v___x_5711_ = 2;
return v___x_5711_;
}
else
{
lean_object* v_a_5712_; uint8_t v___x_5713_; 
v_a_5712_ = lean_ctor_get(v_e_5710_, 0);
v___x_5713_ = lean_unbox(v_a_5712_);
if (v___x_5713_ == 0)
{
uint8_t v___x_5714_; 
v___x_5714_ = 1;
return v___x_5714_;
}
else
{
uint8_t v___x_5715_; 
v___x_5715_ = 0;
return v___x_5715_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5___boxed(lean_object* v_e_5716_){
_start:
{
uint8_t v_res_5717_; lean_object* v_r_5718_; 
v_res_5717_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5(v_e_5716_);
lean_dec_ref(v_e_5716_);
v_r_5718_ = lean_box(v_res_5717_);
return v_r_5718_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(lean_object* v_x_5719_){
_start:
{
if (lean_ptr_tag(v_x_5719_) == 0)
{
lean_object* v_a_5721_; uint8_t v_tag_5722_; 
v_a_5721_ = lean_ctor_get(v_x_5719_, 0);
v_tag_5722_ = 1;
lean_inc(v_a_5721_);
struct lean_results_1 _res = {v_a_5721_, v_tag_5722_};
return _res;
}
else
{
lean_object* v_a_5723_; uint8_t v_tag_5724_; 
v_a_5723_ = lean_ctor_get(v_x_5719_, 0);
v_tag_5724_ = 0;
lean_inc(v_a_5723_);
struct lean_results_1 _res = {v_a_5723_, v_tag_5724_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg___boxed(lean_object* v_x_5725_, lean_object* v___y_5726_){
_start:
{
lean_object* v_res_5727_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(v_x_5725_);
v_res_5727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5727_, 0, _res.v0);
}
lean_dec_ref(v_x_5725_);
return v_res_5727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6(lean_object* v_opts_5728_, lean_object* v_opt_5729_){
_start:
{
lean_object* v_name_5730_; lean_object* v_defValue_5731_; lean_object* v_map_5732_; lean_object* v___x_5733_; 
v_name_5730_ = lean_ctor_get(v_opt_5729_, 0);
v_defValue_5731_ = lean_ctor_get(v_opt_5729_, 1);
v_map_5732_ = lean_ctor_get(v_opts_5728_, 0);
v___x_5733_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_5732_, v_name_5730_);
if (!lean_is_scalar(v___x_5733_))
{
lean_object* v_val_5734_; 
v_val_5734_ = lean_ctor_get(v___x_5733_, 0);
lean_inc(v_val_5734_);
lean_dec_ref_known(v___x_5733_, 1);
if (lean_obj_tag(v_val_5734_) == 3)
{
lean_object* v_v_5735_; 
v_v_5735_ = lean_ctor_get(v_val_5734_, 0);
lean_inc(v_v_5735_);
lean_dec_ref_known(v_val_5734_, 1);
return v_v_5735_;
}
else
{
lean_dec(v_val_5734_);
lean_inc(v_defValue_5731_);
return v_defValue_5731_;
}
}
else
{
lean_inc(v_defValue_5731_);
return v_defValue_5731_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6___boxed(lean_object* v_opts_5736_, lean_object* v_opt_5737_){
_start:
{
lean_object* v_res_5738_; 
v_res_5738_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6(v_opts_5736_, v_opt_5737_);
lean_dec_ref(v_opt_5737_);
lean_dec_ref(v_opts_5736_);
return v_res_5738_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4(size_t v_sz_5739_, size_t v_i_5740_, lean_object* v_bs_5741_){
_start:
{
uint8_t v___x_5742_; 
v___x_5742_ = lean_usize_dec_lt(v_i_5740_, v_sz_5739_);
if (v___x_5742_ == 0)
{
return v_bs_5741_;
}
else
{
lean_object* v_v_5743_; lean_object* v_msg_5744_; lean_object* v___x_5745_; lean_object* v_bs_x27_5746_; size_t v___x_5747_; size_t v___x_5748_; lean_object* v___x_5749_; 
v_v_5743_ = lean_array_uget_borrowed(v_bs_5741_, v_i_5740_);
v_msg_5744_ = lean_ctor_get(v_v_5743_, 1);
lean_inc_ref(v_msg_5744_);
v___x_5745_ = lean_unsigned_to_nat(0u);
v_bs_x27_5746_ = lean_array_uset(v_bs_5741_, v_i_5740_, v___x_5745_);
v___x_5747_ = ((size_t)1ULL);
v___x_5748_ = lean_usize_add(v_i_5740_, v___x_5747_);
v___x_5749_ = lean_array_uset(v_bs_x27_5746_, v_i_5740_, v_msg_5744_);
v_i_5740_ = v___x_5748_;
v_bs_5741_ = v___x_5749_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4___boxed(lean_object* v_sz_5751_, lean_object* v_i_5752_, lean_object* v_bs_5753_){
_start:
{
size_t v_sz_boxed_5754_; size_t v_i_boxed_5755_; lean_object* v_res_5756_; 
v_sz_boxed_5754_ = lean_unbox_usize(v_sz_5751_);
lean_dec(v_sz_5751_);
v_i_boxed_5755_ = lean_unbox_usize(v_i_5752_);
lean_dec(v_i_5752_);
v_res_5756_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4(v_sz_boxed_5754_, v_i_boxed_5755_, v_bs_5753_);
return v_res_5756_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg(lean_object* v_oldTraces_5757_, lean_object* v_data_5758_, lean_object* v_ref_5759_, lean_object* v_msg_5760_, lean_object* v___y_5761_, lean_object* v___y_5762_, lean_object* v___y_5763_, lean_object* v___y_5764_){
_start:
{
lean_object* v_toCold_5766_; lean_object* v_currRecDepth_5767_; lean_object* v_ref_5768_; uint16_t v_optionFlags_5769_; uint8_t v_suppressElabErrors_5770_; uint8_t v_checkDeprecated_5771_; uint8_t v_isRecordingDeps_5772_; lean_object* v_ref_5773_; lean_object* v___x_5774_; lean_object* v___x_5775_; lean_object* v_traceState_5776_; lean_object* v_traces_5777_; lean_object* v___x_5778_; size_t v_sz_5779_; size_t v___x_5780_; lean_object* v___x_5781_; lean_object* v_msg_5782_; lean_object* v___y_5783_; uint8_t v___y_5784_; lean_object* v___x_5785_; lean_object* v_traceState_5786_; lean_object* v_env_5787_; lean_object* v_nextMacroScope_5788_; lean_object* v_ngen_5789_; lean_object* v_auxDeclNGen_5790_; lean_object* v_cache_5791_; lean_object* v_recordedDeps_5792_; lean_object* v_messages_5793_; lean_object* v_infoState_5794_; lean_object* v_snapshotTasks_5795_; lean_object* v___x_5797_; uint8_t v_isShared_5798_; uint8_t v_isSharedCheck_5816_; 
v_toCold_5766_ = lean_ctor_get(v___y_5763_, 0);
v_currRecDepth_5767_ = lean_ctor_get(v___y_5763_, 1);
v_ref_5768_ = lean_ctor_get(v___y_5763_, 2);
v_optionFlags_5769_ = lean_ctor_get_uint16(v___y_5763_, sizeof(void*)*3);
v_suppressElabErrors_5770_ = lean_ctor_get_uint8(v___y_5763_, sizeof(void*)*3 + 2);
v_checkDeprecated_5771_ = lean_ctor_get_uint8(v___y_5763_, sizeof(void*)*3 + 3);
v_isRecordingDeps_5772_ = lean_ctor_get_uint8(v___y_5763_, sizeof(void*)*3 + 4);
v_ref_5773_ = l_Lean_replaceRef(v_ref_5759_, v_ref_5768_);
lean_inc(v_currRecDepth_5767_);
lean_inc_ref(v_toCold_5766_);
v___x_5774_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_5774_, 0, v_toCold_5766_);
lean_ctor_set(v___x_5774_, 1, v_currRecDepth_5767_);
lean_ctor_set(v___x_5774_, 2, v_ref_5773_);
lean_ctor_set_uint16(v___x_5774_, sizeof(void*)*3, v_optionFlags_5769_);
lean_ctor_set_uint8(v___x_5774_, sizeof(void*)*3 + 2, v_suppressElabErrors_5770_);
lean_ctor_set_uint8(v___x_5774_, sizeof(void*)*3 + 3, v_checkDeprecated_5771_);
lean_ctor_set_uint8(v___x_5774_, sizeof(void*)*3 + 4, v_isRecordingDeps_5772_);
v___x_5775_ = lean_st_ref_get(v___y_5764_);
v_traceState_5776_ = lean_ctor_get(v___x_5775_, 4);
lean_inc_ref(v_traceState_5776_);
lean_dec(v___x_5775_);
v_traces_5777_ = lean_ctor_get(v_traceState_5776_, 0);
lean_inc_ref(v_traces_5777_);
lean_dec_ref(v_traceState_5776_);
v___x_5778_ = l_Lean_PersistentArray_toArray___redArg(v_traces_5777_);
lean_dec_ref(v_traces_5777_);
v_sz_5779_ = lean_array_size(v___x_5778_);
v___x_5780_ = ((size_t)0ULL);
v___x_5781_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4(v_sz_5779_, v___x_5780_, v___x_5778_);
v_msg_5782_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_5782_, 0, v_data_5758_);
lean_ctor_set(v_msg_5782_, 1, v_msg_5760_);
lean_ctor_set(v_msg_5782_, 2, v___x_5781_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(v_msg_5782_, v___y_5761_, v___y_5762_, v___x_5774_, v___y_5764_);
v___y_5783_ = _res.v0;
v___y_5784_ = _res.v1;
}
lean_dec_ref_known(v___x_5774_, 3);
v___x_5785_ = lean_st_ref_take(v___y_5764_);
v_traceState_5786_ = lean_ctor_get(v___x_5785_, 4);
v_env_5787_ = lean_ctor_get(v___x_5785_, 0);
v_nextMacroScope_5788_ = lean_ctor_get(v___x_5785_, 1);
v_ngen_5789_ = lean_ctor_get(v___x_5785_, 2);
v_auxDeclNGen_5790_ = lean_ctor_get(v___x_5785_, 3);
v_cache_5791_ = lean_ctor_get(v___x_5785_, 5);
v_recordedDeps_5792_ = lean_ctor_get(v___x_5785_, 6);
v_messages_5793_ = lean_ctor_get(v___x_5785_, 7);
v_infoState_5794_ = lean_ctor_get(v___x_5785_, 8);
v_snapshotTasks_5795_ = lean_ctor_get(v___x_5785_, 9);
v_isSharedCheck_5816_ = !lean_is_exclusive(v___x_5785_);
if (v_isSharedCheck_5816_ == 0)
{
v___x_5797_ = v___x_5785_;
v_isShared_5798_ = v_isSharedCheck_5816_;
goto v_resetjp_5796_;
}
else
{
lean_inc(v_snapshotTasks_5795_);
lean_inc(v_infoState_5794_);
lean_inc(v_messages_5793_);
lean_inc(v_recordedDeps_5792_);
lean_inc(v_cache_5791_);
lean_inc(v_traceState_5786_);
lean_inc(v_auxDeclNGen_5790_);
lean_inc(v_ngen_5789_);
lean_inc(v_nextMacroScope_5788_);
lean_inc(v_env_5787_);
lean_dec(v___x_5785_);
v___x_5797_ = lean_box(0);
v_isShared_5798_ = v_isSharedCheck_5816_;
goto v_resetjp_5796_;
}
v_resetjp_5796_:
{
uint64_t v_tid_5799_; lean_object* v___x_5801_; uint8_t v_isShared_5802_; uint8_t v_isSharedCheck_5814_; 
v_tid_5799_ = lean_ctor_get_uint64(v_traceState_5786_, sizeof(void*)*1);
v_isSharedCheck_5814_ = !lean_is_exclusive(v_traceState_5786_);
if (v_isSharedCheck_5814_ == 0)
{
lean_object* v_unused_5815_; 
v_unused_5815_ = lean_ctor_get(v_traceState_5786_, 0);
lean_dec(v_unused_5815_);
v___x_5801_ = v_traceState_5786_;
v_isShared_5802_ = v_isSharedCheck_5814_;
goto v_resetjp_5800_;
}
else
{
lean_dec(v_traceState_5786_);
v___x_5801_ = lean_box(0);
v_isShared_5802_ = v_isSharedCheck_5814_;
goto v_resetjp_5800_;
}
v_resetjp_5800_:
{
lean_object* v___x_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___x_5807_; 
v___x_5803_ = lean_box(0);
v___x_5804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5804_, 0, v_ref_5759_);
lean_ctor_set(v___x_5804_, 1, v___y_5783_);
v___x_5805_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_5757_, v___x_5804_);
if (v_isShared_5802_ == 0)
{
lean_ctor_set(v___x_5801_, 0, v___x_5805_);
v___x_5807_ = v___x_5801_;
goto v_reusejp_5806_;
}
else
{
lean_object* v_reuseFailAlloc_5813_; 
v_reuseFailAlloc_5813_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5813_, 0, v___x_5805_);
lean_ctor_set_uint64(v_reuseFailAlloc_5813_, sizeof(void*)*1, v_tid_5799_);
v___x_5807_ = v_reuseFailAlloc_5813_;
goto v_reusejp_5806_;
}
v_reusejp_5806_:
{
lean_object* v___x_5809_; 
if (v_isShared_5798_ == 0)
{
lean_ctor_set(v___x_5797_, 4, v___x_5807_);
v___x_5809_ = v___x_5797_;
goto v_reusejp_5808_;
}
else
{
lean_object* v_reuseFailAlloc_5812_; 
v_reuseFailAlloc_5812_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5812_, 0, v_env_5787_);
lean_ctor_set(v_reuseFailAlloc_5812_, 1, v_nextMacroScope_5788_);
lean_ctor_set(v_reuseFailAlloc_5812_, 2, v_ngen_5789_);
lean_ctor_set(v_reuseFailAlloc_5812_, 3, v_auxDeclNGen_5790_);
lean_ctor_set(v_reuseFailAlloc_5812_, 4, v___x_5807_);
lean_ctor_set(v_reuseFailAlloc_5812_, 5, v_cache_5791_);
lean_ctor_set(v_reuseFailAlloc_5812_, 6, v_recordedDeps_5792_);
lean_ctor_set(v_reuseFailAlloc_5812_, 7, v_messages_5793_);
lean_ctor_set(v_reuseFailAlloc_5812_, 8, v_infoState_5794_);
lean_ctor_set(v_reuseFailAlloc_5812_, 9, v_snapshotTasks_5795_);
v___x_5809_ = v_reuseFailAlloc_5812_;
goto v_reusejp_5808_;
}
v_reusejp_5808_:
{
lean_object* v___x_5810_; uint8_t v_tag_5811_; 
v___x_5810_ = lean_st_ref_put(v___y_5764_, v___x_5809_);
v_tag_5811_ = 0;
struct lean_results_1 _res = {v___x_5803_, v_tag_5811_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg___boxed(lean_object* v_oldTraces_5817_, lean_object* v_data_5818_, lean_object* v_ref_5819_, lean_object* v_msg_5820_, lean_object* v___y_5821_, lean_object* v___y_5822_, lean_object* v___y_5823_, lean_object* v___y_5824_, lean_object* v___y_5825_){
_start:
{
lean_object* v_res_5826_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg(v_oldTraces_5817_, v_data_5818_, v_ref_5819_, v_msg_5820_, v___y_5821_, v___y_5822_, v___y_5823_, v___y_5824_);
v_res_5826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5826_, 0, _res.v0);
}
lean_dec(v___y_5824_);
lean_dec_ref(v___y_5823_);
lean_dec(v___y_5822_);
lean_dec_ref(v___y_5821_);
return v_res_5826_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1(void){
_start:
{
lean_object* v___x_5828_; lean_object* v___x_5829_; 
v___x_5828_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__0));
v___x_5829_ = l_Lean_stringToMessageData(v___x_5828_);
return v___x_5829_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3(lean_object* v_cls_5830_, uint8_t v_collapsed_5831_, lean_object* v_tag_5832_, lean_object* v_opts_5833_, uint8_t v_clsEnabled_5834_, lean_object* v_oldTraces_5835_, lean_object* v_msg_5836_, lean_object* v_resStartStop_5837_, lean_object* v___y_5838_, lean_object* v___y_5839_, lean_object* v___y_5840_, lean_object* v___y_5841_, lean_object* v___y_5842_, lean_object* v___y_5843_, lean_object* v___y_5844_, lean_object* v___y_5845_, lean_object* v___y_5846_, lean_object* v___y_5847_, lean_object* v___y_5848_){
_start:
{
lean_object* v_fst_5850_; lean_object* v_snd_5851_; lean_object* v___y_5853_; lean_object* v___y_5854_; lean_object* v_data_5855_; lean_object* v_fst_5861_; lean_object* v_snd_5862_; lean_object* v___x_5863_; uint8_t v___x_5864_; lean_object* v___y_5866_; lean_object* v_a_5867_; uint8_t v___y_5882_; double v___y_5915_; 
v_fst_5850_ = lean_ctor_get(v_resStartStop_5837_, 0);
lean_inc(v_fst_5850_);
v_snd_5851_ = lean_ctor_get(v_resStartStop_5837_, 1);
lean_inc(v_snd_5851_);
lean_dec_ref(v_resStartStop_5837_);
v_fst_5861_ = lean_ctor_get(v_snd_5851_, 0);
lean_inc(v_fst_5861_);
v_snd_5862_ = lean_ctor_get(v_snd_5851_, 1);
lean_inc(v_snd_5862_);
lean_dec(v_snd_5851_);
v___x_5863_ = l_Lean_trace_profiler;
v___x_5864_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(v_opts_5833_, v___x_5863_);
if (v___x_5864_ == 0)
{
v___y_5882_ = v___x_5864_;
goto v___jp_5881_;
}
else
{
lean_object* v___x_5920_; uint8_t v___x_5921_; 
v___x_5920_ = l_Lean_trace_profiler_useHeartbeats;
v___x_5921_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(v_opts_5833_, v___x_5920_);
if (v___x_5921_ == 0)
{
lean_object* v___x_5922_; lean_object* v___x_5923_; double v___x_5924_; double v___x_5925_; double v___x_5926_; 
v___x_5922_ = l_Lean_trace_profiler_threshold;
v___x_5923_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6(v_opts_5833_, v___x_5922_);
v___x_5924_ = lean_float_of_nat(v___x_5923_);
lean_dec(v___x_5923_);
v___x_5925_ = lean_float_of_bits(4652007308841189376ULL);
v___x_5926_ = lean_float_div(v___x_5924_, v___x_5925_);
v___y_5915_ = v___x_5926_;
goto v___jp_5914_;
}
else
{
lean_object* v___x_5927_; lean_object* v___x_5928_; double v___x_5929_; 
v___x_5927_ = l_Lean_trace_profiler_threshold;
v___x_5928_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6(v_opts_5833_, v___x_5927_);
v___x_5929_ = lean_float_of_nat(v___x_5928_);
lean_dec(v___x_5928_);
v___y_5915_ = v___x_5929_;
goto v___jp_5914_;
}
}
v___jp_5852_:
{
lean_object* v___y_5856_; uint8_t v___y_5857_; 
lean_inc(v___y_5854_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg(v_oldTraces_5835_, v_data_5855_, v___y_5854_, v___y_5853_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_);
v___y_5856_ = _res.v0;
v___y_5857_ = _res.v1;
}
if (v___y_5857_ == 0)
{
lean_object* v___y_5858_; uint8_t v___y_5859_; 
lean_dec(v___y_5856_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(v_fst_5850_);
v___y_5858_ = _res.v0;
v___y_5859_ = _res.v1;
}
lean_dec(v_fst_5850_);
struct lean_results_1 _res = {v___y_5858_, v___y_5859_};
return _res;
}
else
{
uint8_t v_tag_5860_; 
lean_dec(v_fst_5850_);
v_tag_5860_ = 1;
struct lean_results_1 _res = {v___y_5856_, v_tag_5860_};
return _res;
}
}
v___jp_5865_:
{
uint8_t v_result_5868_; lean_object* v___x_5869_; lean_object* v___x_5870_; double v___x_5871_; lean_object* v_data_5872_; 
v_result_5868_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5(v_fst_5850_);
v___x_5869_ = lean_box(v_result_5868_);
v___x_5870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5870_, 0, v___x_5869_);
v___x_5871_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_5832_);
lean_inc_ref(v___x_5870_);
lean_inc(v_cls_5830_);
v_data_5872_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_5872_, 0, v_cls_5830_);
lean_ctor_set(v_data_5872_, 1, v___x_5870_);
lean_ctor_set(v_data_5872_, 2, v_tag_5832_);
lean_ctor_set_float(v_data_5872_, sizeof(void*)*3, v___x_5871_);
lean_ctor_set_float(v_data_5872_, sizeof(void*)*3 + 8, v___x_5871_);
lean_ctor_set_uint8(v_data_5872_, sizeof(void*)*3 + 16, v_collapsed_5831_);
if (v___x_5864_ == 0)
{
lean_dec_ref_known(v___x_5870_, 1);
lean_dec(v_snd_5862_);
lean_dec(v_fst_5861_);
lean_dec_ref(v_tag_5832_);
lean_dec(v_cls_5830_);
v___y_5853_ = v_a_5867_;
v___y_5854_ = v___y_5866_;
v_data_5855_ = v_data_5872_;
goto v___jp_5852_;
}
else
{
lean_object* v_data_5873_; double v___x_5874_; double v___x_5875_; 
lean_dec_ref_known(v_data_5872_, 3);
v_data_5873_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_5873_, 0, v_cls_5830_);
lean_ctor_set(v_data_5873_, 1, v___x_5870_);
lean_ctor_set(v_data_5873_, 2, v_tag_5832_);
v___x_5874_ = lean_unbox_float(v_fst_5861_);
lean_dec(v_fst_5861_);
lean_ctor_set_float(v_data_5873_, sizeof(void*)*3, v___x_5874_);
v___x_5875_ = lean_unbox_float(v_snd_5862_);
lean_dec(v_snd_5862_);
lean_ctor_set_float(v_data_5873_, sizeof(void*)*3 + 8, v___x_5875_);
lean_ctor_set_uint8(v_data_5873_, sizeof(void*)*3 + 16, v_collapsed_5831_);
v___y_5853_ = v_a_5867_;
v___y_5854_ = v___y_5866_;
v_data_5855_ = v_data_5873_;
goto v___jp_5852_;
}
}
v___jp_5876_:
{
lean_object* v_ref_5877_; lean_object* v___x_5878_; 
v_ref_5877_ = lean_ctor_get(v___y_5847_, 2);
lean_inc(v___y_5848_);
lean_inc_ref(v___y_5847_);
lean_inc(v___y_5846_);
lean_inc_ref(v___y_5845_);
lean_inc(v___y_5844_);
lean_inc_ref(v___y_5843_);
lean_inc(v___y_5842_);
lean_inc_ref(v___y_5841_);
lean_inc(v___y_5840_);
lean_inc(v___y_5839_);
lean_inc_ref(v___y_5838_);
lean_inc(v_fst_5850_);
v___x_5878_ = lean_apply_13(v_msg_5836_, v_fst_5850_, v___y_5838_, v___y_5839_, v___y_5840_, v___y_5841_, v___y_5842_, v___y_5843_, v___y_5844_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_, lean_box(0));
if (lean_ptr_tag(v___x_5878_) == 0)
{
lean_object* v_a_5879_; 
v_a_5879_ = lean_ctor_get(v___x_5878_, 0);
lean_inc(v_a_5879_);
lean_dec_ref_known(v___x_5878_, 1);
v___y_5866_ = v_ref_5877_;
v_a_5867_ = v_a_5879_;
goto v___jp_5865_;
}
else
{
lean_object* v___x_5880_; 
lean_dec_ref_known(v___x_5878_, 1);
v___x_5880_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1);
v___y_5866_ = v_ref_5877_;
v_a_5867_ = v___x_5880_;
goto v___jp_5865_;
}
}
v___jp_5881_:
{
if (v_clsEnabled_5834_ == 0)
{
if (v___y_5882_ == 0)
{
lean_object* v___x_5883_; lean_object* v_traceState_5884_; lean_object* v_env_5885_; lean_object* v_nextMacroScope_5886_; lean_object* v_ngen_5887_; lean_object* v_auxDeclNGen_5888_; lean_object* v_cache_5889_; lean_object* v_recordedDeps_5890_; lean_object* v_messages_5891_; lean_object* v_infoState_5892_; lean_object* v_snapshotTasks_5893_; lean_object* v___x_5895_; uint8_t v_isShared_5896_; uint8_t v_isSharedCheck_5913_; 
lean_dec(v_snd_5862_);
lean_dec(v_fst_5861_);
lean_dec_ref(v_msg_5836_);
lean_dec_ref(v_tag_5832_);
lean_dec(v_cls_5830_);
v___x_5883_ = lean_st_ref_take(v___y_5848_);
v_traceState_5884_ = lean_ctor_get(v___x_5883_, 4);
v_env_5885_ = lean_ctor_get(v___x_5883_, 0);
v_nextMacroScope_5886_ = lean_ctor_get(v___x_5883_, 1);
v_ngen_5887_ = lean_ctor_get(v___x_5883_, 2);
v_auxDeclNGen_5888_ = lean_ctor_get(v___x_5883_, 3);
v_cache_5889_ = lean_ctor_get(v___x_5883_, 5);
v_recordedDeps_5890_ = lean_ctor_get(v___x_5883_, 6);
v_messages_5891_ = lean_ctor_get(v___x_5883_, 7);
v_infoState_5892_ = lean_ctor_get(v___x_5883_, 8);
v_snapshotTasks_5893_ = lean_ctor_get(v___x_5883_, 9);
v_isSharedCheck_5913_ = !lean_is_exclusive(v___x_5883_);
if (v_isSharedCheck_5913_ == 0)
{
v___x_5895_ = v___x_5883_;
v_isShared_5896_ = v_isSharedCheck_5913_;
goto v_resetjp_5894_;
}
else
{
lean_inc(v_snapshotTasks_5893_);
lean_inc(v_infoState_5892_);
lean_inc(v_messages_5891_);
lean_inc(v_recordedDeps_5890_);
lean_inc(v_cache_5889_);
lean_inc(v_traceState_5884_);
lean_inc(v_auxDeclNGen_5888_);
lean_inc(v_ngen_5887_);
lean_inc(v_nextMacroScope_5886_);
lean_inc(v_env_5885_);
lean_dec(v___x_5883_);
v___x_5895_ = lean_box(0);
v_isShared_5896_ = v_isSharedCheck_5913_;
goto v_resetjp_5894_;
}
v_resetjp_5894_:
{
uint64_t v_tid_5897_; lean_object* v_traces_5898_; lean_object* v___x_5900_; uint8_t v_isShared_5901_; uint8_t v_isSharedCheck_5912_; 
v_tid_5897_ = lean_ctor_get_uint64(v_traceState_5884_, sizeof(void*)*1);
v_traces_5898_ = lean_ctor_get(v_traceState_5884_, 0);
v_isSharedCheck_5912_ = !lean_is_exclusive(v_traceState_5884_);
if (v_isSharedCheck_5912_ == 0)
{
v___x_5900_ = v_traceState_5884_;
v_isShared_5901_ = v_isSharedCheck_5912_;
goto v_resetjp_5899_;
}
else
{
lean_inc(v_traces_5898_);
lean_dec(v_traceState_5884_);
v___x_5900_ = lean_box(0);
v_isShared_5901_ = v_isSharedCheck_5912_;
goto v_resetjp_5899_;
}
v_resetjp_5899_:
{
lean_object* v___x_5902_; lean_object* v___x_5904_; 
v___x_5902_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_5835_, v_traces_5898_);
lean_dec_ref(v_traces_5898_);
if (v_isShared_5901_ == 0)
{
lean_ctor_set(v___x_5900_, 0, v___x_5902_);
v___x_5904_ = v___x_5900_;
goto v_reusejp_5903_;
}
else
{
lean_object* v_reuseFailAlloc_5911_; 
v_reuseFailAlloc_5911_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5911_, 0, v___x_5902_);
lean_ctor_set_uint64(v_reuseFailAlloc_5911_, sizeof(void*)*1, v_tid_5897_);
v___x_5904_ = v_reuseFailAlloc_5911_;
goto v_reusejp_5903_;
}
v_reusejp_5903_:
{
lean_object* v___x_5906_; 
if (v_isShared_5896_ == 0)
{
lean_ctor_set(v___x_5895_, 4, v___x_5904_);
v___x_5906_ = v___x_5895_;
goto v_reusejp_5905_;
}
else
{
lean_object* v_reuseFailAlloc_5910_; 
v_reuseFailAlloc_5910_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5910_, 0, v_env_5885_);
lean_ctor_set(v_reuseFailAlloc_5910_, 1, v_nextMacroScope_5886_);
lean_ctor_set(v_reuseFailAlloc_5910_, 2, v_ngen_5887_);
lean_ctor_set(v_reuseFailAlloc_5910_, 3, v_auxDeclNGen_5888_);
lean_ctor_set(v_reuseFailAlloc_5910_, 4, v___x_5904_);
lean_ctor_set(v_reuseFailAlloc_5910_, 5, v_cache_5889_);
lean_ctor_set(v_reuseFailAlloc_5910_, 6, v_recordedDeps_5890_);
lean_ctor_set(v_reuseFailAlloc_5910_, 7, v_messages_5891_);
lean_ctor_set(v_reuseFailAlloc_5910_, 8, v_infoState_5892_);
lean_ctor_set(v_reuseFailAlloc_5910_, 9, v_snapshotTasks_5893_);
v___x_5906_ = v_reuseFailAlloc_5910_;
goto v_reusejp_5905_;
}
v_reusejp_5905_:
{
lean_object* v___x_5907_; lean_object* v___y_5908_; uint8_t v___y_5909_; 
v___x_5907_ = lean_st_ref_put(v___y_5848_, v___x_5906_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(v_fst_5850_);
v___y_5908_ = _res.v0;
v___y_5909_ = _res.v1;
}
lean_dec(v_fst_5850_);
struct lean_results_1 _res = {v___y_5908_, v___y_5909_};
return _res;
}
}
}
}
}
else
{
goto v___jp_5876_;
}
}
else
{
goto v___jp_5876_;
}
}
v___jp_5914_:
{
double v___x_5916_; double v___x_5917_; double v___x_5918_; uint8_t v___x_5919_; 
v___x_5916_ = lean_unbox_float(v_snd_5862_);
v___x_5917_ = lean_unbox_float(v_fst_5861_);
v___x_5918_ = lean_float_sub(v___x_5916_, v___x_5917_);
v___x_5919_ = lean_float_decLt(v___y_5915_, v___x_5918_);
v___y_5882_ = v___x_5919_;
goto v___jp_5881_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___boxed(lean_object** _args){
lean_object* v_cls_5930_ = _args[0];
lean_object* v_collapsed_5931_ = _args[1];
lean_object* v_tag_5932_ = _args[2];
lean_object* v_opts_5933_ = _args[3];
lean_object* v_clsEnabled_5934_ = _args[4];
lean_object* v_oldTraces_5935_ = _args[5];
lean_object* v_msg_5936_ = _args[6];
lean_object* v_resStartStop_5937_ = _args[7];
lean_object* v___y_5938_ = _args[8];
lean_object* v___y_5939_ = _args[9];
lean_object* v___y_5940_ = _args[10];
lean_object* v___y_5941_ = _args[11];
lean_object* v___y_5942_ = _args[12];
lean_object* v___y_5943_ = _args[13];
lean_object* v___y_5944_ = _args[14];
lean_object* v___y_5945_ = _args[15];
lean_object* v___y_5946_ = _args[16];
lean_object* v___y_5947_ = _args[17];
lean_object* v___y_5948_ = _args[18];
lean_object* v___y_5949_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_5950_; uint8_t v_clsEnabled_boxed_5951_; lean_object* v_res_5952_; 
v_collapsed_boxed_5950_ = lean_unbox(v_collapsed_5931_);
v_clsEnabled_boxed_5951_ = lean_unbox(v_clsEnabled_5934_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3(v_cls_5930_, v_collapsed_boxed_5950_, v_tag_5932_, v_opts_5933_, v_clsEnabled_boxed_5951_, v_oldTraces_5935_, v_msg_5936_, v_resStartStop_5937_, v___y_5938_, v___y_5939_, v___y_5940_, v___y_5941_, v___y_5942_, v___y_5943_, v___y_5944_, v___y_5945_, v___y_5946_, v___y_5947_, v___y_5948_);
v_res_5952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5952_, 0, _res.v0);
}
lean_dec(v___y_5948_);
lean_dec_ref(v___y_5947_);
lean_dec(v___y_5946_);
lean_dec_ref(v___y_5945_);
lean_dec(v___y_5944_);
lean_dec_ref(v___y_5943_);
lean_dec(v___y_5942_);
lean_dec_ref(v___y_5941_);
lean_dec(v___y_5940_);
lean_dec(v___y_5939_);
lean_dec_ref(v___y_5938_);
lean_dec_ref(v_opts_5933_);
return v_res_5952_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2(void){
_start:
{
lean_object* v___x_5957_; lean_object* v___x_5958_; 
v___x_5957_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__1));
v___x_5958_ = l_Lean_stringToMessageData(v___x_5957_);
return v___x_5958_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg(lean_object* v_as_x27_5959_, lean_object* v_b_5960_, lean_object* v___y_5961_, lean_object* v___y_5962_, lean_object* v___y_5963_, lean_object* v___y_5964_, lean_object* v___y_5965_, lean_object* v___y_5966_, lean_object* v___y_5967_, lean_object* v___y_5968_, lean_object* v___y_5969_, lean_object* v___y_5970_, lean_object* v___y_5971_){
_start:
{
if (!lean_is_scalar(v_as_x27_5959_))
{
lean_object* v_head_5974_; lean_object* v_toCold_5975_; lean_object* v_options_5976_; lean_object* v_tail_5977_; lean_object* v_name_5978_; lean_object* v_run_x27_5979_; lean_object* v_inheritedTraceOptions_5980_; uint8_t v_hasTrace_5981_; lean_object* v___x_5982_; uint8_t v___y_5984_; lean_object* v___x_5989_; lean_object* v___y_5991_; 
lean_dec_ref(v_b_5960_);
v_head_5974_ = lean_ctor_get(v_as_x27_5959_, 0);
v_toCold_5975_ = lean_ctor_get(v___y_5970_, 0);
v_options_5976_ = lean_ctor_get(v_toCold_5975_, 2);
v_tail_5977_ = lean_ctor_get(v_as_x27_5959_, 1);
v_name_5978_ = lean_ctor_get(v_head_5974_, 0);
v_run_x27_5979_ = lean_ctor_get(v_head_5974_, 1);
v_inheritedTraceOptions_5980_ = lean_ctor_get(v_toCold_5975_, 11);
v_hasTrace_5981_ = lean_ctor_get_uint8(v_options_5976_, sizeof(void*)*1);
v___x_5982_ = lean_box(0);
v___x_5989_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__0));
if (v_hasTrace_5981_ == 0)
{
lean_object* v___x_6008_; 
lean_inc_ref(v_run_x27_5979_);
lean_inc(v___y_5971_);
lean_inc_ref(v___y_5970_);
lean_inc(v___y_5969_);
lean_inc_ref(v___y_5968_);
lean_inc(v___y_5967_);
lean_inc_ref(v___y_5966_);
lean_inc(v___y_5965_);
lean_inc_ref(v___y_5964_);
lean_inc(v___y_5963_);
lean_inc(v___y_5962_);
lean_inc_ref(v___y_5961_);
v___x_6008_ = lean_apply_12(v_run_x27_5979_, v___y_5961_, v___y_5962_, v___y_5963_, v___y_5964_, v___y_5965_, v___y_5966_, v___y_5967_, v___y_5968_, v___y_5969_, v___y_5970_, v___y_5971_, lean_box(0));
v___y_5991_ = v___x_6008_;
goto v___jp_5990_;
}
else
{
lean_object* v___f_6009_; lean_object* v___x_6010_; lean_object* v___x_6011_; lean_object* v___x_6012_; uint8_t v___x_6013_; lean_object* v___y_6015_; lean_object* v___y_6016_; lean_object* v_a_6017_; lean_object* v___y_6030_; lean_object* v___y_6031_; lean_object* v_a_6032_; 
lean_inc(v_name_5978_);
v___f_6009_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___boxed), 14, 1);
lean_closure_set(v___f_6009_, 0, v_name_5978_);
v___x_6010_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_6011_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0));
v___x_6012_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_6013_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5980_, v_options_5976_, v___x_6012_);
if (v___x_6013_ == 0)
{
lean_object* v___x_6082_; uint8_t v___x_6083_; 
v___x_6082_ = l_Lean_trace_profiler;
v___x_6083_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(v_options_5976_, v___x_6082_);
if (v___x_6083_ == 0)
{
lean_object* v___x_6084_; 
lean_dec_ref(v___f_6009_);
lean_inc_ref(v_run_x27_5979_);
lean_inc(v___y_5971_);
lean_inc_ref(v___y_5970_);
lean_inc(v___y_5969_);
lean_inc_ref(v___y_5968_);
lean_inc(v___y_5967_);
lean_inc_ref(v___y_5966_);
lean_inc(v___y_5965_);
lean_inc_ref(v___y_5964_);
lean_inc(v___y_5963_);
lean_inc(v___y_5962_);
lean_inc_ref(v___y_5961_);
v___x_6084_ = lean_apply_12(v_run_x27_5979_, v___y_5961_, v___y_5962_, v___y_5963_, v___y_5964_, v___y_5965_, v___y_5966_, v___y_5967_, v___y_5968_, v___y_5969_, v___y_5970_, v___y_5971_, lean_box(0));
v___y_5991_ = v___x_6084_;
goto v___jp_5990_;
}
else
{
goto v___jp_6041_;
}
}
else
{
goto v___jp_6041_;
}
v___jp_6014_:
{
lean_object* v___x_6018_; double v___x_6019_; double v___x_6020_; double v___x_6021_; double v___x_6022_; double v___x_6023_; lean_object* v___x_6024_; lean_object* v___x_6025_; lean_object* v___x_6026_; lean_object* v___x_6027_; lean_object* v___x_6028_; 
v___x_6018_ = lean_io_mono_nanos_now();
v___x_6019_ = lean_float_of_nat(v___y_6016_);
lean_dec(v___y_6016_);
v___x_6020_ = lean_float_of_bits(4741671816366391296ULL);
v___x_6021_ = lean_float_div(v___x_6019_, v___x_6020_);
v___x_6022_ = lean_float_of_nat(v___x_6018_);
lean_dec(v___x_6018_);
v___x_6023_ = lean_float_div(v___x_6022_, v___x_6020_);
v___x_6024_ = lean_box_float(v___x_6021_);
v___x_6025_ = lean_box_float(v___x_6023_);
v___x_6026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6026_, 0, v___x_6024_);
lean_ctor_set(v___x_6026_, 1, v___x_6025_);
v___x_6027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6027_, 0, v_a_6017_);
lean_ctor_set(v___x_6027_, 1, v___x_6026_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3(v___x_6010_, v_hasTrace_5981_, v___x_6011_, v_options_5976_, v___x_6013_, v___y_6015_, v___f_6009_, v___x_6027_, v___y_5961_, v___y_5962_, v___y_5963_, v___y_5964_, v___y_5965_, v___y_5966_, v___y_5967_, v___y_5968_, v___y_5969_, v___y_5970_, v___y_5971_);
v___x_6028_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_6028_, 0, _res.v0);
}
v___y_5991_ = v___x_6028_;
goto v___jp_5990_;
}
v___jp_6029_:
{
lean_object* v___x_6033_; double v___x_6034_; double v___x_6035_; lean_object* v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; lean_object* v___x_6039_; lean_object* v___x_6040_; 
v___x_6033_ = lean_io_get_num_heartbeats();
v___x_6034_ = lean_float_of_nat(v___y_6031_);
lean_dec(v___y_6031_);
v___x_6035_ = lean_float_of_nat(v___x_6033_);
lean_dec(v___x_6033_);
v___x_6036_ = lean_box_float(v___x_6034_);
v___x_6037_ = lean_box_float(v___x_6035_);
v___x_6038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6038_, 0, v___x_6036_);
lean_ctor_set(v___x_6038_, 1, v___x_6037_);
v___x_6039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6039_, 0, v_a_6032_);
lean_ctor_set(v___x_6039_, 1, v___x_6038_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3(v___x_6010_, v_hasTrace_5981_, v___x_6011_, v_options_5976_, v___x_6013_, v___y_6030_, v___f_6009_, v___x_6039_, v___y_5961_, v___y_5962_, v___y_5963_, v___y_5964_, v___y_5965_, v___y_5966_, v___y_5967_, v___y_5968_, v___y_5969_, v___y_5970_, v___y_5971_);
v___x_6040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_6040_, 0, _res.v0);
}
v___y_5991_ = v___x_6040_;
goto v___jp_5990_;
}
v___jp_6041_:
{
lean_object* v___y_6042_; uint8_t v___y_6043_; lean_object* v___x_6044_; uint8_t v___x_6045_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg(v___y_5971_);
v___y_6042_ = _res.v0;
v___y_6043_ = _res.v1;
}
v___x_6044_ = l_Lean_trace_profiler_useHeartbeats;
v___x_6045_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(v_options_5976_, v___x_6044_);
if (v___x_6045_ == 0)
{
lean_object* v___x_6046_; lean_object* v___x_6047_; 
v___x_6046_ = lean_io_mono_nanos_now();
lean_inc_ref(v_run_x27_5979_);
lean_inc(v___y_5971_);
lean_inc_ref(v___y_5970_);
lean_inc(v___y_5969_);
lean_inc_ref(v___y_5968_);
lean_inc(v___y_5967_);
lean_inc_ref(v___y_5966_);
lean_inc(v___y_5965_);
lean_inc_ref(v___y_5964_);
lean_inc(v___y_5963_);
lean_inc(v___y_5962_);
lean_inc_ref(v___y_5961_);
v___x_6047_ = lean_apply_12(v_run_x27_5979_, v___y_5961_, v___y_5962_, v___y_5963_, v___y_5964_, v___y_5965_, v___y_5966_, v___y_5967_, v___y_5968_, v___y_5969_, v___y_5970_, v___y_5971_, lean_box(0));
if (lean_ptr_tag(v___x_6047_) == 0)
{
lean_object* v_a_6048_; lean_object* v___x_6050_; uint8_t v_isShared_6051_; uint8_t v_isSharedCheck_6055_; 
v_a_6048_ = lean_ctor_get(v___x_6047_, 0);
v_isSharedCheck_6055_ = !lean_is_exclusive(v___x_6047_);
if (v_isSharedCheck_6055_ == 0)
{
v___x_6050_ = v___x_6047_;
v_isShared_6051_ = v_isSharedCheck_6055_;
goto v_resetjp_6049_;
}
else
{
lean_inc(v_a_6048_);
lean_dec(v___x_6047_);
v___x_6050_ = lean_box(0);
v_isShared_6051_ = v_isSharedCheck_6055_;
goto v_resetjp_6049_;
}
v_resetjp_6049_:
{
lean_object* v___x_6053_; 
if (v_isShared_6051_ == 0)
{
lean_ctor_set_tag(v___x_6050_, 1);
v___x_6053_ = v___x_6050_;
goto v_reusejp_6052_;
}
else
{
lean_object* v_reuseFailAlloc_6054_; 
v_reuseFailAlloc_6054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6054_, 0, v_a_6048_);
v___x_6053_ = v_reuseFailAlloc_6054_;
goto v_reusejp_6052_;
}
v_reusejp_6052_:
{
v___y_6015_ = v___y_6042_;
v___y_6016_ = v___x_6046_;
v_a_6017_ = v___x_6053_;
goto v___jp_6014_;
}
}
}
else
{
lean_object* v_a_6056_; lean_object* v___x_6058_; uint8_t v_isShared_6059_; uint8_t v_isSharedCheck_6063_; 
v_a_6056_ = lean_ctor_get(v___x_6047_, 0);
v_isSharedCheck_6063_ = !lean_is_exclusive(v___x_6047_);
if (v_isSharedCheck_6063_ == 0)
{
v___x_6058_ = v___x_6047_;
v_isShared_6059_ = v_isSharedCheck_6063_;
goto v_resetjp_6057_;
}
else
{
lean_inc(v_a_6056_);
lean_dec(v___x_6047_);
v___x_6058_ = lean_box(0);
v_isShared_6059_ = v_isSharedCheck_6063_;
goto v_resetjp_6057_;
}
v_resetjp_6057_:
{
lean_object* v___x_6061_; 
if (v_isShared_6059_ == 0)
{
lean_ctor_set_tag(v___x_6058_, 0);
v___x_6061_ = v___x_6058_;
goto v_reusejp_6060_;
}
else
{
lean_object* v_reuseFailAlloc_6062_; 
v_reuseFailAlloc_6062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6062_, 0, v_a_6056_);
v___x_6061_ = v_reuseFailAlloc_6062_;
goto v_reusejp_6060_;
}
v_reusejp_6060_:
{
v___y_6015_ = v___y_6042_;
v___y_6016_ = v___x_6046_;
v_a_6017_ = v___x_6061_;
goto v___jp_6014_;
}
}
}
}
else
{
lean_object* v___x_6064_; lean_object* v___x_6065_; 
v___x_6064_ = lean_io_get_num_heartbeats();
lean_inc_ref(v_run_x27_5979_);
lean_inc(v___y_5971_);
lean_inc_ref(v___y_5970_);
lean_inc(v___y_5969_);
lean_inc_ref(v___y_5968_);
lean_inc(v___y_5967_);
lean_inc_ref(v___y_5966_);
lean_inc(v___y_5965_);
lean_inc_ref(v___y_5964_);
lean_inc(v___y_5963_);
lean_inc(v___y_5962_);
lean_inc_ref(v___y_5961_);
v___x_6065_ = lean_apply_12(v_run_x27_5979_, v___y_5961_, v___y_5962_, v___y_5963_, v___y_5964_, v___y_5965_, v___y_5966_, v___y_5967_, v___y_5968_, v___y_5969_, v___y_5970_, v___y_5971_, lean_box(0));
if (lean_ptr_tag(v___x_6065_) == 0)
{
lean_object* v_a_6066_; lean_object* v___x_6068_; uint8_t v_isShared_6069_; uint8_t v_isSharedCheck_6073_; 
v_a_6066_ = lean_ctor_get(v___x_6065_, 0);
v_isSharedCheck_6073_ = !lean_is_exclusive(v___x_6065_);
if (v_isSharedCheck_6073_ == 0)
{
v___x_6068_ = v___x_6065_;
v_isShared_6069_ = v_isSharedCheck_6073_;
goto v_resetjp_6067_;
}
else
{
lean_inc(v_a_6066_);
lean_dec(v___x_6065_);
v___x_6068_ = lean_box(0);
v_isShared_6069_ = v_isSharedCheck_6073_;
goto v_resetjp_6067_;
}
v_resetjp_6067_:
{
lean_object* v___x_6071_; 
if (v_isShared_6069_ == 0)
{
lean_ctor_set_tag(v___x_6068_, 1);
v___x_6071_ = v___x_6068_;
goto v_reusejp_6070_;
}
else
{
lean_object* v_reuseFailAlloc_6072_; 
v_reuseFailAlloc_6072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6072_, 0, v_a_6066_);
v___x_6071_ = v_reuseFailAlloc_6072_;
goto v_reusejp_6070_;
}
v_reusejp_6070_:
{
v___y_6030_ = v___y_6042_;
v___y_6031_ = v___x_6064_;
v_a_6032_ = v___x_6071_;
goto v___jp_6029_;
}
}
}
else
{
lean_object* v_a_6074_; lean_object* v___x_6076_; uint8_t v_isShared_6077_; uint8_t v_isSharedCheck_6081_; 
v_a_6074_ = lean_ctor_get(v___x_6065_, 0);
v_isSharedCheck_6081_ = !lean_is_exclusive(v___x_6065_);
if (v_isSharedCheck_6081_ == 0)
{
v___x_6076_ = v___x_6065_;
v_isShared_6077_ = v_isSharedCheck_6081_;
goto v_resetjp_6075_;
}
else
{
lean_inc(v_a_6074_);
lean_dec(v___x_6065_);
v___x_6076_ = lean_box(0);
v_isShared_6077_ = v_isSharedCheck_6081_;
goto v_resetjp_6075_;
}
v_resetjp_6075_:
{
lean_object* v___x_6079_; 
if (v_isShared_6077_ == 0)
{
lean_ctor_set_tag(v___x_6076_, 0);
v___x_6079_ = v___x_6076_;
goto v_reusejp_6078_;
}
else
{
lean_object* v_reuseFailAlloc_6080_; 
v_reuseFailAlloc_6080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6080_, 0, v_a_6074_);
v___x_6079_ = v_reuseFailAlloc_6080_;
goto v_reusejp_6078_;
}
v_reusejp_6078_:
{
v___y_6030_ = v___y_6042_;
v___y_6031_ = v___x_6064_;
v_a_6032_ = v___x_6079_;
goto v___jp_6029_;
}
}
}
}
}
}
v___jp_5983_:
{
lean_object* v___x_5985_; lean_object* v___x_5986_; lean_object* v___x_5987_; uint8_t v_tag_5988_; 
v___x_5985_ = lean_box(v___y_5984_);
v___x_5986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5986_, 0, v___x_5985_);
v___x_5987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5987_, 0, v___x_5986_);
lean_ctor_set(v___x_5987_, 1, v___x_5982_);
v_tag_5988_ = 0;
struct lean_results_1 _res = {v___x_5987_, v_tag_5988_};
return _res;
}
v___jp_5990_:
{
if (lean_ptr_tag(v___y_5991_) == 0)
{
lean_object* v_a_5992_; uint8_t v___x_5993_; 
v_a_5992_ = lean_ctor_get(v___y_5991_, 0);
lean_inc(v_a_5992_);
lean_dec_ref_known(v___y_5991_, 1);
v___x_5993_ = lean_unbox(v_a_5992_);
if (v___x_5993_ == 0)
{
lean_dec(v_a_5992_);
v_as_x27_5959_ = v_tail_5977_;
v_b_5960_ = v___x_5989_;
goto _start;
}
else
{
if (v_hasTrace_5981_ == 0)
{
uint8_t v___x_5996_; 
v___x_5996_ = lean_unbox(v_a_5992_);
lean_dec(v_a_5992_);
v___y_5984_ = v___x_5996_;
goto v___jp_5983_;
}
else
{
lean_object* v___x_5997_; lean_object* v___x_5998_; uint8_t v___x_5999_; 
v___x_5997_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_5998_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_5999_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5980_, v_options_5976_, v___x_5998_);
if (v___x_5999_ == 0)
{
uint8_t v___x_6000_; 
v___x_6000_ = lean_unbox(v_a_5992_);
lean_dec(v_a_5992_);
v___y_5984_ = v___x_6000_;
goto v___jp_5983_;
}
else
{
lean_object* v___x_6001_; lean_object* v___y_6002_; uint8_t v___y_6003_; 
v___x_6001_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(v___x_5997_, v___x_6001_, v___y_5968_, v___y_5969_, v___y_5970_, v___y_5971_);
v___y_6002_ = _res.v0;
v___y_6003_ = _res.v1;
}
if (v___y_6003_ == 0)
{
uint8_t v___x_6004_; 
lean_dec(v___y_6002_);
v___x_6004_ = lean_unbox(v_a_5992_);
lean_dec(v_a_5992_);
v___y_5984_ = v___x_6004_;
goto v___jp_5983_;
}
else
{
uint8_t v_tag_6005_; 
lean_dec(v_a_5992_);
v_tag_6005_ = 1;
struct lean_results_1 _res = {v___y_6002_, v_tag_6005_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_6006_; uint8_t v_tag_6007_; 
v_a_6006_ = lean_ctor_get(v___y_5991_, 0);
lean_inc(v_a_6006_);
lean_dec_ref_known(v___y_5991_, 1);
v_tag_6007_ = 1;
struct lean_results_1 _res = {v_a_6006_, v_tag_6007_};
return _res;
}
}
}
else
{
uint8_t v_tag_5973_; 
v_tag_5973_ = 0;
struct lean_results_1 _res = {v_b_5960_, v_tag_5973_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___boxed(lean_object* v_as_x27_6085_, lean_object* v_b_6086_, lean_object* v___y_6087_, lean_object* v___y_6088_, lean_object* v___y_6089_, lean_object* v___y_6090_, lean_object* v___y_6091_, lean_object* v___y_6092_, lean_object* v___y_6093_, lean_object* v___y_6094_, lean_object* v___y_6095_, lean_object* v___y_6096_, lean_object* v___y_6097_, lean_object* v___y_6098_){
_start:
{
lean_object* v_res_6099_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg(v_as_x27_6085_, v_b_6086_, v___y_6087_, v___y_6088_, v___y_6089_, v___y_6090_, v___y_6091_, v___y_6092_, v___y_6093_, v___y_6094_, v___y_6095_, v___y_6096_, v___y_6097_);
v_res_6099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6099_, 0, _res.v0);
}
lean_dec(v___y_6097_);
lean_dec_ref(v___y_6096_);
lean_dec(v___y_6095_);
lean_dec_ref(v___y_6094_);
lean_dec(v___y_6093_);
lean_dec_ref(v___y_6092_);
lean_dec(v___y_6091_);
lean_dec_ref(v___y_6090_);
lean_dec(v___y_6089_);
lean_dec(v___y_6088_);
lean_dec_ref(v___y_6087_);
lean_dec(v_as_x27_6085_);
return v_res_6099_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__2(void){
_start:
{
lean_object* v___x_6102_; lean_object* v___x_6103_; 
v___x_6102_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__1));
v___x_6103_ = l_Lean_stringToMessageData(v___x_6102_);
return v___x_6103_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__4(void){
_start:
{
lean_object* v___x_6105_; lean_object* v___x_6106_; 
v___x_6105_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__3));
v___x_6106_ = l_Lean_stringToMessageData(v___x_6105_);
return v___x_6106_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go(lean_object* v_passes_6107_, lean_object* v_a_6108_, lean_object* v_a_6109_, lean_object* v_a_6110_, lean_object* v_a_6111_, lean_object* v_a_6112_, lean_object* v_a_6113_, lean_object* v_a_6114_, lean_object* v_a_6115_, lean_object* v_a_6116_, lean_object* v_a_6117_, lean_object* v_a_6118_){
_start:
{
lean_object* v___x_6120_; lean_object* v___y_6121_; uint8_t v___y_6122_; 
v___x_6120_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__0));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_6120_, v_a_6117_, v_a_6118_);
v___y_6121_ = _res.v0;
v___y_6122_ = _res.v1;
}
if (v___y_6122_ == 0)
{
lean_object* v___x_6123_; lean_object* v_caches_6124_; lean_object* v_typeAnalysis_6125_; lean_object* v_target_6126_; lean_object* v_hypotheses_6127_; lean_object* v_eprBvProblem_6128_; lean_object* v___x_6130_; uint8_t v_isShared_6131_; uint8_t v_isSharedCheck_6180_; 
lean_dec(v___y_6121_);
v___x_6123_ = lean_st_ref_take(v_a_6109_);
v_caches_6124_ = lean_ctor_get(v___x_6123_, 0);
v_typeAnalysis_6125_ = lean_ctor_get(v___x_6123_, 1);
v_target_6126_ = lean_ctor_get(v___x_6123_, 2);
v_hypotheses_6127_ = lean_ctor_get(v___x_6123_, 3);
v_eprBvProblem_6128_ = lean_ctor_get(v___x_6123_, 4);
v_isSharedCheck_6180_ = !lean_is_exclusive(v___x_6123_);
if (v_isSharedCheck_6180_ == 0)
{
v___x_6130_ = v___x_6123_;
v_isShared_6131_ = v_isSharedCheck_6180_;
goto v_resetjp_6129_;
}
else
{
lean_inc(v_eprBvProblem_6128_);
lean_inc(v_hypotheses_6127_);
lean_inc(v_target_6126_);
lean_inc(v_typeAnalysis_6125_);
lean_inc(v_caches_6124_);
lean_dec(v___x_6123_);
v___x_6130_ = lean_box(0);
v_isShared_6131_ = v_isSharedCheck_6180_;
goto v_resetjp_6129_;
}
v_resetjp_6129_:
{
uint8_t v___x_6132_; lean_object* v___x_6134_; 
v___x_6132_ = 0;
if (v_isShared_6131_ == 0)
{
v___x_6134_ = v___x_6130_;
goto v_reusejp_6133_;
}
else
{
lean_object* v_reuseFailAlloc_6179_; 
v_reuseFailAlloc_6179_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_6179_, 0, v_caches_6124_);
lean_ctor_set(v_reuseFailAlloc_6179_, 1, v_typeAnalysis_6125_);
lean_ctor_set(v_reuseFailAlloc_6179_, 2, v_target_6126_);
lean_ctor_set(v_reuseFailAlloc_6179_, 3, v_hypotheses_6127_);
lean_ctor_set(v_reuseFailAlloc_6179_, 4, v_eprBvProblem_6128_);
v___x_6134_ = v_reuseFailAlloc_6179_;
goto v_reusejp_6133_;
}
v_reusejp_6133_:
{
lean_object* v___x_6135_; lean_object* v___x_6136_; lean_object* v___y_6137_; uint8_t v___y_6138_; 
lean_ctor_set_uint8(v___x_6134_, sizeof(void*)*5, v___x_6132_);
v___x_6135_ = lean_st_ref_put(v_a_6109_, v___x_6134_);
v___x_6136_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg(v_passes_6107_, v___x_6136_, v_a_6108_, v_a_6109_, v_a_6110_, v_a_6111_, v_a_6112_, v_a_6113_, v_a_6114_, v_a_6115_, v_a_6116_, v_a_6117_, v_a_6118_);
v___y_6137_ = _res.v0;
v___y_6138_ = _res.v1;
}
if (v___y_6138_ == 0)
{
lean_object* v_fst_6139_; 
v_fst_6139_ = lean_ctor_get(v___y_6137_, 0);
lean_inc(v_fst_6139_);
lean_dec(v___y_6137_);
if (!lean_is_scalar(v_fst_6139_))
{
lean_object* v_val_6176_; uint8_t v_tag_6177_; 
v_val_6176_ = lean_ctor_get(v_fst_6139_, 0);
lean_inc(v_val_6176_);
lean_dec_ref_known(v_fst_6139_, 1);
v_tag_6177_ = 0;
struct lean_results_1 _res = {v_val_6176_, v_tag_6177_};
return _res;
}
else
{
lean_object* v___x_6140_; uint8_t v_didChange_6141_; 
v___x_6140_ = lean_st_ref_get(v_a_6109_);
v_didChange_6141_ = lean_ctor_get_uint8(v___x_6140_, sizeof(void*)*5);
lean_dec(v___x_6140_);
if (v_didChange_6141_ == 0)
{
lean_object* v_toCold_6142_; lean_object* v_options_6143_; uint8_t v_hasTrace_6144_; 
v_toCold_6142_ = lean_ctor_get(v_a_6117_, 0);
v_options_6143_ = lean_ctor_get(v_toCold_6142_, 2);
v_hasTrace_6144_ = lean_ctor_get_uint8(v_options_6143_, sizeof(void*)*1);
if (v_hasTrace_6144_ == 0)
{
uint8_t v_tag_6145_; lean_object* v___x_6146_; 
v_tag_6145_ = 0;
v___x_6146_ = lean_box(v_didChange_6141_);
struct lean_results_1 _res = {v___x_6146_, v_tag_6145_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_6147_; lean_object* v___x_6148_; lean_object* v___x_6149_; uint8_t v___x_6150_; 
v_inheritedTraceOptions_6147_ = lean_ctor_get(v_toCold_6142_, 11);
v___x_6148_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_6149_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_6150_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6147_, v_options_6143_, v___x_6149_);
if (v___x_6150_ == 0)
{
uint8_t v_tag_6151_; lean_object* v___x_6152_; 
v_tag_6151_ = 0;
v___x_6152_ = lean_box(v_didChange_6141_);
struct lean_results_1 _res = {v___x_6152_, v_tag_6151_};
return _res;
}
else
{
lean_object* v___x_6153_; lean_object* v___y_6154_; uint8_t v___y_6155_; 
v___x_6153_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__2);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(v___x_6148_, v___x_6153_, v_a_6115_, v_a_6116_, v_a_6117_, v_a_6118_);
v___y_6154_ = _res.v0;
v___y_6155_ = _res.v1;
}
if (v___y_6155_ == 0)
{
uint8_t v_tag_6156_; lean_object* v___x_6157_; 
lean_dec(v___y_6154_);
v_tag_6156_ = 0;
v___x_6157_ = lean_box(v_didChange_6141_);
struct lean_results_1 _res = {v___x_6157_, v_tag_6156_};
return _res;
}
else
{
uint8_t v_tag_6158_; 
v_tag_6158_ = 1;
struct lean_results_1 _res = {v___y_6154_, v_tag_6158_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_6159_; lean_object* v_options_6160_; uint8_t v_hasTrace_6161_; 
v_toCold_6159_ = lean_ctor_get(v_a_6117_, 0);
v_options_6160_ = lean_ctor_get(v_toCold_6159_, 2);
v_hasTrace_6161_ = lean_ctor_get_uint8(v_options_6160_, sizeof(void*)*1);
if (v_hasTrace_6161_ == 0)
{
goto _start;
}
else
{
lean_object* v_inheritedTraceOptions_6164_; lean_object* v___x_6165_; lean_object* v___x_6166_; uint8_t v___x_6167_; 
v_inheritedTraceOptions_6164_ = lean_ctor_get(v_toCold_6159_, 11);
v___x_6165_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_6166_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_6167_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6164_, v_options_6160_, v___x_6166_);
if (v___x_6167_ == 0)
{
goto _start;
}
else
{
lean_object* v___x_6170_; lean_object* v___y_6171_; uint8_t v___y_6172_; 
v___x_6170_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__4, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__4_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__4);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(v___x_6165_, v___x_6170_, v_a_6115_, v_a_6116_, v_a_6117_, v_a_6118_);
v___y_6171_ = _res.v0;
v___y_6172_ = _res.v1;
}
if (v___y_6172_ == 0)
{
lean_dec(v___y_6171_);
goto _start;
}
else
{
uint8_t v_tag_6175_; 
v_tag_6175_ = 1;
struct lean_results_1 _res = {v___y_6171_, v_tag_6175_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_6178_; 
v_tag_6178_ = 1;
struct lean_results_1 _res = {v___y_6137_, v_tag_6178_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_6181_; 
v_tag_6181_ = 1;
struct lean_results_1 _res = {v___y_6121_, v_tag_6181_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___boxed(lean_object* v_passes_6182_, lean_object* v_a_6183_, lean_object* v_a_6184_, lean_object* v_a_6185_, lean_object* v_a_6186_, lean_object* v_a_6187_, lean_object* v_a_6188_, lean_object* v_a_6189_, lean_object* v_a_6190_, lean_object* v_a_6191_, lean_object* v_a_6192_, lean_object* v_a_6193_, lean_object* v_a_6194_){
_start:
{
lean_object* v_res_6195_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go(v_passes_6182_, v_a_6183_, v_a_6184_, v_a_6185_, v_a_6186_, v_a_6187_, v_a_6188_, v_a_6189_, v_a_6190_, v_a_6191_, v_a_6192_, v_a_6193_);
v_res_6195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6195_, 0, _res.v0);
}
lean_dec(v_a_6193_);
lean_dec_ref(v_a_6192_);
lean_dec(v_a_6191_);
lean_dec_ref(v_a_6190_);
lean_dec(v_a_6189_);
lean_dec_ref(v_a_6188_);
lean_dec(v_a_6187_);
lean_dec_ref(v_a_6186_);
lean_dec(v_a_6185_);
lean_dec(v_a_6184_);
lean_dec_ref(v_a_6183_);
lean_dec(v_passes_6182_);
return v_res_6195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0(lean_object* v_cls_6196_, lean_object* v_msg_6197_, lean_object* v___y_6198_, lean_object* v___y_6199_, lean_object* v___y_6200_, lean_object* v___y_6201_, lean_object* v___y_6202_, lean_object* v___y_6203_, lean_object* v___y_6204_, lean_object* v___y_6205_, lean_object* v___y_6206_, lean_object* v___y_6207_, lean_object* v___y_6208_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(v_cls_6196_, v_msg_6197_, v___y_6205_, v___y_6206_, v___y_6207_, v___y_6208_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___boxed(lean_object* v_cls_6212_, lean_object* v_msg_6213_, lean_object* v___y_6214_, lean_object* v___y_6215_, lean_object* v___y_6216_, lean_object* v___y_6217_, lean_object* v___y_6218_, lean_object* v___y_6219_, lean_object* v___y_6220_, lean_object* v___y_6221_, lean_object* v___y_6222_, lean_object* v___y_6223_, lean_object* v___y_6224_, lean_object* v___y_6225_){
_start:
{
lean_object* v_res_6226_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0(v_cls_6212_, v_msg_6213_, v___y_6214_, v___y_6215_, v___y_6216_, v___y_6217_, v___y_6218_, v___y_6219_, v___y_6220_, v___y_6221_, v___y_6222_, v___y_6223_, v___y_6224_);
v_res_6226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6226_, 0, _res.v0);
}
lean_dec(v___y_6224_);
lean_dec_ref(v___y_6223_);
lean_dec(v___y_6222_);
lean_dec_ref(v___y_6221_);
lean_dec(v___y_6220_);
lean_dec_ref(v___y_6219_);
lean_dec(v___y_6218_);
lean_dec_ref(v___y_6217_);
lean_dec(v___y_6216_);
lean_dec(v___y_6215_);
lean_dec_ref(v___y_6214_);
return v_res_6226_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4(lean_object* v_00_u03b1_6227_, lean_object* v_x_6228_, lean_object* v___y_6229_, lean_object* v___y_6230_, lean_object* v___y_6231_, lean_object* v___y_6232_, lean_object* v___y_6233_, lean_object* v___y_6234_, lean_object* v___y_6235_, lean_object* v___y_6236_, lean_object* v___y_6237_, lean_object* v___y_6238_, lean_object* v___y_6239_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(v_x_6228_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___boxed(lean_object* v_00_u03b1_6243_, lean_object* v_x_6244_, lean_object* v___y_6245_, lean_object* v___y_6246_, lean_object* v___y_6247_, lean_object* v___y_6248_, lean_object* v___y_6249_, lean_object* v___y_6250_, lean_object* v___y_6251_, lean_object* v___y_6252_, lean_object* v___y_6253_, lean_object* v___y_6254_, lean_object* v___y_6255_, lean_object* v___y_6256_){
_start:
{
lean_object* v_res_6257_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4(v_00_u03b1_6243_, v_x_6244_, v___y_6245_, v___y_6246_, v___y_6247_, v___y_6248_, v___y_6249_, v___y_6250_, v___y_6251_, v___y_6252_, v___y_6253_, v___y_6254_, v___y_6255_);
v_res_6257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6257_, 0, _res.v0);
}
lean_dec(v___y_6255_);
lean_dec_ref(v___y_6254_);
lean_dec(v___y_6253_);
lean_dec_ref(v___y_6252_);
lean_dec(v___y_6251_);
lean_dec_ref(v___y_6250_);
lean_dec(v___y_6249_);
lean_dec_ref(v___y_6248_);
lean_dec(v___y_6247_);
lean_dec(v___y_6246_);
lean_dec_ref(v___y_6245_);
lean_dec_ref(v_x_6244_);
return v_res_6257_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4(lean_object* v_as_6258_, lean_object* v_as_x27_6259_, lean_object* v_b_6260_, lean_object* v_a_6261_, lean_object* v___y_6262_, lean_object* v___y_6263_, lean_object* v___y_6264_, lean_object* v___y_6265_, lean_object* v___y_6266_, lean_object* v___y_6267_, lean_object* v___y_6268_, lean_object* v___y_6269_, lean_object* v___y_6270_, lean_object* v___y_6271_, lean_object* v___y_6272_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg(v_as_x27_6259_, v_b_6260_, v___y_6262_, v___y_6263_, v___y_6264_, v___y_6265_, v___y_6266_, v___y_6267_, v___y_6268_, v___y_6269_, v___y_6270_, v___y_6271_, v___y_6272_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___boxed(lean_object* v_as_6276_, lean_object* v_as_x27_6277_, lean_object* v_b_6278_, lean_object* v_a_6279_, lean_object* v___y_6280_, lean_object* v___y_6281_, lean_object* v___y_6282_, lean_object* v___y_6283_, lean_object* v___y_6284_, lean_object* v___y_6285_, lean_object* v___y_6286_, lean_object* v___y_6287_, lean_object* v___y_6288_, lean_object* v___y_6289_, lean_object* v___y_6290_, lean_object* v___y_6291_){
_start:
{
lean_object* v_res_6292_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4(v_as_6276_, v_as_x27_6277_, v_b_6278_, v_a_6279_, v___y_6280_, v___y_6281_, v___y_6282_, v___y_6283_, v___y_6284_, v___y_6285_, v___y_6286_, v___y_6287_, v___y_6288_, v___y_6289_, v___y_6290_);
v_res_6292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6292_, 0, _res.v0);
}
lean_dec(v___y_6290_);
lean_dec_ref(v___y_6289_);
lean_dec(v___y_6288_);
lean_dec_ref(v___y_6287_);
lean_dec(v___y_6286_);
lean_dec_ref(v___y_6285_);
lean_dec(v___y_6284_);
lean_dec_ref(v___y_6283_);
lean_dec(v___y_6282_);
lean_dec(v___y_6281_);
lean_dec_ref(v___y_6280_);
lean_dec(v_as_x27_6277_);
lean_dec(v_as_6276_);
return v_res_6292_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3(lean_object* v_oldTraces_6293_, lean_object* v_data_6294_, lean_object* v_ref_6295_, lean_object* v_msg_6296_, lean_object* v___y_6297_, lean_object* v___y_6298_, lean_object* v___y_6299_, lean_object* v___y_6300_, lean_object* v___y_6301_, lean_object* v___y_6302_, lean_object* v___y_6303_, lean_object* v___y_6304_, lean_object* v___y_6305_, lean_object* v___y_6306_, lean_object* v___y_6307_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg(v_oldTraces_6293_, v_data_6294_, v_ref_6295_, v_msg_6296_, v___y_6304_, v___y_6305_, v___y_6306_, v___y_6307_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___boxed(lean_object* v_oldTraces_6311_, lean_object* v_data_6312_, lean_object* v_ref_6313_, lean_object* v_msg_6314_, lean_object* v___y_6315_, lean_object* v___y_6316_, lean_object* v___y_6317_, lean_object* v___y_6318_, lean_object* v___y_6319_, lean_object* v___y_6320_, lean_object* v___y_6321_, lean_object* v___y_6322_, lean_object* v___y_6323_, lean_object* v___y_6324_, lean_object* v___y_6325_, lean_object* v___y_6326_){
_start:
{
lean_object* v_res_6327_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3(v_oldTraces_6311_, v_data_6312_, v_ref_6313_, v_msg_6314_, v___y_6315_, v___y_6316_, v___y_6317_, v___y_6318_, v___y_6319_, v___y_6320_, v___y_6321_, v___y_6322_, v___y_6323_, v___y_6324_, v___y_6325_);
v_res_6327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6327_, 0, _res.v0);
}
lean_dec(v___y_6325_);
lean_dec_ref(v___y_6324_);
lean_dec(v___y_6323_);
lean_dec_ref(v___y_6322_);
lean_dec(v___y_6321_);
lean_dec_ref(v___y_6320_);
lean_dec(v___y_6319_);
lean_dec_ref(v___y_6318_);
lean_dec(v___y_6317_);
lean_dec(v___y_6316_);
lean_dec_ref(v___y_6315_);
return v_res_6327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(lean_object* v_passes_6328_, lean_object* v_a_6329_, lean_object* v_a_6330_, lean_object* v_a_6331_, lean_object* v_a_6332_, lean_object* v_a_6333_, lean_object* v_a_6334_, lean_object* v_a_6335_, lean_object* v_a_6336_, lean_object* v_a_6337_, lean_object* v_a_6338_, lean_object* v_a_6339_){
_start:
{
lean_object* v___y_6341_; uint8_t v___y_6342_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go(v_passes_6328_, v_a_6329_, v_a_6330_, v_a_6331_, v_a_6332_, v_a_6333_, v_a_6334_, v_a_6335_, v_a_6336_, v_a_6337_, v_a_6338_, v_a_6339_);
v___y_6341_ = _res.v0;
v___y_6342_ = _res.v1;
}
if (v___y_6342_ == 0)
{
lean_object* v___y_6343_; uint8_t v___y_6344_; uint8_t v_tag_6345_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg(v_a_6329_, v_a_6330_);
v___y_6343_ = _res.v0;
v___y_6344_ = _res.v1;
}
lean_dec(v___y_6343_);
v_tag_6345_ = 0;
struct lean_results_1 _res = {v___y_6341_, v_tag_6345_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_6341_, v___y_6342_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline___boxed(lean_object* v_passes_6346_, lean_object* v_a_6347_, lean_object* v_a_6348_, lean_object* v_a_6349_, lean_object* v_a_6350_, lean_object* v_a_6351_, lean_object* v_a_6352_, lean_object* v_a_6353_, lean_object* v_a_6354_, lean_object* v_a_6355_, lean_object* v_a_6356_, lean_object* v_a_6357_, lean_object* v_a_6358_){
_start:
{
lean_object* v_res_6359_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(v_passes_6346_, v_a_6347_, v_a_6348_, v_a_6349_, v_a_6350_, v_a_6351_, v_a_6352_, v_a_6353_, v_a_6354_, v_a_6355_, v_a_6356_, v_a_6357_);
v_res_6359_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6359_, 0, _res.v0);
}
lean_dec(v_a_6357_);
lean_dec_ref(v_a_6356_);
lean_dec(v_a_6355_);
lean_dec_ref(v_a_6354_);
lean_dec(v_a_6353_);
lean_dec_ref(v_a_6352_);
lean_dec(v_a_6351_);
lean_dec_ref(v_a_6350_);
lean_dec(v_a_6349_);
lean_dec(v_a_6348_);
lean_dec_ref(v_a_6347_);
lean_dec(v_passes_6346_);
return v_res_6359_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Attr(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_DSimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_Result(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_BVDecide_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_TacticContext(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Hyp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_DSimp_DSimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_DSimp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_BVDecide_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_TacticContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Hyp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Attr(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_Syntax(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_DSimp_DSimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_DSimp_Result(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_BVDecide_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_TacticContext(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Hyp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_DSimp_DSimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_DSimp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_BVDecide_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_TacticContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Hyp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
